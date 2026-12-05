"""Canonical serialization and content-addressed identifiers.

Persistent identifiers must never depend on Python's randomized ``hash()``.
This module supplies the sole low-level representation used by manifests and
corpus artifacts.
"""

from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Mapping, Set
from dataclasses import fields, is_dataclass
from datetime import date, datetime, timezone
from enum import Enum
from pathlib import Path
from typing import Any


class CanonicalizationError(TypeError):
    """Raised when a value has no stable JSON representation."""


def _canonical_value(value: Any) -> Any:
    if value is None or isinstance(value, (str, bool, int)):
        return value
    if isinstance(value, float):
        if not math.isfinite(value):
            raise CanonicalizationError("non-finite floats are not canonical JSON")
        # JSON's shortest round-trippable representation is deterministic on
        # supported CPython versions.  Normalize negative zero explicitly.
        return 0.0 if value == 0.0 else value
    if isinstance(value, Enum):
        return _canonical_value(value.value)
    if isinstance(value, bytes):
        return {"$bytes": value.hex()}
    if isinstance(value, Path):
        return str(value)
    if isinstance(value, datetime):
        if value.tzinfo is None:
            raise CanonicalizationError("naive datetimes are not canonical")
        return value.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")
    if isinstance(value, date):
        return value.isoformat()
    if is_dataclass(value) and not isinstance(value, type):
        return {
            field.name: _canonical_value(getattr(value, field.name))
            for field in fields(value)
        }
    if isinstance(value, Mapping):
        result: dict[str, Any] = {}
        for key, child in value.items():
            if not isinstance(key, str):
                raise CanonicalizationError("canonical JSON mapping keys must be strings")
            result[key] = _canonical_value(child)
        return result
    if isinstance(value, (list, tuple)):
        return [_canonical_value(child) for child in value]
    if isinstance(value, Set):
        canonical_items = [_canonical_value(child) for child in value]
        return sorted(canonical_items, key=canonical_json)
    if hasattr(value, "to_dict") and callable(value.to_dict):
        return _canonical_value(value.to_dict())
    raise CanonicalizationError(f"unsupported canonical JSON value: {type(value).__name__}")


def canonical_object(value: Any) -> Any:
    """Return a JSON-compatible canonical object tree."""

    return _canonical_value(value)


def canonical_json(value: Any) -> str:
    """Serialize *value* using stable ordering and no insignificant spaces."""

    return json.dumps(
        _canonical_value(value),
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )


def canonical_json_bytes(value: Any) -> bytes:
    return canonical_json(value).encode("utf-8")


def content_hash(value: Any) -> str:
    """Return a lower-case SHA-256 digest of the canonical representation."""

    return hashlib.sha256(canonical_json_bytes(value)).hexdigest()


def stable_id(kind: str, value: Any) -> str:
    """Create a domain-separated stable identifier.

    IDs are bare SHA-256 values so they fit every persistent ``*_id`` field;
    the kind is included in the hashed preimage to prevent cross-type aliases.
    """

    if not kind or not kind.strip():
        raise ValueError("identifier kind must be non-empty")
    return content_hash({"kind": kind, "value": value})


def is_sha256(value: object) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(character in "0123456789abcdef" for character in value)
    )
