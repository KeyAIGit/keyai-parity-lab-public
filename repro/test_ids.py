"""Offline checks for the artifact identifier format used by ParityLab."""

from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import hashlib
import unittest

from ids import CanonicalizationError, canonical_json, content_hash, stable_id


class IdentifierTests(unittest.TestCase):
    def test_public_fixture_matches_literal_preimage(self):
        record = {"readings": [2, 5], "label": "toy"}
        preimage = b'{"kind":"measurement","value":{"label":"toy","readings":[2,5]}}'
        expected = "36d1cc7b2a3a3cc61f7565d3ee3d60098ddde39f40289dbec3f4ea80b2de6be5"
        self.assertEqual(hashlib.sha256(preimage).hexdigest(), expected)
        self.assertEqual(stable_id("measurement", record), expected)
        self.assertEqual(stable_id("measurement", dict(reversed(record.items()))), expected)
        self.assertNotEqual(stable_id("summary", record), expected)
        self.assertNotEqual(stable_id("measurement", {**record, "readings": [5, 2]}), expected)

    def test_unicode_text_uses_utf8(self):
        self.assertEqual(content_hash("π"), hashlib.sha256(b'"\xcf\x80"').hexdigest())

    def test_dataclass_with_set(self):
        @dataclass(frozen=True)
        class Batch:
            readings: frozenset[int]

        self.assertEqual(canonical_json(Batch(frozenset({2, 1}))), '{"readings":[1,2]}')

    def test_aware_times_reduce_to_the_same_instant(self):
        moment = datetime(2024, 1, 2, tzinfo=timezone.utc)
        local = moment.astimezone(timezone(timedelta(hours=-8)))
        self.assertEqual(canonical_json(local), '"2024-01-02T00:00:00Z"')
        self.assertEqual(content_hash(local), content_hash(moment))

    def test_unstable_inputs_are_rejected(self):
        for value in (float("nan"), float("inf"), float("-inf"), {1: "one"}, datetime(2024, 1, 2)):
            with self.subTest(value=value), self.assertRaises(CanonicalizationError):
                canonical_json(value)

    def test_kind_is_required(self):
        with self.assertRaises(ValueError):
            stable_id(" ", {})


if __name__ == "__main__":
    unittest.main()
