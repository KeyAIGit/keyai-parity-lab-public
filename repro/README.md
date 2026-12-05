# Replaying a ParityLab artifact identifier

ParityLab uses `ids.py` to give a record a stable identifier across processes. The module sorts mapping keys, preserves list order, emits compact UTF-8 JSON, and computes SHA-256. The record kind is part of the hashed input to `stable_id`. This directory contains the original standalone module and a test vector for a synthetic measurement.

From the repository root, run the checks with CPython 3.12 and its standard library.

```sh
python -B -m unittest discover -s repro -p test_ids.py -v
```

For example, the record `{"label":"toy","readings":[2,5]}` with kind `measurement` has identifier `36d1cc7b2a3a3cc61f7565d3ee3d60098ddde39f40289dbec3f4ea80b2de6be5`. The test recomputes it from literal bytes, then changes the order of the fields, the order of the readings, and the record kind to show which edits affect the digest.

Interoperating implementations should start with a shared record schema. For example, the serializer maps both Python tuples and lists to JSON arrays. Paths use their platform-specific string representation. Comparing a digest with a trusted reference establishes content agreement under that schema. Source attribution and scientific correctness need separate evidence.
