# Repository Rules

## Documentation and Comments

All added or modified Markdown files, docstrings, and code comments MUST be evaluated against these rules before task completion. Limit checks to affected content and directly impacted references; do not trigger repository-wide sweeps unless requested.

- **Maximize density**: remove filler, redundancy, and unnecessary qualifiers while preserving exact technical meaning, precision, completeness, and intent.
- **Consolidate**: merge overlapping statements without altering scope, applicability, ordering, dependencies, or precedence.
- **Preserve semantics**: keep all constraints, invariants, requirements, prohibitions, exceptions, verification steps, paths, commands, references, statuses, decisions, and normative distinctions (`MUST`, `SHOULD`, `MAY`).
- **Preserve code and directives**: never alter functional code, machine-readable directives (e.g., `/* ADDRESS: ... */`, `/* FRAME ... */`, `/* REF ARGS ... */`, `# shellcheck ...`, `# noqa ...`), annotations, or tooling-sensitive comments.
- **Stop at diminishing returns**: prefer targeted edits; leave already-concise or semantically uncertain text unchanged rather than risking meaning loss.
