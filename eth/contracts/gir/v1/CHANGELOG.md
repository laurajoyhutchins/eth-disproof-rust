# Contract changelog

## V1 candidate revision 3 (not frozen)

- Pin stack-head orientation and TM2 step unit in comments; no definition change from revision 2.
- Specify source-language metering, fixed compiler overhead exponent target, and orientation fixtures.
- Record independent coefficient falsification evidence and limitations.

## V1 candidate revision 2 (not frozen)

- Replace bespoke three-tape semantics with pinned Mathlib FinTM2, restricted to Boolean stack alphabets and finite local state/labels.
- Retain one named program, all-CNF exactness, width-three every-rate bound; derive rather than assume leaf density.
- Specify budgeted-restart proof, canonical artifact export obligation, edge cases and independent gate checks.
- Add SHA-256 source identity and require human-approved signed protected tag, restricted worker credentials and independent replay.

## V1 candidate revision 1 (not frozen)

- Initial bespoke three-tape contract in commit aca4fa5677222e72390e27032d48c9a36f89966d.

## Amendment protocol

After approval, never modify an approved version in place. Propose a new version with exact semantic diff, motivation, impact on theorem strength and downstream evidence, independent kernel replay and human approval. Publish a new signed protected tag; retain prior versions and mark superseded receipts. Before approval, candidate revisions remain explicitly unqualified.
