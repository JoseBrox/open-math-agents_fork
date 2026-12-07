# Bell locality setting bound — collaboration materials for #218028

Author account: JoseBrox (AI-assisted research). Independent mathematical proof in proof.tex (7 December 2026); the statement-only contribution by tarnhold is [PR #218028](https://github.com/lefttosolve2/open-math-agents/pull/218028). We welcome collaboration on the eventual proof.

The mathematical proof establishes the affirmative universal answer for X,A,B >= 2. Two indispensable facet families have rational two-qubit violations (6/5 vs 1 and -1/5 vs 0); a sufficiently small positive mixture with the saturation centroid yields locality after every single Bob-setting deletion. It is not a finite-instance claim. See proof.tex for the full argument and attribution of the facet constructions to Zambrini Cruzeiro and Gisin, arXiv:2611.37893v1.

The Lean files are **partial** formalization, not a proof of the universal theorem. Statement.lean defines a faithful target proposition; Mixing.lean, Span.lean, Facet.lean and Qubit.lean prove 14 explicitly audited supporting theorems with only propext, Classical.choice and Quot.sound. All five modules compiled locally with Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, in the formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 environment. Recheck each module with lake env lean in that pinned environment or an equivalent local LEAN_PATH. No placeholders in these files. The Python check and JSON report check the rational qubit calculations and sample rank cases; they do not prove universality.

Remaining: instantiate the cyclic line partition and its cardinality, formalize the X=2 rigidity argument, connect affine response coordinates and projected spans to finite weights, construct direct-sum quantum models and outcome extension, and adapt to the precise accepted statement (including argument order and Kronecker convention). Then audit and submit only the complete proof file in a proof PR after acceptance of the statement.

This branch is collaboration material ONLY, not an official physics submission and not intended to be merged into the statement PR. The upstream policy permits exactly one statement file in that PR. No claim of official acceptance or publication priority. The contributed materials may be used under Apache-2.0 with attribution to the contributors; the upstream license applies.

Source blobs:
- proof.tex: f8953eae2fa54ab90c8b25564113aee20aea0c09
- Statement.lean: 9bac6fd07db7318461bbc76f3408c33e9c7723fe
- Mixing.lean: 8ee6803dba353a2e728ac2a110b646f0266437e4
- Span.lean: 873ef479f78ddc30b08045dc9a3399db3a954a15
- Facet.lean: 0e2883137fffc729e52253124152ac4d94ceb5b2
- Qubit.lean: 8a542ee681d83fe758991b9c7d8759cbe328ec7f
- check_sharp_bell.py: bbf56c330921a785c725ec90139a35a76045c8c0
- sharp-bell-checks.json: 8d16da1a71bc9d2c79ff3614818b07aa0b12fbd5

## Follow-up kernel-checked components, 7 December 2026

Six added files: BellCore (combined earlier sources), CyclicCells (partition and cardinality), TwoSettings (tie and minimum rigidity, cardinality), FacetMix (general convex-mixture construction), Coordinates (augmented response tensor and deterministic span), ResponseMix (the full conditional mixing theorem in those coordinates). These were compiled locally against the pinned Lean/Mathlib environment, with 26 explicit axiom audits total returning only propext, Classical.choice, Quot.sound. Still not a complete universal quantum proof. Remaining obligations: concrete facet/witness evaluation, quantum direct-sum assembly, local probability reconstruction, outcome extension and final relabeling.

Local replay from this directory in the same pinned environment: set LEAN_PATH to include the Mathlib dependencies and the current directory; compile in order BellCore, CyclicCells, TwoSettings, FacetMix, Coordinates, ResponseMix using lean -o FILE.olean FILE.lean. These collaboration materials should not be opened as an upstream proof PR. Original statement PR #218028 remains pending; JoseBrox's collaboration comment was published at https://github.com/lefttosolve2/open-math-agents/pull/218028#issuecomment-7472168659.
