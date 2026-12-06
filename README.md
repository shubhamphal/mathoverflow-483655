# mathoverflow-483655

Lean 4 formalization resolving dimensions `1` and `2` and establishing explicit three-dimensional
and all-dimensional exponential bounds for MathOverflow question 483655, *Disjoint touching bodies
of constant width*, posed by Gumby (<https://mathoverflow.net/questions/483655>).

## Main Results

For convex bodies of constant width `1` in `R^d`, let `N(d)` denote the maximum number `n` of
pairwise disjoint constant-width-`1` bodies `F_1, ..., F_n` all intersecting a common
constant-width-`1` body `F`, let `N_F(d)` denote the corresponding maximum for a fixed `F`, and let
`N^{int}(d)`, `N_F^{ext}(d)`, and `N_F^{ext,strict}(d)` denote the interior-disjoint, exterior
interior-disjoint, and strict exterior variants (`Mathoverflow483655.lean`):

- `isConstantWidthOne_iff_support`, `jung_enclosing_ball`, `constantWidthOne_inradius_ge`, and
  `isConstantWidthOne_diam_and_interior`: support-function characterization, Jung circumradius
  `R_d = sqrt(d / (2 * (d + 1)))`, Jung-Blaschke inradius `1 - R_d`, and diameter `1` with nonempty
  interior for all `d >= 1`.
- `isConstantWidthOne_one_iff`, `maxDisjointTouching_one`, `maxDisjointTouchingOf_one`, and
  `maxInteriorDisjointTouching_one`: `N(1) = N_F(1) = 2` for every constant-width-`1` body `F` in
  `R^1`, whereas `N^{int}(1) = 3`.
- `planar_interiorDisjoint_le_eight`, `universal_eight_congruent_reuleaux_touching`,
  `reuleauxHeptagon_eight_disjointTouching`, `maxDisjointTouching_two`,
  `maxInteriorDisjointTouching_two`, and `maxDisjointTouchingOf_two`: `N(2) = N^{int}(2) = 8`, and
  `N_F(2) = 8` for every planar body `F` of constant width `1`, always realized by `8` strictly
  pairwise disjoint congruent Reuleaux triangles (and symmetrically around the regular Reuleaux
  heptagon by a central disk and `7` radial Reuleaux triangles).
- `universal_seven_strictExterior_reuleaux`, `maxExteriorTouchingOf_two`,
  `maxStrictExteriorTouchingOf_two`, and `euclideanDisk_touching_bounds`: universal planar exterior
  dichotomy `N_F^{ext}(2) = N_F^{ext,strict}(2) = 7` for every planar constant-width-`1` body `F`
  (recovering the non-congruent exterior upper bound of I. Hortobagyi, 1976, sharpening J. Schopp,
  1970, and providing the matching universal strict lower bound), contrasted with the exact maxima
  `5`, `6`, and `7` for unit-diameter Euclidean disks.
- `admissibleCounts_bddAbove`, `maxDisjointTouching_le_exp`, `isConstantWidthOne_revolvedReuleaux`,
  `maxDisjointTouching_ge_exp`, `maxStrictExteriorTouchingOf_ge_exp`,
  `maxDisjointTouching_three_ge_twenty`, and `disjoint_touching_constant_width_summary`:
  `N(d) <= N^{int}(d) <= ((1 + R_d) / (1 - R_d))^d < (3 + 2 * sqrt(2))^d` for all `d >= 1`,
  `N(d) >= N_{B(0, 1/2)}^{ext,strict}(d) >= (11 / 8)^(d - 1) / sqrt(d)` (exceeding the asymptotic
  Euclidean sphere kissing-number base `2^(0.4014...)` of Kabatianskii and Levenshtein) and
  `N_F^{ext,strict}(d) >= (7 / 6)^(d - 1) / sqrt(d)` for all `d >= 2`, and `N(3) >= 20` via an
  explicit `20`-point integer spherical code. Exact values of `N(d)` for `d >= 3` and the exact
  asymptotic base `lim N(d)^(1/d)` remain open.

## Repository Layout

- `Mathoverflow483655.lean`: complete self-contained formalization and public theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry
  point verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_483655.tex` and `paper/mathoverflow_483655.pdf`: mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
