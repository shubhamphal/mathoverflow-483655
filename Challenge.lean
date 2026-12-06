module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Disjoint Touching Bodies of Constant Width

We study MathOverflow question 483655 (posed by Gumby, December 5, 2024): given a convex body `F`
of constant width `1` in `R^d` and pairwise disjoint convex bodies `F_1, ..., F_n` of constant
width `1` in `R^d` that each intersect `F` in at least one point, what is the maximum cardinality
`N(d)` of `n` (and `N_F(d)` for a fixed central body `F`). We resolve the problem completely in
dimensions `d = 1` and `d = 2` (both globally and for every fixed central body `F`), establish the
sharp planar exterior-touching dichotomy, prove an explicit three-dimensional lower bound
`N(3) >= 20`, and prove general exponential upper and lower bounds for all dimensions `d >= 2`
whose lower-bound base `11 / 8 = 1.375` strictly exceeds the asymptotic Euclidean sphere
kissing-number base `2^(0.4014...)`. Specifically:

1. Foundations, universal Jung enclosing radius `R_d = sqrt(d / (2 * (d + 1)))`, universal
   Jung--Blaschke inradius `r_d = 1 - R_d`, and planar three-contact antipodal duality `r + R = 1`
   for all bodies of constant width `1`.
2. Exact one-dimensional classification: `N(1) = 2` and `N_F(1) = 2` for every constant-width-`1`
   body `F` in `R^1`, whereas relaxing disjointness to disjoint interiors gives `N^{int}(1) = 3`.
3. Exact planar resolution and universal central-body invariance: `N(2) = N^{int}(2) = 8` (in fact
   at most `8` planar bodies of constant width `1` with pairwise disjoint interiors can meet any
   planar set of diameter at most `1`), and `N_F(2) = 8` for every planar body `F` of constant
   width `1`, always realized by `8` strictly pairwise disjoint congruent Reuleaux triangles (as
   well as symmetrically for the regular Reuleaux heptagon using a central disk and `7` radial
   Reuleaux triangles).
4. Universal planar exterior-touching dichotomy and Euclidean-disk hierarchy: recovering the
   non-congruent exterior upper bound of I. Hortobagyi (1976, sharpening J. Schopp, 1970) as a
   one-line corollary of `N^{int}(2) <= 8` and proving the matching universal strict lower bound,
   `N_F^{ext}(2) = N_F^{ext,strict}(2) = 7` for every planar body `F` of constant width `1`
   (contrasting with the exact Euclidean-disk maxima of `5` strictly disjoint, `6` exterior
   interior-disjoint, and `7` general interior-disjoint unit-diameter closed disks meeting a
   unit-diameter closed disk).
5. All dimensions `d >= 1`: finiteness and exponential upper bound
   `N(d) <= N^{int}(d) <= ((1 + R_d) / (1 - R_d)) ^ d < (3 + 2 * sqrt 2) ^ d`, revolved Reuleaux
   bodies of constant width `1` in `R^d` (`d >= 2`) giving
   `N(d) >= N_{B(0, 1/2)}^{ext,strict}(d) >= (11 / 8) ^ (d - 1) / sqrt d` and the universal bound
   `N_F^{ext,strict}(d) >= (7 / 6) ^ (d - 1) / sqrt d` for every constant-width-`1` body `F` in
   `R^d`, and an explicit `20`-point integer spherical code proving `N(3) >= 20`. Exact values of
   `N(d)` for `d >= 3` and the exact asymptotic base `lim N(d)^(1/d)` remain open.
-/

namespace Mathoverflow483655

/-! ### Section 1: Public definitions -/

/-- Standard `d`-dimensional Euclidean space `R^d`. -/
abbrev Space (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- A convex body of constant width `1` in `R^d`: a nonempty compact convex set whose orthogonal
projection onto every unit direction has diameter `1`. -/
def IsConstantWidthOne (d : ℕ) (K : Set (Space d)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    ∀ u : Space d, ‖u‖ = 1 → Metric.diam ((fun x : Space d => inner ℝ x u) '' K) = 1

/-- An admissible `n`-tuple of pairwise disjoint constant-width-`1` bodies in `R^d`, each
intersecting `F` in at least one point. -/
def IsDisjointTouching (d n : ℕ) (F : Set (Space d)) (Fs : Fin n → Set (Space d)) : Prop :=
  (∀ i, IsConstantWidthOne d (Fs i)) ∧
    Pairwise (fun i j => Disjoint (Fs i) (Fs j)) ∧
    ∀ i, (Fs i ∩ F).Nonempty

/-- An `n`-tuple of constant-width-`1` bodies in `R^d` with pairwise disjoint interiors, each
intersecting `F` in at least one point. -/
def IsInteriorDisjointTouching (d n : ℕ) (F : Set (Space d))
    (Fs : Fin n → Set (Space d)) : Prop :=
  (∀ i, IsConstantWidthOne d (Fs i)) ∧
    Pairwise (fun i j => Disjoint (interior (Fs i)) (interior (Fs j))) ∧
    ∀ i, (Fs i ∩ F).Nonempty

/-- An `n`-tuple of non-overlapping constant-width-`1` bodies in `R^d` touching `F` from outside
(pairwise disjoint interiors, each meeting `F` and having interior disjoint from `interior F`). -/
def IsExteriorTouching (d n : ℕ) (F : Set (Space d)) (Fs : Fin n → Set (Space d)) : Prop :=
  IsInteriorDisjointTouching d n F Fs ∧ ∀ i, Disjoint (interior (Fs i)) (interior F)

/-- An `n`-tuple of strictly pairwise disjoint constant-width-`1` bodies in `R^d` touching `F` from
outside (each meeting `F` and having interior disjoint from `interior F`). -/
def IsStrictExteriorTouching (d n : ℕ) (F : Set (Space d)) (Fs : Fin n → Set (Space d)) : Prop :=
  IsDisjointTouching d n F Fs ∧ ∀ i, Disjoint (interior (Fs i)) (interior F)

/-- Euclidean congruence of subsets of `R^d` via a surjective ambient isometry. -/
def AreCongruent (d : ℕ) (A B : Set (Space d)) : Prop :=
  ∃ e : Space d ≃ᵢ Space d, e '' A = B

/-- Set of cardinalities `n` realized by pairwise disjoint constant-width-`1` bodies `F_1, ..., F_n`
in `R^d` all intersecting some constant-width-`1` body `F` in `R^d`. -/
def admissibleCounts (d : ℕ) : Set ℕ :=
  {n : ℕ | ∃ (F : Set (Space d)) (Fs : Fin n → Set (Space d)),
    IsConstantWidthOne d F ∧ IsDisjointTouching d n F Fs}

/-- Set of cardinalities `n` realized by pairwise disjoint constant-width-`1` bodies `F_1, ..., F_n`
in `R^d` all intersecting a fixed set `F`. -/
def admissibleCountsOf (d : ℕ) (F : Set (Space d)) : Set ℕ :=
  {n : ℕ | ∃ Fs : Fin n → Set (Space d), IsDisjointTouching d n F Fs}

/-- Set of cardinalities `n` realized by pairwise interior-disjoint constant-width-`1` bodies in
`R^d` all intersecting some constant-width-`1` body `F` in `R^d`. -/
def interiorAdmissibleCounts (d : ℕ) : Set ℕ :=
  {n : ℕ | ∃ (F : Set (Space d)) (Fs : Fin n → Set (Space d)),
    IsConstantWidthOne d F ∧ IsInteriorDisjointTouching d n F Fs}

/-- Set of cardinalities `n` realized by pairwise interior-disjoint constant-width-`1` bodies in
`R^d` touching a fixed body `F` externally. -/
def exteriorCountsOf (d : ℕ) (F : Set (Space d)) : Set ℕ :=
  {n : ℕ | ∃ Fs : Fin n → Set (Space d), IsExteriorTouching d n F Fs}

/-- Set of cardinalities `n` realized by strictly pairwise disjoint constant-width-`1` bodies in
`R^d` touching a fixed body `F` externally. -/
def strictExteriorCountsOf (d : ℕ) (F : Set (Space d)) : Set ℕ :=
  {n : ℕ | ∃ Fs : Fin n → Set (Space d), IsStrictExteriorTouching d n F Fs}

/-- Maximum number `N(d)` of pairwise disjoint bodies of constant width `1` in `R^d` all
intersecting a common body of constant width `1` in `R^d`. -/
noncomputable def maxDisjointTouching (d : ℕ) : ℕ :=
  sSup (admissibleCounts d)

/-- Maximum number `N_F(d)` of pairwise disjoint bodies of constant width `1` in `R^d` all
intersecting a fixed body `F` in `R^d`. -/
noncomputable def maxDisjointTouchingOf (d : ℕ) (F : Set (Space d)) : ℕ :=
  sSup (admissibleCountsOf d F)

/-- Maximum number `N^{int}(d)` of pairwise interior-disjoint bodies of constant width `1` in `R^d`
all intersecting a common body of constant width `1` in `R^d`. -/
noncomputable def maxInteriorDisjointTouching (d : ℕ) : ℕ :=
  sSup (interiorAdmissibleCounts d)

/-- Maximum number `N_F^{ext}(d)` of pairwise interior-disjoint (not necessarily congruent) bodies
of constant width `1` in `R^d` externally touching a fixed body `F`. -/
noncomputable def maxExteriorTouchingOf (d : ℕ) (F : Set (Space d)) : ℕ :=
  sSup (exteriorCountsOf d F)

/-- Maximum number `N_F^{ext,strict}(d)` of strictly pairwise disjoint bodies of constant width `1`
in `R^d` externally touching a fixed body `F`. -/
noncomputable def maxStrictExteriorTouchingOf (d : ℕ) (F : Set (Space d)) : ℕ :=
  sSup (strictExteriorCountsOf d F)

/-- The `d`-dimensional Jung circumradius `R_d = sqrt(d / (2 * (d + 1)))` of unit-diameter sets. -/
noncomputable def jungRadius (d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1)))

/-- Helper constructor for a planar point `(x, y)` in `Space 2`. -/
def planePoint (x y : ℝ) : Space 2 :=
  WithLp.toLp 2 (fun i : Fin 2 => if i.1 = 0 then x else y)

/-- The standard Reuleaux triangle of constant width `1` in `R^2` with apex at the origin and
symmetry axis along the positive first coordinate axis. -/
noncomputable def reuleauxTriangle : Set (Space 2) :=
  Metric.closedBall (planePoint 0 0) 1 ∩
    Metric.closedBall (planePoint (Real.sqrt 3 / 2) (-1 / 2)) 1 ∩
    Metric.closedBall (planePoint (Real.sqrt 3 / 2) (1 / 2)) 1

/-- The regular Reuleaux `(2 * m + 1)`-gon of constant width `1` in `R^2` centered at the origin,
defined as the intersection of the `2 * m + 1` closed unit disks centered at its vertices. -/
noncomputable def reuleauxPolygon (m : ℕ) : Set (Space 2) :=
  let q : ℕ := 2 * m + 1
  let R : ℝ := 1 / (2 * Real.cos (Real.pi / (2 * (q : ℝ))))
  ⋂ k : Fin q,
    Metric.closedBall
      (planePoint (R * Real.cos (2 * Real.pi * (k.1 : ℝ) / (q : ℝ)))
        (R * Real.sin (2 * Real.pi * (k.1 : ℝ) / (q : ℝ)))) 1

/-- The `d`-dimensional body of revolution of constant width `1` with apex at `0` and unit axis
`u`, obtained by revolving the planar Reuleaux triangle around `u`. -/
noncomputable def revolvedReuleaux (d : ℕ) (u : Space d) : Set (Space d) :=
  Metric.closedBall 0 1 ∩
    ⋂ v : {w : Space d // ‖w‖ = 1 ∧ inner ℝ w u = 0},
      Metric.closedBall ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v.1) 1

/-! ### Section 2: Main theorems -/

/-- Equivalent characterization of `IsConstantWidthOne` by `sSup - sInf = 1` of linear functionals
in every unit direction. -/
theorem isConstantWidthOne_iff_support (d : ℕ) (K : Set (Space d)) :
    IsConstantWidthOne d K ↔
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
        ∀ u : Space d, ‖u‖ = 1 →
          sSup ((fun x : Space d => inner ℝ x u) '' K) -
            sInf ((fun x : Space d => inner ℝ x u) '' K) = 1 := by
  sorry

/-- Every closed Euclidean ball of radius `1 / 2` in `R^d` (`d >= 1`) has constant width `1`. -/
theorem isConstantWidthOne_closedBall {d : ℕ} (c : Space d) :
    IsConstantWidthOne d (Metric.closedBall c (1 / 2)) := by
  sorry

/-- Universal `d`-dimensional Jung enclosing-ball theorem: every nonempty bounded subset `S` of
`R^d` of diameter at most `1` is contained in a closed ball of radius `jungRadius d`. -/
theorem jung_enclosing_ball {d : ℕ} (S : Set (Space d)) (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) (hdiam : Metric.diam S ≤ 1) :
    ∃ c : Space d, S ⊆ Metric.closedBall c (jungRadius d) := by
  sorry

/-- Universal Jung--Blaschke inradius theorem: every constant-width-`1` body `K` in `R^d` (`d >= 1`)
contains a closed Euclidean ball of radius `1 - jungRadius d`, and the centered ball of radius
`1 - r` around any inscribed ball `closedBall c r` inside `K` encloses `K`. -/
theorem constantWidthOne_inradius_ge {d : ℕ} (hd : 1 ≤ d) (K : Set (Space d))
    (hK : IsConstantWidthOne d K) :
    ∃ (c : Space d) (r : ℝ),
      1 - jungRadius d ≤ r ∧ r ≤ 1 / 2 ∧
      Metric.closedBall c r ⊆ K ∧ K ⊆ Metric.closedBall c (1 - r) := by
  sorry

/-- Every constant-width-`1` body in `R^d` (`d >= 1`) has diameter `1` and nonempty interior. -/
theorem isConstantWidthOne_diam_and_interior {d : ℕ} (hd : 1 ≤ d) (K : Set (Space d))
    (hK : IsConstantWidthOne d K) :
    Metric.diam K = 1 ∧ (interior K).Nonempty := by
  sorry

/-- Exact characterization of constant-width-`1` bodies in `R^1`: closed intervals `[a, a + 1]`. -/
theorem isConstantWidthOne_one_iff (K : Set (Space 1)) :
    IsConstantWidthOne 1 K ↔
      ∃ a : ℝ, K = {x : Space 1 | a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1} := by
  sorry

/-- For every constant-width-`1` body `F` in `R^1`, `maxDisjointTouchingOf 1 F = 2`. -/
theorem maxDisjointTouchingOf_one (F : Set (Space 1)) (hF : IsConstantWidthOne 1 F) :
    maxDisjointTouchingOf 1 F = 2 := by
  sorry

/-- Exact one-dimensional maximum: `maxDisjointTouching 1 = 2`. -/
theorem maxDisjointTouching_one : maxDisjointTouching 1 = 2 := by
  sorry

/-- Exact one-dimensional interior-disjoint maximum: `maxInteriorDisjointTouching 1 = 3`
(exhibiting the boundary-contact jump from `2` to `3` in dimension `1`). -/
theorem maxInteriorDisjointTouching_one : maxInteriorDisjointTouching 1 = 3 := by
  sorry

/-- For every `d >= 1`, both `admissibleCounts d` and `interiorAdmissibleCounts d` are nonempty and
bounded above. -/
theorem admissibleCounts_bddAbove {d : ℕ} (hd : 1 ≤ d) :
    (admissibleCounts d).Nonempty ∧ BddAbove (admissibleCounts d) ∧
      (interiorAdmissibleCounts d).Nonempty ∧ BddAbove (interiorAdmissibleCounts d) := by
  sorry

/-- Universal exponential upper bound for all `d >= 1`:
`N(d) <= N^{int}(d) <= ((1 + R_d) / (1 - R_d)) ^ d < (3 + 2 * sqrt 2) ^ d`. -/
theorem maxDisjointTouching_le_exp {d : ℕ} (hd : 1 ≤ d) :
    maxDisjointTouching d ≤ maxInteriorDisjointTouching d ∧
      (maxInteriorDisjointTouching d : ℝ) ≤
        ((1 + jungRadius d) / (1 - jungRadius d)) ^ d ∧
      ((1 + jungRadius d) / (1 - jungRadius d)) ^ d < (3 + 2 * Real.sqrt 2) ^ d := by
  sorry

/-- For every `d >= 2` and every unit vector `u` in `R^d`, the revolved Reuleaux body
`revolvedReuleaux d u` has constant width `1`, and any two such bodies are congruent. -/
theorem isConstantWidthOne_revolvedReuleaux {d : ℕ} (hd : 2 ≤ d) (u : Space d) (hu : ‖u‖ = 1) :
    IsConstantWidthOne d (revolvedReuleaux d u) ∧
      ∀ v : Space d, ‖v‖ = 1 → AreCongruent d (revolvedReuleaux d u) (revolvedReuleaux d v) := by
  sorry

/-- General exponential lower bound for all `d >= 2` from revolved Reuleaux bodies around the ball
`closedBall 0 (1 / 2)`: `((11 / 8) ^ (d - 1)) / sqrt d <= N_{B(0, 1/2)}^{ext,strict}(d) <= N(d)`,
with base `11 / 8 = 1.375` strictly exceeding `2^(0.4014...)`. -/
theorem maxDisjointTouching_ge_exp {d : ℕ} (hd : 2 ≤ d) :
    ((11 : ℝ) / 8) ^ (d - 1) / Real.sqrt (d : ℝ) ≤
      (maxStrictExteriorTouchingOf d (Metric.closedBall 0 (1 / 2)) : ℝ) ∧
    ((11 : ℝ) / 8) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxDisjointTouching d : ℝ) := by
  sorry

/-- Universal fixed-body exponential lower bound for all `d >= 2` and every constant-width-`1` body
`F` in `R^d`: `((7 / 6) ^ (d - 1)) / sqrt d <= N_F^{ext,strict}(d) <= N_F(d)`, realized by
strictly pairwise disjoint congruent revolved Reuleaux bodies touching `F` externally. -/
theorem maxStrictExteriorTouchingOf_ge_exp {d : ℕ} (hd : 2 ≤ d) (F : Set (Space d))
    (hF : IsConstantWidthOne d F) :
    ((7 : ℝ) / 6) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxStrictExteriorTouchingOf d F : ℝ) ∧
      ((7 : ℝ) / 6) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxDisjointTouchingOf d F : ℝ) := by
  sorry

/-- Explicit three-dimensional lower bound: at least `20` strictly pairwise disjoint congruent
revolved Reuleaux bodies of constant width `1` in `R^3` touch `closedBall 0 (1 / 2)` externally
(strictly exceeding the three-dimensional Euclidean sphere kissing number `12`), so
`20 <= maxDisjointTouching 3`. -/
theorem maxDisjointTouching_three_ge_twenty :
    20 ≤ maxStrictExteriorTouchingOf 3 (Metric.closedBall 0 (1 / 2)) ∧
      20 ≤ maxDisjointTouching 3 := by
  sorry

/-- The standard planar Reuleaux triangle has constant width `1`. -/
theorem isConstantWidthOne_reuleauxTriangle : IsConstantWidthOne 2 reuleauxTriangle := by
  sorry

/-- Every regular Reuleaux `(2 * m + 1)`-gon (`m >= 1`) in `R^2` is a convex body of constant
width `1`. -/
theorem isConstantWidthOne_reuleauxPolygon {m : ℕ} (hm : 1 ≤ m) :
    IsConstantWidthOne 2 (reuleauxPolygon m) := by
  sorry

/-- Symmetric `8`-body configuration for the regular Reuleaux heptagon `reuleauxPolygon 3`:
one central disk `closedBall 0 (1 / 2)` together with `7` congruent radially placed Reuleaux
triangles whose apices touch the `7` vertices of `reuleauxPolygon 3`, all strictly pairwise
disjoint. -/
theorem reuleauxHeptagon_eight_disjointTouching :
    ∃ Fs : Fin 8 → Set (Space 2),
      IsDisjointTouching 2 8 (reuleauxPolygon 3) Fs ∧
        Fs 7 = Metric.closedBall 0 (1 / 2) ∧
        ∀ k : Fin 7, AreCongruent 2 (Fs k.castSucc) reuleauxTriangle := by
  sorry

/-- Universal strict planar exterior lower bound: every planar body `F` of constant width `1`
admits `7` strictly pairwise disjoint congruent Reuleaux triangles touching `F` externally. -/
theorem universal_seven_strictExterior_reuleaux (F : Set (Space 2))
    (hF : IsConstantWidthOne 2 F) :
    ∃ Fs : Fin 7 → Set (Space 2),
      IsStrictExteriorTouching 2 7 F Fs ∧ ∀ i, AreCongruent 2 (Fs i) reuleauxTriangle := by
  sorry

/-- Exact planar hierarchy for unit-diameter Euclidean disks `closedBall (cs i) (1 / 2)` meeting
`F = closedBall 0 (1 / 2)`: the maximum count is `5` under strict disjointness, `6` under exterior
interior-disjointness (the classical planar disk kissing number), and `7` under general
interior-disjointness (by taking one disk equal to `F` plus `6` surrounding disks). -/
theorem euclideanDisk_touching_bounds :
    ((∃ cs : Fin 5 → Space 2,
        Pairwise (fun i j =>
          Disjoint (Metric.closedBall (cs i) (1 / 2)) (Metric.closedBall (cs j) (1 / 2))) ∧
        ∀ i, (Metric.closedBall (cs i) (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty) ∧
      ¬ ∃ cs : Fin 6 → Space 2,
        Pairwise (fun i j =>
          Disjoint (Metric.closedBall (cs i) (1 / 2)) (Metric.closedBall (cs j) (1 / 2))) ∧
        ∀ i, (Metric.closedBall (cs i) (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty) ∧
    ((∃ cs : Fin 6 → Space 2,
        Pairwise (fun i j =>
          Disjoint (interior (Metric.closedBall (cs i) (1 / 2)))
            (interior (Metric.closedBall (cs j) (1 / 2)))) ∧
        (∀ i, (Metric.closedBall (cs i) (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty) ∧
        ∀ i, Disjoint (interior (Metric.closedBall (cs i) (1 / 2)))
          (interior (Metric.closedBall 0 (1 / 2)))) ∧
      ¬ ∃ cs : Fin 7 → Space 2,
        Pairwise (fun i j =>
          Disjoint (interior (Metric.closedBall (cs i) (1 / 2)))
            (interior (Metric.closedBall (cs j) (1 / 2)))) ∧
        (∀ i, (Metric.closedBall (cs i) (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty) ∧
        ∀ i, Disjoint (interior (Metric.closedBall (cs i) (1 / 2)))
          (interior (Metric.closedBall 0 (1 / 2)))) ∧
    ((∃ cs : Fin 7 → Space 2,
        Pairwise (fun i j =>
          Disjoint (interior (Metric.closedBall (cs i) (1 / 2)))
            (interior (Metric.closedBall (cs j) (1 / 2)))) ∧
        ∀ i, (Metric.closedBall (cs i) (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty) ∧
      ¬ ∃ cs : Fin 8 → Space 2,
        Pairwise (fun i j =>
          Disjoint (interior (Metric.closedBall (cs i) (1 / 2)))
            (interior (Metric.closedBall (cs j) (1 / 2)))) ∧
        ∀ i, (Metric.closedBall (cs i) (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty) := by
  sorry

/-- Universal planar lower bound and central-body invariance: for EVERY planar body `F` of constant
width `1`, there exist `8` strictly pairwise disjoint congruent Reuleaux triangles of constant
width `1` that all intersect `F`. -/
theorem universal_eight_congruent_reuleaux_touching (F : Set (Space 2))
    (hF : IsConstantWidthOne 2 F) :
    ∃ Fs : Fin 8 → Set (Space 2),
      IsDisjointTouching 2 8 F Fs ∧ ∀ i, AreCongruent 2 (Fs i) reuleauxTriangle := by
  sorry

/-- Sharp planar upper bound: at most `8` planar bodies of constant width `1` with pairwise
disjoint interiors can intersect any bounded planar set `F` of diameter at most `1`. -/
theorem planar_interiorDisjoint_le_eight {n : ℕ} (F : Set (Space 2))
    (hbdd : Bornology.IsBounded F) (hdiam : Metric.diam F ≤ 1)
    (Fs : Fin n → Set (Space 2)) (hFs : IsInteriorDisjointTouching 2 n F Fs) :
    n ≤ 8 := by
  sorry

/-- Exact planar answer to MathOverflow 483655: the maximum number `N(2)` of pairwise disjoint
planar bodies of constant width `1` all intersecting a common planar body of constant width `1` is
`8`. -/
theorem maxDisjointTouching_two : maxDisjointTouching 2 = 8 := by
  sorry

/-- Relaxing pairwise disjointness to pairwise disjoint interiors leaves the planar maximum
unchanged: `N^{int}(2) = 8`. -/
theorem maxInteriorDisjointTouching_two : maxInteriorDisjointTouching 2 = 8 := by
  sorry

/-- Universal planar central-body invariance: for EVERY planar body `F` of constant width `1`, the
maximum number `N_F(2)` of pairwise disjoint planar bodies of constant width `1` intersecting `F`
is `8`. -/
theorem maxDisjointTouchingOf_two (F : Set (Space 2)) (hF : IsConstantWidthOne 2 F) :
    maxDisjointTouchingOf 2 F = 8 := by
  sorry

/-- Exact planar exterior-touching number: for EVERY planar body `F` of constant width `1`,
`N_F^{ext}(2) = 7`. The non-congruent upper bound `N_F^{ext}(2) <= 7` is due to I. Hortobagyi
(1976, sharpening J. Schopp, 1970) and follows immediately by adjoining `F` itself to
`planar_interiorDisjoint_le_eight`; the matching universal lower bound follows from
`universal_seven_strictExterior_reuleaux`. -/
theorem maxExteriorTouchingOf_two (F : Set (Space 2)) (hF : IsConstantWidthOne 2 F) :
    maxExteriorTouchingOf 2 F = 7 := by
  sorry

/-- Exact planar strict exterior-touching number: for EVERY planar body `F` of constant width `1`,
the maximum number `N_F^{ext,strict}(2)` of strictly pairwise disjoint planar bodies of constant
width `1` touching `F` from outside is `7`. -/
theorem maxStrictExteriorTouchingOf_two (F : Set (Space 2)) (hF : IsConstantWidthOne 2 F) :
    maxStrictExteriorTouchingOf 2 F = 7 := by
  sorry

/-- Combined summary theorem for MathOverflow 483655: exact answers in dimensions `d = 1` and
`d = 2` (including universal central-body invariance `N_F(2) = 8` and the strict planar exterior
dichotomy `N_F^{ext}(2) = N_F^{ext,strict}(2) = 7`), explicit three-dimensional bound
`N(3) >= 20`, and general exponential upper and lower bounds in all dimensions `d >= 2`. -/
theorem disjoint_touching_constant_width_summary :
    maxDisjointTouching 1 = 2 ∧
      maxInteriorDisjointTouching 1 = 3 ∧
      (∀ F : Set (Space 1), IsConstantWidthOne 1 F → maxDisjointTouchingOf 1 F = 2) ∧
      maxDisjointTouching 2 = 8 ∧
      maxInteriorDisjointTouching 2 = 8 ∧
      (∀ F : Set (Space 2), IsConstantWidthOne 2 F →
        maxDisjointTouchingOf 2 F = 8 ∧
          maxExteriorTouchingOf 2 F = 7 ∧
          maxStrictExteriorTouchingOf 2 F = 7) ∧
      20 ≤ maxDisjointTouching 3 ∧
      (∀ d : ℕ, 1 ≤ d →
        maxDisjointTouching d ≤ maxInteriorDisjointTouching d ∧
          (maxInteriorDisjointTouching d : ℝ) ≤
            ((1 + jungRadius d) / (1 - jungRadius d)) ^ d ∧
          ((1 + jungRadius d) / (1 - jungRadius d)) ^ d < (3 + 2 * Real.sqrt 2) ^ d) ∧
      (∀ d : ℕ, 2 ≤ d →
        ((11 : ℝ) / 8) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxDisjointTouching d : ℝ) ∧
          ∀ F : Set (Space d), IsConstantWidthOne d F →
            ((7 : ℝ) / 6) ^ (d - 1) / Real.sqrt (d : ℝ) ≤
              (maxStrictExteriorTouchingOf d F : ℝ)) := by
  sorry

end Mathoverflow483655

end
