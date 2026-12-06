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

/-! ### Section 2: Constant-width foundations, Jung's theorem, and Jung--Blaschke inradius -/

private noncomputable def sFun {d : ℕ} (K : Set (Space d)) (u : Space d) : ℝ :=
  sSup ((fun x : Space d => inner ℝ x u) '' K)

private noncomputable def infFun {d : ℕ} (K : Set (Space d)) (u : Space d) : ℝ :=
  sInf ((fun x : Space d => inner ℝ x u) '' K)

private lemma proj_compact_nonempty {d : ℕ} {K : Set (Space d)} (hne : K.Nonempty)
    (hK : IsCompact K) (u : Space d) :
    ((fun x : Space d => inner ℝ x u) '' K).Nonempty ∧
      IsCompact ((fun x : Space d => inner ℝ x u) '' K) :=
  ⟨hne.image _, hK.image (continuous_id.inner continuous_const)⟩

private lemma real_diam_eq_sSup_sub_sInf {S : Set ℝ} (hne : S.Nonempty) (hS : IsCompact S) :
    Metric.diam S = sSup S - sInf S := by
  have hbdd : BddAbove S := hS.isBounded.bddAbove
  have hbdd' : BddBelow S := hS.isBounded.bddBelow
  have hsup : sSup S ∈ S := hS.sSup_mem hne
  have hinf : sInf S ∈ S := hS.sInf_mem hne
  have hle : sInf S ≤ sSup S := csInf_le hbdd' hsup
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hle) (fun a ha b hb => ?_)
    rw [Real.dist_eq, abs_le]
    have ha1 : sInf S ≤ a := csInf_le hbdd' ha
    have ha2 : a ≤ sSup S := le_csSup hbdd ha
    have hb1 : sInf S ≤ b := csInf_le hbdd' hb
    have hb2 : b ≤ sSup S := le_csSup hbdd hb
    constructor <;> linarith
  · have hd := Metric.dist_le_diam_of_mem hS.isBounded hsup hinf
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hd

/-- Equivalent characterization of `IsConstantWidthOne` by `sSup - sInf = 1` of linear functionals
in every unit direction. -/
theorem isConstantWidthOne_iff_support (d : ℕ) (K : Set (Space d)) :
    IsConstantWidthOne d K ↔
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
        ∀ u : Space d, ‖u‖ = 1 →
          sSup ((fun x : Space d => inner ℝ x u) '' K) -
            sInf ((fun x : Space d => inner ℝ x u) '' K) = 1 := by
  refine ⟨fun ⟨hne, hK, hcv, hw⟩ => ⟨hne, hK, hcv, fun u hu => ?_⟩,
    fun ⟨hne, hK, hcv, hw⟩ => ⟨hne, hK, hcv, fun u hu => ?_⟩⟩
  · rcases proj_compact_nonempty hne hK u with ⟨pne, pcp⟩
    rw [← real_diam_eq_sSup_sub_sInf pne pcp, hw u hu]
  · rcases proj_compact_nonempty hne hK u with ⟨pne, pcp⟩
    rw [real_diam_eq_sSup_sub_sInf pne pcp, hw u hu]

private lemma infFun_eq_neg_suppFun_neg {d : ℕ} {K : Set (Space d)} (hne : K.Nonempty)
    (hK : IsCompact K) (u : Space d) :
    infFun K u = -sFun K (-u) := by
  rcases proj_compact_nonempty hne hK u with ⟨pne, pcp⟩
  rcases proj_compact_nonempty hne hK (-u) with ⟨nne, ncp⟩
  rcases ncp.sSup_mem nne with ⟨x₀, hx₀, hx₀eq⟩
  rcases pcp.sInf_mem pne with ⟨x₁, hx₁, hx₁eq⟩
  dsimp [infFun, sFun]
  refine le_antisymm ?_ ?_
  · have h1 : inner ℝ x₀ u ∈ (fun x : Space d => inner ℝ x u) '' K := ⟨x₀, hx₀, rfl⟩
    have h2 : sInf ((fun x : Space d => inner ℝ x u) '' K) ≤ inner ℝ x₀ u :=
      csInf_le pcp.isBounded.bddBelow h1
    have h3 : inner ℝ x₀ (-u) = -inner ℝ x₀ u := inner_neg_right x₀ u
    linarith
  · have h1 : inner ℝ x₁ (-u) ∈ (fun x : Space d => inner ℝ x (-u)) '' K := ⟨x₁, hx₁, rfl⟩
    have h2 : inner ℝ x₁ (-u) ≤ sSup ((fun x : Space d => inner ℝ x (-u)) '' K) :=
      le_csSup ncp.isBounded.bddAbove h1
    have h3 : inner ℝ x₁ (-u) = -inner ℝ x₁ u := inner_neg_right x₁ u
    linarith

private lemma inner_le_suppFun {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) {x : Space d}
    (hx : x ∈ K) (u : Space d) : inner ℝ x u ≤ sFun K u :=
  le_csSup (hK.image (continuous_id.inner continuous_const)).isBounded.bddAbove ⟨x, hx, rfl⟩

private lemma infFun_le_inner {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) {x : Space d}
    (hx : x ∈ K) (u : Space d) : infFun K u ≤ inner ℝ x u :=
  csInf_le (hK.image (continuous_id.inner continuous_const)).isBounded.bddBelow ⟨x, hx, rfl⟩

private lemma exists_mem_suppFun {d : ℕ} {K : Set (Space d)} (hne : K.Nonempty)
    (hK : IsCompact K) (u : Space d) : ∃ x ∈ K, inner ℝ x u = sFun K u :=
  (hK.image (continuous_id.inner continuous_const)).sSup_mem (hne.image _)

private lemma exists_mem_infFun {d : ℕ} {K : Set (Space d)} (hne : K.Nonempty)
    (hK : IsCompact K) (u : Space d) : ∃ x ∈ K, inner ℝ x u = infFun K u :=
  (hK.image (continuous_id.inner continuous_const)).sInf_mem (hne.image _)

private lemma suppFun_add_neg {d : ℕ} {K : Set (Space d)} (hK : IsConstantWidthOne d K)
    {u : Space d} (hu : ‖u‖ = 1) : sFun K u + sFun K (-u) = 1 := by
  have hw := ((isConstantWidthOne_iff_support d K).mp hK).2.2.2 u hu
  change sFun K u - infFun K u = 1 at hw
  rw [infFun_eq_neg_suppFun_neg hK.1 hK.2.1 u] at hw
  linarith

private lemma cw_of_diam_le_and_chord {d : ℕ} {K : Set (Space d)} (hne : K.Nonempty)
    (hK : IsCompact K) (hcv : Convex ℝ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (hchord : ∀ u : Space d, ‖u‖ = 1 → ∃ x ∈ K, ∃ y ∈ K, 1 ≤ inner ℝ (y - x) u) :
    IsConstantWidthOne d K := by
  rw [isConstantWidthOne_iff_support]
  refine ⟨hne, hK, hcv, fun u hu => le_antisymm ?_ ?_⟩
  · obtain ⟨y, hy, hyeq⟩ := exists_mem_suppFun hne hK u
    obtain ⟨x, hx, hxeq⟩ := exists_mem_infFun hne hK u
    change sFun K u - infFun K u ≤ 1
    rw [← hyeq, ← hxeq, ← inner_sub_left]
    calc inner ℝ (y - x) u ≤ ‖y - x‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist y x := by rw [hu, mul_one, dist_eq_norm]
      _ ≤ 1 := hdiam y hy x hx
  · obtain ⟨x, hx, y, hy, hxy⟩ := hchord u hu
    have hy' : inner ℝ y u ≤ sFun K u := inner_le_suppFun hK hy u
    have hx' : infFun K u ≤ inner ℝ x u := infFun_le_inner hK hx u
    rw [inner_sub_left] at hxy
    change 1 ≤ sFun K u - infFun K u
    linarith

private lemma unit_vec_exists {d : ℕ} (hd : 1 ≤ d) : ∃ u : Space d, ‖u‖ = 1 := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  exact ⟨EuclideanSpace.single i₀ 1, by simp⟩

private lemma cw_dist_le_one {d : ℕ} {K : Set (Space d)} (hK : IsConstantWidthOne d K)
    {x y : Space d} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  rw [dist_eq_norm]
  by_cases hxy : x - y = 0
  · simp [hxy]
  · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
    let u : Space d := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hn)]
    have hw := ((isConstantWidthOne_iff_support d K).mp hK).2.2.2 u hu
    have h1 : inner ℝ x u ≤ sFun K u := inner_le_suppFun hK.2.1 hx u
    have h2 : infFun K u ≤ inner ℝ y u := infFun_le_inner hK.2.1 hy u
    have h3 : inner ℝ (x - y) u ≤ 1 := by
      rw [inner_sub_left]; change sFun K u - infFun K u = 1 at hw; linarith
    have h4 : inner ℝ (x - y) u = ‖x - y‖ := by
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rwa [h4] at h3

private noncomputable def trIsom {d : ℕ} (v : Space d) : Space d ≃ᵢ Space d :=
  IsometryEquiv.vaddConst v

private lemma isConstantWidthOne_isometry {d : ℕ} {K : Set (Space d)}
    (hK : IsConstantWidthOne d K) (e : Space d ≃ᵢ Space d) :
    IsConstantWidthOne d (e '' K) := by
  let f : Space d → Space d := fun x => e x - e 0
  have hf0 : f 0 = 0 := sub_self (e 0)
  have hf_sub : ∀ x y : Space d, ‖f x - f y‖ = ‖x - y‖ := fun x y => by
    have hsub : f x - f y = e x - e y := by simp [f]
    rw [hsub, ← dist_eq_norm, e.dist_eq, dist_eq_norm]
  have hf_norm : ∀ x : Space d, ‖f x‖ = ‖x‖ := fun x => by
    simpa [hf0] using hf_sub x 0
  have hf_inner : ∀ x y : Space d, inner ℝ (f x) (f y) = inner ℝ x y := fun x y => by
    have hfx : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hf_norm]
    have hfy : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by rw [hf_norm]
    have h1 : ‖f x‖ ^ 2 - 2 * inner ℝ (f x) (f y) + ‖f y‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
      rw [← norm_sub_sq_real, ← norm_sub_sq_real, hf_sub]
    linarith
  have hf_lin : ∀ (s t : ℝ) (x y : Space d), f (s • x + t • y) = s • f x + t • f y := by
    intro s t x y
    let z : Space d := f (s • x + t • y) - (s • f x + t • f y)
    suffices h0 : ‖z‖ ^ 2 = 0 from
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg z]))
    rw [← real_inner_self_eq_norm_sq]
    have hlin : ∀ w : Space d, inner ℝ (f w) z = inner ℝ w (s • x + t • y - (s • x + t • y)) := by
      intro w
      simp only [z, inner_sub_right, inner_add_right, inner_smul_right, hf_inner]
    have h1 := hlin (s • x + t • y)
    have h2 := hlin x
    have h3 := hlin y
    simp only [sub_self, inner_zero_right] at h1 h2 h3
    have hexp : inner ℝ z z = inner ℝ (f (s • x + t • y)) z -
        s * inner ℝ (f x) z - t * inner ℝ (f y) z := by
      dsimp only [z]
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]; ring
    rw [hexp, h1, h2, h3]; ring
  have he : ∀ x : Space d, e x = f x + e 0 := fun x => by simp [f]
  rw [isConstantWidthOne_iff_support] at hK ⊢
  rcases hK with ⟨hne, hcp, hcv, hw⟩
  have hcv' : Convex ℝ (e '' K) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨s • a + t • b, hcv ha hb hs ht hst, ?_⟩
    rw [he (s • a + t • b), he a, he b, hf_lin s t a b, smul_add, smul_add]
    calc s • f a + t • f b + e 0
        = s • f a + t • f b + (s + t) • e 0 := by rw [hst, one_smul]
      _ = s • f a + s • e 0 + (t • f b + t • e 0) := by rw [add_smul]; abel
  refine ⟨hne.image e, hcp.image e.continuous, hcv', fun u hu => ?_⟩
  let v : Space d := e.symm (u + e 0)
  have hfv : f v = u := by simp [f, v]
  have hv : ‖v‖ = 1 := by rw [← hf_norm v, hfv, hu]
  have hinner : ∀ x : Space d, inner ℝ (e x) u = inner ℝ x v + inner ℝ (e 0) u := fun x => by
    rw [he x, inner_add_left, ← hfv, hf_inner]
  have himg : (fun y : Space d => inner ℝ y u) '' (e '' K) =
      (fun r : ℝ => r + inner ℝ (e 0) u) '' ((fun x : Space d => inner ℝ x v) '' K) := by
    ext r; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨inner ℝ x v, ⟨x, hx, rfl⟩, (hinner x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, hinner x⟩
  rcases proj_compact_nonempty hne hcp v with ⟨pne, pcp⟩
  rcases proj_compact_nonempty (hne.image e) (hcp.image e.continuous) u with ⟨qne, qcp⟩
  rw [← real_diam_eq_sSup_sub_sInf qne qcp, himg]
  have hiso : Isometry (fun r : ℝ => r + inner ℝ (e 0) u) := isometry_add_right _
  rw [hiso.diam_image, real_diam_eq_sSup_sub_sInf pne pcp, hw v hv]

private lemma cwTr {d : ℕ} {K : Set (Space d)}
    (hK : IsConstantWidthOne d K) (v : Space d) :
    IsConstantWidthOne d ((fun x => v + x) '' K) := by
  have heq : (fun x => v + x) '' K = trIsom v '' K := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [trIsom, add_comm]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [trIsom, add_comm]⟩
  rw [heq]; exact isConstantWidthOne_isometry hK (trIsom v)

private lemma areCongruent_refl {d : ℕ} (A : Set (Space d)) : AreCongruent d A A :=
  ⟨IsometryEquiv.refl _, Set.image_id A⟩

private lemma areCongruent_translate {d : ℕ} (A : Set (Space d)) (v : Space d) :
    AreCongruent d ((fun x => v + x) '' A) A := by
  refine ⟨(trIsom v).symm, ?_⟩
  ext x; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa [trIsom] using hy
  · intro hx
    exact ⟨v + x, ⟨x, hx, rfl⟩, by simp [trIsom]⟩

/-- Every closed Euclidean ball of radius `1 / 2` in `R^d` (`d >= 1`) has constant width `1`. -/
theorem isConstantWidthOne_closedBall {d : ℕ} (c : Space d) :
    IsConstantWidthOne d (Metric.closedBall c (1 / 2)) := by
  refine cw_of_diam_le_and_chord
    ⟨c, Metric.mem_closedBall_self (by norm_num)⟩
    (isCompact_closedBall c (1 / 2))
    (convex_closedBall c (1 / 2))
    (fun x hx y hy => ?_)
    (fun u hu => ?_)
  · calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = dist x c + dist y c := by rw [dist_comm c y]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hx hy
      _ = 1 := by norm_num
  · refine ⟨c - (1 / 2 : ℝ) • u, ?_, c + (1 / 2 : ℝ) • u, ?_, ?_⟩
    · simp [Metric.mem_closedBall, norm_smul, hu]
    · simp [Metric.mem_closedBall, norm_smul, hu]
    · have hsub : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by
        ext i; simp; ring
      rw [hsub, real_inner_self_eq_norm_sq, hu]; norm_num

private lemma strict_sep_point_compact_convex {d : ℕ} {C : Set (Space d)} (hne : C.Nonempty)
    (hcp : IsCompact C) (hcv : Convex ℝ C) {p : Space d} (hp : p ∉ C) :
    ∃ v : Space d, 0 < ‖v‖ ∧ ∀ y ∈ C, 0 < inner ℝ (y - p) v := by
  obtain ⟨q, hqC, hqmin⟩ :=
    hcp.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  let v : Space d := q - p
  have hvne : v ≠ 0 := fun h0 => hp (by have : q = p := sub_eq_zero.mp h0; rwa [← this])
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨v, hvpos, fun y hy => ?_⟩
  have hge : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖v‖ ^ 2 ≤ ‖v + t • (y - q)‖ ^ 2 := by
    intro t ht0 ht1
    have hmem : (1 - t) • q + t • y ∈ C := hcv hqC hy (by linarith) ht0.le (by ring)
    have hle : ‖p - q‖ ≤ ‖p - ((1 - t) • q + t • y)‖ := by
      have hd : dist p q ≤ dist p ((1 - t) • q + t • y) := isMinOn_iff.mp hqmin _ hmem
      rwa [dist_eq_norm, dist_eq_norm] at hd
    have heq1 : ‖p - q‖ = ‖v‖ := by simp [v, norm_sub_rev]
    have heq2 : p - ((1 - t) • q + t • y) = -(v + t • (y - q)) := by
      dsimp only [v]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq1, heq2, norm_neg] at hle
    exact sq_le_sq' (by linarith [norm_nonneg v]) hle
  have hdiff : 0 ≤ inner ℝ v (y - q) := by
    by_contra hlt; push Not at hlt
    by_cases hyq : y - q = 0
    · simp [hyq] at hlt
    · have hyn : 0 < ‖y - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyq)
      let t : ℝ := min 1 (-inner ℝ v (y - q) / ‖y - q‖ ^ 2)
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hyn)
      have ht1 : t ≤ 1 := min_le_left _ _
      have ht2 : t * ‖y - q‖ ^ 2 ≤ -inner ℝ v (y - q) :=
        (le_div_iff₀ hyn).mp (min_le_right _ _)
      have hexp : ‖v + t • (y - q)‖ ^ 2 =
          ‖v‖ ^ 2 + 2 * t * inner ℝ v (y - q) + t ^ 2 * ‖y - q‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
        ring
      have hsq := hge t ht0 ht1
      rw [hexp] at hsq
      have hmul : t ^ 2 * ‖y - q‖ ^ 2 ≤ t * (-inner ℝ v (y - q)) := by
        have := mul_le_mul_of_nonneg_left ht2 ht0.le
        linarith [show t * (t * ‖y - q‖ ^ 2) = t ^ 2 * ‖y - q‖ ^ 2 by ring]
      nlinarith
  have hsplit : inner ℝ (y - p) v = ‖v‖ ^ 2 + inner ℝ v (y - q) := by
    have : y - p = v + (y - q) := by simp [v]
    rw [this, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvpos
  linarith

private lemma mem_convexHull_caratheodory {d : ℕ} {A : Set (Space d)} {x : Space d}
    (hx : x ∈ convexHull ℝ A) :
    ∃ (t : Finset (Space d)) (w : Space d → ℝ),
      (t : Set (Space d)) ⊆ A ∧ t.Nonempty ∧ t.card ≤ d + 1 ∧
      (∀ y ∈ t, 0 < w y) ∧ (∑ y ∈ t, w y = 1) ∧ ∑ y ∈ t, w y • y = x := by
  let t₀ : Finset (Space d) := Caratheodory.minCardFinsetOfMemConvexHull hx
  have ht₀A : (t₀ : Set (Space d)) ⊆ A := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
  have haff : AffineIndependent ℝ ((↑) : t₀ → Space d) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
  have hmem : x ∈ convexHull ℝ (t₀ : Set (Space d)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hx
  rw [t₀.convexHull_eq] at hmem
  obtain ⟨w, hw0, hw1, hwx⟩ := hmem
  rw [t₀.centerMass_eq_of_sum_1 id hw1] at hwx
  let t : Finset (Space d) := t₀.filter fun y => w y ≠ 0
  have hsub : t ⊆ t₀ := Finset.filter_subset _ t₀
  have hcard₀ : t₀.card ≤ d + 1 := by
    obtain ⟨p₀, hp₀⟩ := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx
    let i₀ : t₀ := ⟨p₀, hp₀⟩
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
      ((↑) : t₀ → Space d) i₀).mp haff
    have hle := hli.fintype_card_le_finrank
    rw [finrank_euclideanSpace, Fintype.card_fin] at hle
    have hsc : Fintype.card {j : t₀ // j ≠ i₀} + 1 = t₀.card := by
      have h1 := Fintype.card_subtype_compl (fun j : t₀ => j = i₀)
      rw [Fintype.card_subtype_eq i₀, Fintype.card_coe] at h1
      have hpos : 0 < t₀.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
      change Fintype.card {j : t₀ // j ≠ i₀} = t₀.card - 1 at h1
      omega
    omega
  have hsum : ∑ y ∈ t, w y = 1 := (Finset.sum_filter_ne_zero (s := t₀) (f := w)).trans hw1
  have htne : t.Nonempty := Finset.nonempty_of_ne_empty fun he => by simp [he] at hsum
  refine ⟨t, w, Set.Subset.trans (Finset.coe_subset.mpr hsub) ht₀A, htne,
    (Finset.card_le_card hsub).trans hcard₀,
    fun y hy => lt_of_le_of_ne (hw0 y (hsub hy)) (Ne.symm (Finset.mem_filter.mp hy).2),
    hsum, ?_⟩
  rw [← hwx]
  refine Finset.sum_subset hsub fun y hy₀ hyt => ?_
  have hwy : w y = 0 := by
    by_contra hne
    exact hyt (Finset.mem_filter.mpr ⟨hy₀, hne⟩)
  simp [hwy]

private lemma isCompact_convexHull_space {d : ℕ} {A : Set (Space d)} (hA : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  by_cases hne : A.Nonempty
  · let S : Set (Fin (d + 1) → ℝ) :=
      {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin (d + 1), w i = 1}
    have hS : IsCompact S := by
      have hsub : S ⊆ Set.pi Set.univ (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 1) := by
        intro w ⟨hw0, hw1⟩ i _
        refine ⟨hw0 i, ?_⟩
        have hle : w i ≤ ∑ j : Fin (d + 1), w j :=
          Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
        linarith
      have hcl : IsClosed S := by
        have hSeq : S = (⋂ i : Fin (d + 1), {w : Fin (d + 1) → ℝ | 0 ≤ w i}) ∩
            {w : Fin (d + 1) → ℝ | ∑ i : Fin (d + 1), w i = 1} := by
          ext w; simp [S]
        rw [hSeq]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
    let P : Set (Fin (d + 1) → Space d) := Set.pi Set.univ (fun _ => A)
    have hP : IsCompact P := isCompact_univ_pi fun _ => hA
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Space d) → Space d :=
      fun p => ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hΦ : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul
          ((continuous_apply i).comp continuous_snd)
    have heq : convexHull ℝ A = Φ '' (S ×ˢ P) := by
      ext x; constructor
      · intro hx
        obtain ⟨t, w₀, htA, _, hcard, hwpos, hwsum, hwx⟩ := mem_convexHull_caratheodory hx
        rcases hne with ⟨a₀, ha₀⟩
        let e : Fin t.card ≃ t := t.equivFin.symm
        let pts : Fin (d + 1) → Space d := fun i =>
          if h : i.1 < t.card then (e ⟨i.1, h⟩).1 else a₀
        let wts : Fin (d + 1) → ℝ := fun i =>
          if h : i.1 < t.card then w₀ (e ⟨i.1, h⟩).1 else 0
        have hsum_eq : ∑ i : Fin (d + 1), wts i = ∑ y ∈ t, w₀ y := by
          calc ∑ i : Fin (d + 1), wts i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.1 < t.card), wts i := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp [wts, hi]
            _ = ∑ j : Fin t.card, w₀ (e j).1 := by
                symm
                refine Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hcard⟩)
                  (fun j _ => by simp [j.2])
                  (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by simp [wts, j.2])
            _ = ∑ z : t, w₀ z.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
            _ = ∑ y ∈ t, w₀ y := Finset.sum_coe_sort t w₀
        have hvec_eq : ∑ i : Fin (d + 1), wts i • pts i = ∑ y ∈ t, w₀ y • y := by
          calc ∑ i : Fin (d + 1), wts i • pts i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.1 < t.card),
                  wts i • pts i := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp [wts, hi]
            _ = ∑ j : Fin t.card, w₀ (e j).1 • (e j).1 := by
                symm
                refine Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hcard⟩)
                  (fun j _ => by simp [j.2])
                  (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by simp [wts, pts, j.2])
            _ = ∑ z : t, w₀ z.1 • z.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
            _ = ∑ y ∈ t, w₀ y • y := Finset.sum_coe_sort t (fun y => w₀ y • y)
        refine ⟨(wts, pts), ⟨⟨fun i => ?_, hsum_eq.trans hwsum⟩, fun i _ => ?_⟩,
          hvec_eq.trans hwx⟩
        · dsimp [wts]; split_ifs with h
          · exact (hwpos _ (e ⟨i.1, h⟩).2).le
          · exact le_rfl
        · dsimp [pts]; split_ifs with h
          · exact htA (e ⟨i.1, h⟩).2
          · exact ha₀
      · rintro ⟨⟨w, p⟩, ⟨⟨hw0, hw1⟩, hpA⟩, rfl⟩
        exact (convex_convexHull ℝ A).sum_mem (fun i _ => hw0 i) hw1
          (fun i _ => subset_convexHull ℝ A (hpA i (Set.mem_univ i)))
    rw [heq]
    exact (hS.prod hP).image hΦ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

/-- Universal `d`-dimensional Jung enclosing-ball theorem: every nonempty bounded subset `S` of
`R^d` of diameter at most `1` is contained in a closed ball of radius `jungRadius d`. -/
theorem jung_enclosing_ball {d : ℕ} (S : Set (Space d)) (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) (hdiam : Metric.diam S ≤ 1) :
    ∃ c : Space d, S ⊆ Metric.closedBall c (jungRadius d) := by
  let K : Set (Space d) := closure S
  have hKne : K.Nonempty := hne.closure
  have hKcp : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hKdist : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ 1 := fun a ha b hb =>
    (Metric.dist_le_diam_of_mem hbdd.closure ha hb).trans (by rwa [Metric.diam_closure])
  let rad : Space d → ℝ := fun x => sSup ((fun y : Space d => dist x y) '' K)
  have hrad_lip : ∀ x₁ x₂ : Space d, |rad x₁ - rad x₂| ≤ dist x₁ x₂ := by
    intro x₁ x₂
    have hle : ∀ a b : Space d, rad a ≤ rad b + dist a b := fun a b => by
      obtain ⟨y, hy, hyeq⟩ := (hKcp.image (continuous_const.dist continuous_id)).sSup_mem
        (hKne.image _)
      have hyeq' : rad a = dist a y := hyeq.symm
      have hby : dist b y ≤ rad b :=
        le_csSup (hKcp.image (continuous_const.dist continuous_id)).isBounded.bddAbove ⟨y, hy, rfl⟩
      linarith [dist_triangle a b y]
    rw [abs_le]; constructor <;> linarith [hle x₁ x₂, hle x₂ x₁, dist_comm x₁ x₂]
  have hrad_cont : Continuous rad :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact hrad_lip x₁ x₂).continuous
  rcases hKne with ⟨y₀, hy₀⟩
  have hy₀_rad : rad y₀ ≤ 1 := by
    obtain ⟨y, hy, hyeq⟩ := (hKcp.image (continuous_const.dist continuous_id)).sSup_mem
      ⟨_, y₀, hy₀, rfl⟩
    have hyeq' : rad y₀ = dist y₀ y := hyeq.symm
    linarith [hKdist y₀ hy₀ y hy]
  let B : Set (Space d) := Metric.closedBall y₀ 2
  obtain ⟨c, _, hcminB⟩ := (isCompact_closedBall y₀ 2).exists_isMinOn
    ⟨y₀, Metric.mem_closedBall_self (by norm_num)⟩ hrad_cont.continuousOn
  have hcmin : ∀ x : Space d, rad c ≤ rad x := by
    intro x
    by_cases hxB : x ∈ B
    · exact hcminB hxB
    · have hgt : 2 < dist x y₀ := lt_of_not_ge (by simpa [B, Metric.mem_closedBall] using hxB)
      have hxy : dist x y₀ ≤ rad x :=
        le_csSup (hKcp.image (continuous_const.dist continuous_id)).isBounded.bddAbove
          ⟨y₀, hy₀, rfl⟩
      have hcy : rad c ≤ rad y₀ := hcminB (Metric.mem_closedBall_self (by norm_num))
      linarith
  let R : ℝ := rad c
  have hR_le : ∀ y ∈ K, dist c y ≤ R := fun y hy =>
    le_csSup (hKcp.image (continuous_const.dist continuous_id)).isBounded.bddAbove ⟨y, hy, rfl⟩
  have hR0 : 0 ≤ R := (dist_nonneg).trans (hR_le y₀ hy₀)
  by_cases hRpos : R = 0
  · refine ⟨c, fun y hy => ?_⟩
    have hdy : dist y c ≤ 0 := by rw [dist_comm, ← hRpos]; exact hR_le y (subset_closure hy)
    exact Metric.mem_closedBall.mpr (hdy.trans (Real.sqrt_nonneg _))
  · have hRp : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hRpos)
    let A : Set (Space d) := {y ∈ K | dist c y = R}
    have hAne : A.Nonempty := by
      obtain ⟨y, hy, hyeq⟩ := (hKcp.image (continuous_const.dist continuous_id)).sSup_mem
        ⟨_, y₀, hy₀, rfl⟩
      exact ⟨y, hy, hyeq⟩
    have hAcp : IsCompact A :=
      hKcp.of_isClosed_subset
        (isClosed_closure.inter (isClosed_eq (continuous_const.dist continuous_id)
          continuous_const))
        Set.inter_subset_left
    have hc_mem : c ∈ convexHull ℝ A := by
      by_contra hcnot
      obtain ⟨v, hvn, hvsep⟩ := strict_sep_point_compact_convex (hAne.mono (subset_convexHull ℝ A))
        (isCompact_convexHull_space hAcp) (convex_convexHull ℝ A) hcnot
      have hfcont : Continuous (fun y : Space d => inner ℝ (y - c) v) :=
        (continuous_id.sub continuous_const).inner continuous_const
      obtain ⟨a₁, ha₁A, ha₁min⟩ := hAcp.exists_isMinOn hAne hfcont.continuousOn
      let m : ℝ := inner ℝ (a₁ - c) v
      have hm : 0 < m := hvsep a₁ (subset_convexHull ℝ A ha₁A)
      let U : Set (Space d) := {y : Space d | m / 2 < inner ℝ (y - c) v}
      have hUopen : IsOpen U := isOpen_lt continuous_const hfcont
      have hKdiff : IsCompact (K \ U) := hKcp.diff hUopen
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K \ U, dist c y ≤ R - δ := by
        by_cases hne' : (K \ U).Nonempty
        · obtain ⟨z, hz, hzmax⟩ := hKdiff.exists_isMaxOn hne'
            (continuous_const.dist continuous_id).continuousOn
          have hzlt : dist c z < R := lt_of_le_of_ne (hR_le z hz.1) (fun heq => by
            have hzA : z ∈ A := ⟨hz.1, heq⟩
            have hge : m ≤ inner ℝ (z - c) v := isMinOn_iff.mp ha₁min z hzA
            have hnU : ¬ m / 2 < inner ℝ (z - c) v := hz.2
            linarith)
          exact ⟨R - dist c z, by linarith, fun y hy => by
            have hle : dist c y ≤ dist c z := isMaxOn_iff.mp hzmax y hy; linarith⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne'
          exact ⟨R / 2, by linarith, fun y hy => by rw [hne'] at hy; exact hy.elim⟩
      obtain ⟨δ, hδ, hδbd⟩ := hδ_ex
      let ε : ℝ := min (δ / (2 * ‖v‖)) (m / (2 * ‖v‖ ^ 2))
      have hε : 0 < ε := lt_min (div_pos hδ (by positivity)) (div_pos hm (by positivity))
      have hlt_all : ∀ y ∈ K, dist (c + ε • v) y < R := by
        intro y hy
        by_cases hyU : y ∈ U
        · have hyin : m / 2 < inner ℝ (y - c) v := hyU
          have hsq : dist (c + ε • v) y ^ 2 < R ^ 2 := by
            rw [dist_comm, dist_eq_norm]
            have hsub : y - (c + ε • v) = (y - c) - ε • v := by abel
            rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hε.le]
            have hcy : ‖y - c‖ ^ 2 ≤ R ^ 2 := by
              have := hR_le y hy; rw [dist_comm, dist_eq_norm] at this
              exact sq_le_sq' (by linarith [norm_nonneg (y - c)]) this
            have hε2 : ε * ‖v‖ ^ 2 ≤ m / 2 := by
              have := mul_le_mul_of_nonneg_right (min_le_right (δ / (2 * ‖v‖)) (m / (2 * ‖v‖ ^ 2)))
                (sq_nonneg ‖v‖)
              have hne2 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hvn)
              have hsimp : m / (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 = m / 2 := by field_simp
              linarith
            have hmul : ε ^ 2 * ‖v‖ ^ 2 ≤ ε * (m / 2) := by
              have := mul_le_mul_of_nonneg_left hε2 hε.le
              linarith [show ε * (ε * ‖v‖ ^ 2) = ε ^ 2 * ‖v‖ ^ 2 by ring]
            nlinarith
          have hd0 : 0 ≤ dist (c + ε • v) y := dist_nonneg
          nlinarith
        · have h1 : dist c y ≤ R - δ := hδbd y ⟨hy, hyU⟩
          have h2 : ε * ‖v‖ ≤ δ / 2 := by
            have := mul_le_mul_of_nonneg_right (min_le_left (δ / (2 * ‖v‖)) (m / (2 * ‖v‖ ^ 2)))
              hvn.le
            have hne1 : ‖v‖ ≠ 0 := ne_of_gt hvn
            have hsimp : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp
            linarith
          calc dist (c + ε • v) y ≤ dist (c + ε • v) c + dist c y := dist_triangle _ c _
            _ = ε * ‖v‖ + dist c y := by
                simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hε.le]
            _ ≤ δ / 2 + (R - δ) := add_le_add h2 h1
            _ < R := by linarith
      obtain ⟨z, hz, hzeq⟩ := (hKcp.image (continuous_const.dist continuous_id)).sSup_mem
        ⟨_, y₀, hy₀, rfl⟩
      have hzeq' : rad (c + ε • v) = dist (c + ε • v) z := hzeq.symm
      have hcon : rad (c + ε • v) < R := by rw [hzeq']; exact hlt_all z hz
      linarith [hcmin (c + ε • v)]
    obtain ⟨t, w, htA, htne, hcard, hwpos, hwsum, hcc⟩ := mem_convexHull_caratheodory hc_mem
    have hsum_zero : ∑ a ∈ t, w a • (a - c) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hcc, ← Finset.sum_smul, hwsum, one_smul,
        sub_self]
    have hnormA : ∀ a ∈ t, ‖a - c‖ ^ 2 = R ^ 2 := fun a ha => by
      have h := (htA ha).2; rw [dist_comm, dist_eq_norm] at h; rw [h]
    have hlhs : ∑ a ∈ t, ∑ b ∈ t, w a * w b * ‖a - b‖ ^ 2 = 2 * R ^ 2 := by
      have hexp : ∀ a ∈ t, ∀ b ∈ t,
          ‖a - b‖ ^ 2 = 2 * R ^ 2 - 2 * inner ℝ (a - c) (b - c) := fun a ha b hb => by
        have : a - b = (a - c) - (b - c) := by abel
        rw [this, norm_sub_sq_real, hnormA a ha, hnormA b hb]; ring
      calc ∑ a ∈ t, ∑ b ∈ t, w a * w b * ‖a - b‖ ^ 2
          = ∑ a ∈ t, ∑ b ∈ t, w a * w b * (2 * R ^ 2 - 2 * inner ℝ (a - c) (b - c)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [hexp a ha b hb]
        _ = 2 * R ^ 2 * (∑ a ∈ t, w a) * (∑ b ∈ t, w b) -
              2 * inner ℝ (∑ a ∈ t, w a • (a - c)) (∑ b ∈ t, w b • (b - c)) := by
            have hp1 : ∑ a ∈ t, ∑ b ∈ t, w a * w b * (2 * R ^ 2) =
                2 * R ^ 2 * (∑ a ∈ t, w a) * (∑ b ∈ t, w b) := by
              calc ∑ a ∈ t, ∑ b ∈ t, w a * w b * (2 * R ^ 2)
                  = ∑ a ∈ t, (2 * R ^ 2 * w a) * (∑ b ∈ t, w b) :=
                      Finset.sum_congr rfl fun a _ => by
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl fun b _ => by ring
                _ = (∑ a ∈ t, 2 * R ^ 2 * w a) * (∑ b ∈ t, w b) := (Finset.sum_mul _ _ _).symm
                _ = (2 * R ^ 2 * ∑ a ∈ t, w a) * (∑ b ∈ t, w b) := by
                    rw [← Finset.mul_sum]
            have hp2 : ∑ a ∈ t, ∑ b ∈ t, w a * w b * (2 * inner ℝ (a - c) (b - c)) =
                2 * inner ℝ (∑ a ∈ t, w a • (a - c)) (∑ b ∈ t, w b • (b - c)) := by
              rw [sum_inner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [inner_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
            simp only [mul_sub, Finset.sum_sub_distrib, hp1, hp2]
        _ = 2 * R ^ 2 := by rw [hwsum, hsum_zero, inner_zero_left]; ring
    have hrhs : ∑ a ∈ t, ∑ b ∈ t, w a * w b * ‖a - b‖ ^ 2 ≤ 1 - ∑ a ∈ t, w a ^ 2 := by
      have hterm : ∀ a ∈ t, ∀ b ∈ t,
          w a * w b * ‖a - b‖ ^ 2 ≤ w a * w b * (if a = b then 0 else 1) := by
        intro a ha b hb
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hwpos a ha).le (hwpos b hb).le)
        split_ifs with hab
        · simp [hab]
        · have hd : ‖a - b‖ ≤ 1 := by
            rw [← dist_eq_norm]; exact hKdist a (htA ha).1 b (htA hb).1
          nlinarith [norm_nonneg (a - b)]
      calc ∑ a ∈ t, ∑ b ∈ t, w a * w b * ‖a - b‖ ^ 2
          ≤ ∑ a ∈ t, ∑ b ∈ t, w a * w b * (if a = b then (0 : ℝ) else 1) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
        _ = (∑ a ∈ t, w a) * (∑ b ∈ t, w b) - ∑ a ∈ t, w a ^ 2 := by
            have : ∀ a ∈ t, ∑ b ∈ t, w a * w b * (if a = b then (0 : ℝ) else 1) =
                w a * (∑ b ∈ t, w b) - w a ^ 2 := fun a ha => by
              have h1 : ∀ b ∈ t, w a * w b * (if a = b then (0 : ℝ) else 1) =
                  w a * w b - (if b = a then w a ^ 2 else 0) := fun b _ => by
                by_cases h : b = a
                · subst h; simp [sq]
                · have h' : a ≠ b := Ne.symm h; simp [h, h']
              rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_ite_eq' t a, if_pos ha]
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 1 - ∑ a ∈ t, w a ^ 2 := by rw [hwsum, one_mul]
    have hcs : 1 ≤ (t.card : ℝ) * ∑ a ∈ t, w a ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∑ a ∈ t, ∑ b ∈ t, (w a - w b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hid : ∑ a ∈ t, ∑ b ∈ t, (w a - w b) ^ 2 =
          2 * ((t.card : ℝ) * ∑ a ∈ t, w a ^ 2) - 2 * (∑ a ∈ t, w a) ^ 2 := by
        have hrow : ∀ a ∈ t, ∑ b ∈ t, (w a - w b) ^ 2 =
            (t.card : ℝ) * w a ^ 2 - 2 * w a * (∑ b ∈ t, w b) + ∑ b ∈ t, w b ^ 2 := fun a _ => by
          have hex : ∀ b ∈ t, (w a - w b) ^ 2 = w a ^ 2 - 2 * w a * w b + w b ^ 2 :=
            fun _ _ => by ring
          rw [Finset.sum_congr rfl hex, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hmul : ∑ x ∈ t, 2 * w x = 2 * ∑ x ∈ t, w x := (Finset.mul_sum _ _ _).symm
        rw [hmul]; ring
      rw [hid, hwsum, one_pow] at hnn; linarith
    have htpos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr htne.card_pos
    have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hcd : (t.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard
    have hw2 : 1 / ((d : ℝ) + 1) ≤ ∑ a ∈ t, w a ^ 2 := by
      calc 1 / ((d : ℝ) + 1) ≤ 1 / (t.card : ℝ) := one_div_le_one_div_of_le htpos hcd
        _ ≤ ∑ a ∈ t, w a ^ 2 := (div_le_iff₀ htpos).mpr (by linarith)
    have hR2 : R ^ 2 ≤ (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
      have h1 : 2 * R ^ 2 ≤ 1 - 1 / ((d : ℝ) + 1) := by linarith
      have h2 : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by field_simp; ring
      rw [h2] at h1
      rw [div_eq_mul_inv, show (2 * ((d : ℝ) + 1))⁻¹ = 2⁻¹ * ((d : ℝ) + 1)⁻¹ by
        rw [mul_inv_rev, mul_comm]]
      rw [div_eq_mul_inv] at h1; linarith
    have hRle : R ≤ jungRadius d := by
      rw [jungRadius, ← Real.sqrt_sq hR0]
      exact Real.sqrt_le_sqrt hR2
    exact ⟨c, fun y hy => Metric.mem_closedBall.mpr
      ((dist_comm y c ▸ hR_le y (subset_closure hy)).trans hRle)⟩

private lemma jungRadius_bounds {d : ℕ} (hd : 1 ≤ d) :
    0 < jungRadius d ∧ jungRadius d < 1 / Real.sqrt 2 ∧ jungRadius d < 1 := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) / (2 * ((d : ℝ) + 1)) := by positivity
  have hlt : (d : ℝ) / (2 * ((d : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsq : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) < Real.sqrt (1 / 2) :=
    Real.sqrt_lt_sqrt hpos.le hlt
  have heq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by simp
  have hlt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨Real.sqrt_pos.mpr hpos, by rwa [jungRadius, ← heq],
    (by rwa [jungRadius, ← heq] : jungRadius d < 1 / Real.sqrt 2).trans hlt1⟩

private lemma closedBall_subset_of_suppFun {d : ℕ} {K : Set (Space d)}
    (hK : IsConstantWidthOne d K) (c : Space d) (r : ℝ)
    (hr : ∀ u : Space d, ‖u‖ = 1 → r ≤ sFun K u - inner ℝ c u) :
    Metric.closedBall c r ⊆ K := by
  intro y hy
  by_contra hynot
  obtain ⟨v, hvn, hvsep⟩ := strict_sep_point_compact_convex hK.1 hK.2.1 hK.2.2.1 hynot
  let u : Space d := (-‖v‖⁻¹) • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hvn)]
  obtain ⟨x, hxK, hxeq⟩ := exists_mem_suppFun hK.1 hK.2.1 u
  have hlt : inner ℝ x u < inner ℝ y u := by
    have hpos : 0 < inner ℝ (x - y) v := hvsep x hxK
    have hinv : 0 < ‖v‖⁻¹ := inv_pos.mpr hvn
    have : inner ℝ (x - y) u = -(‖v‖⁻¹ * inner ℝ (x - y) v) := by
      simp [u, inner_smul_right]
    rw [inner_sub_left] at this; nlinarith
  have hyc : inner ℝ (y - c) u ≤ r := by
    calc inner ℝ (y - c) u ≤ ‖y - c‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist y c := by rw [hu, mul_one, dist_eq_norm]
      _ ≤ r := Metric.mem_closedBall.mp hy
  have hge : r ≤ inner ℝ x u - inner ℝ c u := by rw [hxeq]; exact hr u hu
  rw [inner_sub_left] at hyc; linarith

private lemma exists_max_inball_contacts {d : ℕ} (hd : 1 ≤ d) {K : Set (Space d)}
    (hK : IsConstantWidthOne d K) :
    ∃ (c : Space d) (r : ℝ) (t : Finset (Space d)) (w : Space d → ℝ),
      c ∈ K ∧ Metric.closedBall c r ⊆ K ∧
      1 - jungRadius d ≤ r ∧ r ≤ 1 / 2 ∧
      (∀ c' r', Metric.closedBall c' r' ⊆ K → r' ≤ r) ∧
      t.Nonempty ∧ t.card ≤ d + 1 ∧
      (∀ u ∈ t, ‖u‖ = 1 ∧ sFun K u - inner ℝ c u = r ∧ c - (1 - r) • u ∈ K) ∧
      (∀ u ∈ t, 0 < w u) ∧ (∑ u ∈ t, w u = 1) ∧ (∑ u ∈ t, w u • u = 0) := by
  let S1 : Set (Space d) := Metric.sphere 0 1
  obtain ⟨u₀, hu₀⟩ := unit_vec_exists hd
  have hS1ne : S1.Nonempty := ⟨u₀, by simp [S1, hu₀]⟩
  have hS1cp : IsCompact S1 := isCompact_sphere 0 1
  have hsupp_cont : Continuous (sFun K) := by
    obtain ⟨x₀, hx₀⟩ := hK.1
    let M : ℝ := ‖x₀‖ + 1
    have hbd : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx => by
      have hd1 : ‖x - x₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact cw_dist_le_one hK hx hx₀
      have := norm_sub_norm_le x x₀; dsimp [M]; linarith
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, by dsimp [M]; positivity⟩)
      fun u₁ u₂ => ?_).continuous
    have hle : ∀ a b : Space d, sFun K a ≤ sFun K b + M * dist a b := fun a b => by
      obtain ⟨x, hx, hxeq⟩ := exists_mem_suppFun hK.1 hK.2.1 a
      rw [← hxeq]
      have hxb : inner ℝ x b ≤ sFun K b := inner_le_suppFun hK.2.1 hx b
      have hdiff : inner ℝ x a - inner ℝ x b ≤ M * dist a b := by
        rw [← inner_sub_right]
        calc inner ℝ x (a - b) ≤ ‖x‖ * ‖a - b‖ := real_inner_le_norm _ _
          _ ≤ M * dist a b := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg _)
      linarith
    have h12 : sFun K u₁ ≤ sFun K u₂ + M * dist u₁ u₂ := hle u₁ u₂
    have h21 : sFun K u₂ ≤ sFun K u₁ + M * dist u₁ u₂ := by
      simpa only [dist_comm u₂ u₁] using hle u₂ u₁
    change |sFun K u₁ - sFun K u₂| ≤ M * dist u₁ u₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let inrad : Space d → ℝ := fun x => sInf ((fun u : Space d => sFun K u - inner ℝ x u) '' S1)
  have hinrad_le : ∀ x : Space d, ∀ u ∈ S1, inrad x ≤ sFun K u - inner ℝ x u := fun x u hu =>
    csInf_le
      (hS1cp.image (hsupp_cont.sub (continuous_const.inner continuous_id))).isBounded.bddBelow
      ⟨u, hu, rfl⟩
  have hinrad_mem : ∀ x : Space d, ∃ u ∈ S1, sFun K u - inner ℝ x u = inrad x := fun x =>
    (hS1cp.image (hsupp_cont.sub (continuous_const.inner continuous_id))).sInf_mem
      (hS1ne.image _)
  have hinrad_cont : Continuous inrad := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ => ?_).continuous
    have hle : ∀ a b : Space d, inrad b ≤ inrad a + dist a b := fun a b => by
      obtain ⟨u, hu, hueq⟩ := hinrad_mem a
      have hu1 : ‖u‖ = 1 := by simpa [S1] using hu
      have hb := hinrad_le b u hu
      have hdiff : inner ℝ a u - inner ℝ b u ≤ dist a b := by
        rw [← inner_sub_left]
        calc inner ℝ (a - b) u ≤ ‖a - b‖ * ‖u‖ := real_inner_le_norm _ _
          _ = dist a b := by rw [hu1, mul_one, dist_eq_norm]
      linarith
    have h12 := hle x₁ x₂
    have h21 := hle x₂ x₁
    rw [dist_comm x₂ x₁] at h21
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨c, hcK, hcmax⟩ := hK.2.1.exists_isMaxOn hK.1 hinrad_cont.continuousOn
  let r : ℝ := inrad c
  have hsub : Metric.closedBall c r ⊆ K :=
    closedBall_subset_of_suppFun hK c r (fun u hu => hinrad_le c u (by simp [S1, hu]))
  have hr0 : 0 ≤ r := by
    obtain ⟨u, hu, hueq⟩ := hinrad_mem c
    have := inner_le_suppFun hK.2.1 hcK u; linarith
  have hr_half : r ≤ 1 / 2 := by
    have h1 : r ≤ sFun K u₀ - inner ℝ c u₀ := hinrad_le c u₀ (by simp [S1, hu₀])
    have h2 : r ≤ sFun K (-u₀) - inner ℝ c (-u₀) := hinrad_le c (-u₀) (by simp [S1, hu₀])
    have h3 := suppFun_add_neg hK hu₀
    rw [inner_neg_right] at h2; linarith
  have hr_opt : ∀ c' r', Metric.closedBall c' r' ⊆ K → r' ≤ r := by
    intro c' r' hsub'
    by_cases hr' : 0 ≤ r'
    · have hc'K : c' ∈ K := hsub' (Metric.mem_closedBall_self hr')
      have hle : r' ≤ inrad c' := by
        obtain ⟨u, hu, hueq⟩ := hinrad_mem c'
        have hu1 : ‖u‖ = 1 := by simpa [S1] using hu
        have hmem : c' + r' • u ∈ K := hsub' (by
          simp [Metric.mem_closedBall, norm_smul, hu1, Real.norm_of_nonneg hr'])
        have hsup := inner_le_suppFun hK.2.1 hmem u
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu1] at hsup
        simp at hsup; linarith
      exact hle.trans (hcmax hc'K)
    · linarith
  let U : Set (Space d) := {u ∈ S1 | sFun K u - inner ℝ c u = r}
  have hUne : U.Nonempty := hinrad_mem c
  have hUcp : IsCompact U :=
    hS1cp.of_isClosed_subset
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const |>.inter
        (isClosed_eq (hsupp_cont.sub (continuous_const.inner continuous_id)) continuous_const))
      Set.inter_subset_left
  have h0_conv : (0 : Space d) ∈ convexHull ℝ U := by
    by_contra h0not
    obtain ⟨v, hvn, hvsep⟩ := strict_sep_point_compact_convex (hUne.mono (subset_convexHull ℝ U))
      (isCompact_convexHull_space hUcp) (convex_convexHull ℝ U) h0not
    have hfuv : Continuous (fun u : Space d => inner ℝ u v) :=
      continuous_id.inner continuous_const
    obtain ⟨u₁, hu₁U, hu₁min⟩ := hUcp.exists_isMinOn hUne hfuv.continuousOn
    let m : ℝ := inner ℝ u₁ v
    have hm : 0 < m := by simpa using hvsep u₁ (subset_convexHull ℝ U hu₁U)
    let V : Set (Space d) := {u : Space d | m / 2 < inner ℝ u v}
    have hVopen : IsOpen V := isOpen_lt continuous_const hfuv
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S1 \ V, r + δ ≤ sFun K u - inner ℝ c u := by
      by_cases hne' : (S1 \ V).Nonempty
      · obtain ⟨z, hz, hzmin⟩ := (hS1cp.diff hVopen).exists_isMinOn hne'
          (hsupp_cont.sub (continuous_const.inner continuous_id)).continuousOn
        have hzgt : r < sFun K z - inner ℝ c z := lt_of_le_of_ne (hinrad_le c z hz.1)
          (fun heq => by
            have hzU : z ∈ U := ⟨hz.1, heq.symm⟩
            have hge : m ≤ inner ℝ z v := isMinOn_iff.mp hu₁min z hzU
            have hnV : ¬ m / 2 < inner ℝ z v := hz.2
            linarith)
        exact ⟨sFun K z - inner ℝ c z - r, by linarith, fun u hu => by
          have hle : sFun K z - inner ℝ c z ≤ sFun K u - inner ℝ c u :=
            isMinOn_iff.mp hzmin u hu
          linarith⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne'
        exact ⟨1, zero_lt_one, fun u hu => by rw [hne'] at hu; exact hu.elim⟩
    obtain ⟨δ, hδ, hδbd⟩ := hδ_ex
    let ε : ℝ := δ / (2 * ‖v‖)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hgt_all : ∀ u ∈ S1, r < sFun K u - inner ℝ (c - ε • v) u := by
      intro u hu
      have hexp : inner ℝ (c - ε • v) u = inner ℝ c u - ε * inner ℝ u v := by
        rw [inner_sub_left, inner_smul_left, real_inner_comm v u]; simp
      rw [hexp]
      by_cases huV : u ∈ V
      · have h1 : r ≤ sFun K u - inner ℝ c u := hinrad_le c u hu
        have h2 : m / 2 < inner ℝ u v := huV
        have hpos_prod : 0 < ε * inner ℝ u v := mul_pos hε (by linarith)
        linarith
      · have h1 : r + δ ≤ sFun K u - inner ℝ c u := hδbd u ⟨hu, huV⟩
        have hu1 : ‖u‖ = 1 := by simpa [S1] using hu
        have h2 : |inner ℝ u v| ≤ ‖v‖ := by
          calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
            _ = ‖v‖ := by rw [hu1, one_mul]
        have h3 : -(δ / 2) ≤ ε * inner ℝ u v := by
          have hne1 : ‖v‖ ≠ 0 := ne_of_gt hvn
          have hεv : ε * ‖v‖ = δ / 2 := by dsimp [ε]; field_simp
          have := (abs_le.mp h2).1
          nlinarith
        linarith
    obtain ⟨z, hz, hzeq⟩ := hinrad_mem (c - ε • v)
    have hr' : r < inrad (c - ε • v) := by rw [← hzeq]; exact hgt_all z hz
    have hsub' : Metric.closedBall (c - ε • v) (inrad (c - ε • v)) ⊆ K :=
      closedBall_subset_of_suppFun hK _ _ (fun u hu => hinrad_le _ u (by simp [S1, hu]))
    linarith [hr_opt (c - ε • v) (inrad (c - ε • v)) hsub', hr0]
  obtain ⟨t, w, htU, htne, hcard, hwpos, hwsum, hwzero⟩ := mem_convexHull_caratheodory h0_conv
  have hanti : ∀ u ∈ t, c - (1 - r) • u ∈ K := by
    intro u hu
    have hu1 : ‖u‖ = 1 := by simpa [S1] using (htU hu).1
    have hsu : sFun K u - inner ℝ c u = r := (htU hu).2
    obtain ⟨q, hqK, hqeq⟩ := exists_mem_infFun hK.1 hK.2.1 u
    have hw1 := ((isConstantWidthOne_iff_support d K).mp hK).2.2.2 u hu1
    change sFun K u - infFun K u = 1 at hw1
    have hcq : inner ℝ (c - q) u = 1 - r := by rw [inner_sub_left, hqeq]; linarith
    have hpK : c + r • u ∈ K := hsub (by
      simp [Metric.mem_closedBall, norm_smul, hu1, Real.norm_of_nonneg hr0])
    have hdist : ‖(c + r • u) - q‖ ^ 2 ≤ 1 := by
      have hd1 : dist (c + r • u) q ≤ 1 := cw_dist_le_one hK hpK hqK
      rw [dist_eq_norm] at hd1; nlinarith [norm_nonneg ((c + r • u) - q)]
    let z : Space d := (c - q) - (1 - r) • u
    have hsplit : (c + r • u) - q = z + u := by
      dsimp [z]; rw [sub_smul, one_smul]; abel
    have horth : inner ℝ z u = 0 := by
      rw [inner_sub_left, inner_smul_left, hcq, real_inner_self_eq_norm_sq, hu1]; simp
    rw [hsplit, norm_add_sq_real, horth, hu1] at hdist
    have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg z]) (norm_nonneg z))
    have hq_eq : q = c - (1 - r) • u := by
      have : c - q = (1 - r) • u := sub_eq_zero.mp hz0
      calc q = c - (c - q) := by abel
        _ = c - (1 - r) • u := by rw [this]
    rwa [← hq_eq]
  have hdiamK : Metric.diam K ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one (fun x hx y hy => cw_dist_le_one hK hx hy)
  obtain ⟨O, hOK⟩ := jung_enclosing_ball K hK.1 hK.2.1.isBounded hdiamK
  have h1mr : 1 - r ≤ jungRadius d := by
    let q : Space d → Space d := fun u => c - (1 - r) • u
    have h1 : 1 - r = ∑ u ∈ t, w u * inner ℝ (c - q u) u := by
      have hterm : ∀ u ∈ t, w u * inner ℝ (c - q u) u = w u * (1 - r) := fun u hu => by
        have hu1 : ‖u‖ = 1 := by simpa [S1] using (htU hu).1
        have : c - q u = (1 - r) • u := by simp [q]
        rw [this, inner_smul_left, real_inner_self_eq_norm_sq, hu1]; simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hwsum, one_mul]
    have h2 : ∑ u ∈ t, w u * inner ℝ (c - O) u = 0 := by
      have : ∑ u ∈ t, w u * inner ℝ (c - O) u = inner ℝ (c - O) (∑ u ∈ t, w u • u) := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun u _ => (inner_smul_right _ _ _).symm
      rw [this, hwzero, inner_zero_right]
    have h3 : ∑ u ∈ t, w u * inner ℝ (c - q u) u = ∑ u ∈ t, w u * inner ℝ (O - q u) u := by
      have hterm : ∀ u ∈ t, w u * inner ℝ (c - q u) u =
          w u * inner ℝ (c - O) u + w u * inner ℝ (O - q u) u := fun u _ => by
        have : c - q u = (c - O) + (O - q u) := by abel
        rw [this, inner_add_left, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, h2, zero_add]
    have h4 : ∑ u ∈ t, w u * inner ℝ (O - q u) u ≤ jungRadius d := by
      calc ∑ u ∈ t, w u * inner ℝ (O - q u) u
          ≤ ∑ u ∈ t, w u * jungRadius d := Finset.sum_le_sum fun u hu => by
            refine mul_le_mul_of_nonneg_left ?_ (hwpos u hu).le
            have hu1 : ‖u‖ = 1 := by simpa [S1] using (htU hu).1
            have hOq : dist (q u) O ≤ jungRadius d := Metric.mem_closedBall.mp (hOK (hanti u hu))
            calc inner ℝ (O - q u) u ≤ ‖O - q u‖ * ‖u‖ := real_inner_le_norm _ _
              _ = dist (q u) O := by rw [hu1, mul_one, dist_comm, dist_eq_norm]
              _ ≤ jungRadius d := hOq
        _ = jungRadius d := by rw [← Finset.sum_mul, hwsum, one_mul]
    linarith
  exact ⟨c, r, t, w, hcK, hsub, by linarith, hr_half, hr_opt, htne, hcard,
    fun u hu => ⟨by simpa [S1] using (htU hu).1, (htU hu).2, hanti u hu⟩,
    hwpos, hwsum, hwzero⟩

/-- Universal Jung--Blaschke inradius theorem: every constant-width-`1` body `K` in `R^d` (`d >= 1`)
contains a closed Euclidean ball of radius `1 - jungRadius d`, and the centered ball of radius
`1 - r` around any inscribed ball `closedBall c r` inside `K` encloses `K`. -/
theorem constantWidthOne_inradius_ge {d : ℕ} (hd : 1 ≤ d) (K : Set (Space d))
    (hK : IsConstantWidthOne d K) :
    ∃ (c : Space d) (r : ℝ),
      1 - jungRadius d ≤ r ∧ r ≤ 1 / 2 ∧
      Metric.closedBall c r ⊆ K ∧ K ⊆ Metric.closedBall c (1 - r) := by
  obtain ⟨c, r, _, _, _, hsub, hrlo, hrhi, _, _, _, _, _, _, _⟩ :=
    exists_max_inball_contacts hd hK
  refine ⟨c, r, hrlo, hrhi, hsub, fun x hx => Metric.mem_closedBall.mpr ?_⟩
  have hr0 : 0 ≤ r := by linarith [(jungRadius_bounds hd).2.2]
  by_cases hxc : x = c
  · simp [hxc]; linarith
  · have hn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    let u : Space d := ‖x - c‖⁻¹ • (x - c)
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hn)]
    have hy : c - r • u ∈ K := hsub (by
      simp [Metric.mem_closedBall, norm_smul, hu, Real.norm_of_nonneg hr0])
    have hd1 : dist x (c - r • u) ≤ 1 := cw_dist_le_one hK hx hy
    have heq : x - (c - r • u) = (‖x - c‖ + r) • u := by
      have hxc' : x - c = ‖x - c‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hn)]
      calc x - (c - r • u) = (x - c) + r • u := by abel
        _ = (‖x - c‖ + r) • u := by rw [add_smul, ← hxc']
    rw [dist_eq_norm, heq, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)] at hd1
    rw [dist_eq_norm]; linarith

/-- Every constant-width-`1` body in `R^d` (`d >= 1`) has diameter `1` and nonempty interior. -/
theorem isConstantWidthOne_diam_and_interior {d : ℕ} (hd : 1 ≤ d) (K : Set (Space d))
    (hK : IsConstantWidthOne d K) :
    Metric.diam K = 1 ∧ (interior K).Nonempty := by
  constructor
  · refine le_antisymm
      (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy => cw_dist_le_one hK hx hy) ?_
    obtain ⟨u, hu⟩ := unit_vec_exists hd
    obtain ⟨y, hy, hyeq⟩ := exists_mem_suppFun hK.1 hK.2.1 u
    obtain ⟨x, hx, hxeq⟩ := exists_mem_infFun hK.1 hK.2.1 u
    have hw := ((isConstantWidthOne_iff_support d K).mp hK).2.2.2 u hu
    change sFun K u - infFun K u = 1 at hw
    calc (1 : ℝ) = inner ℝ (y - x) u := by rw [inner_sub_left, hyeq, hxeq, hw]
      _ ≤ ‖y - x‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist y x := by rw [hu, mul_one, dist_eq_norm]
      _ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK.2.1.isBounded hy hx
  · obtain ⟨c, r, hrlo, _, hsub, _⟩ := constantWidthOne_inradius_ge hd K hK
    have hrpos : 0 < r := by linarith [(jungRadius_bounds hd).2.2]
    exact ⟨c, mem_interior.mpr ⟨Metric.ball c r,
      Metric.ball_subset_closedBall.trans hsub, Metric.isOpen_ball, Metric.mem_ball_self hrpos⟩⟩

/-! ### Section 3: Exact one-dimensional classification -/

/-- Exact characterization of constant-width-`1` bodies in `R^1`: closed intervals `[a, a + 1]`. -/
theorem isConstantWidthOne_one_iff (K : Set (Space 1)) :
    IsConstantWidthOne 1 K ↔
      ∃ a : ℝ, K = {x : Space 1 | a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1} := by
  let e₀ : Space 1 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hinner : ∀ x : Space 1, inner ℝ x e₀ = x.ofLp 0 := fun x => by
    simp [e₀, EuclideanSpace.inner_single_right]
  constructor
  · intro hK
    have hw := ((isConstantWidthOne_iff_support 1 K).mp hK).2.2.2 e₀ he₀
    let a : ℝ := infFun K e₀
    have hsup : sFun K e₀ = a + 1 := by change sFun K e₀ - a = 1 at hw; linarith
    obtain ⟨x₁, hx₁, hx₁eq⟩ := exists_mem_infFun hK.1 hK.2.1 e₀
    obtain ⟨x₂, hx₂, hx₂eq⟩ := exists_mem_suppFun hK.1 hK.2.1 e₀
    refine ⟨a, Set.Subset.antisymm (fun x hx => ?_) (fun x ⟨hxa, hxb⟩ => ?_)⟩
    · have h1 := infFun_le_inner hK.2.1 hx e₀
      have h2 := inner_le_suppFun hK.2.1 hx e₀
      rw [hinner] at h1 h2; exact ⟨h1, hsup ▸ h2⟩
    · let t : ℝ := x.ofLp 0 - a
      have heq : (1 - t) • x₁ + t • x₂ = x := by
        ext i; fin_cases i
        have h1 : x₁.ofLp 0 = a := by rw [← hinner x₁, hx₁eq]
        have h2 : x₂.ofLp 0 = a + 1 := by rw [← hinner x₂, hx₂eq, hsup]
        simp [h1, h2, t]; ring
      rw [← heq]
      exact hK.2.2.1 hx₁ hx₂ (by dsimp [t]; linarith) (by dsimp [t]; linarith) (by ring)
  · rintro ⟨a, rfl⟩
    let mk1 : ℝ → Space 1 := fun t => WithLp.toLp 2 (fun _ : Fin 1 => t)
    have hsub : {x : Space 1 | a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1} =
        Metric.closedBall (mk1 (a + 1 / 2)) (1 / 2) := by
      ext x; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
        EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have : ‖(x - mk1 (a + 1 / 2)).ofLp 0‖ = |x.ofLp 0 - (a + 1 / 2)| := by
        simp [mk1, Real.norm_eq_abs]
      rw [this, Real.sqrt_sq_eq_abs, abs_abs, abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hsub]; exact isConstantWidthOne_closedBall _

private lemma mk1_cw (a : ℝ) :
    IsConstantWidthOne 1 {x : Space 1 | a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1} :=
  (isConstantWidthOne_one_iff _).mpr ⟨a, rfl⟩

private lemma one_dim_strict_le_two {n : ℕ} {F : Set (Space 1)} (hF : IsConstantWidthOne 1 F)
    {Fs : Fin n → Set (Space 1)} (hFs : IsDisjointTouching 1 n F Fs) : n ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, rfl⟩ := (isConstantWidthOne_one_iff F).mp hF
  choose b hb using fun i : Fin n => (isConstantWidthOne_one_iff (Fs i)).mp (hFs.1 i)
  have hsep : ∀ i j : Fin n, i ≠ j → b i + 1 < b j ∨ b j + 1 < b i := by
    intro i j hij
    by_contra hno; push Not at hno
    let m : ℝ := max (b i) (b j)
    let x : Space 1 := WithLp.toLp 2 (fun _ : Fin 1 => m)
    have hxi : x ∈ Fs i := by
      rw [hb i]; exact ⟨le_max_left _ _, max_le (by linarith) hno.1⟩
    have hxj : x ∈ Fs j := by
      rw [hb j]; exact ⟨le_max_right _ _, max_le hno.2 (by linarith)⟩
    exact Set.disjoint_left.mp (hFs.2.1 hij) hxi hxj
  have hmeet : ∀ i : Fin n, a ≤ b i + 1 ∧ b i ≤ a + 1 := by
    intro i
    obtain ⟨x, hxi, hxF⟩ := hFs.2.2 i
    rw [hb i] at hxi
    exact ⟨by linarith [hxi.2, hxF.1], by linarith [hxi.1, hxF.2]⟩
  let f : Fin 3 → Fin n := fun k => ⟨k.1, lt_of_lt_of_le k.2 hgt⟩
  have h3 : ∀ p q : Fin 3, p ≠ q → b (f p) + 1 < b (f q) ∨ b (f q) + 1 < b (f p) :=
    fun p q hpq => hsep (f p) (f q) (fun h => hpq (Fin.ext (by simpa [f] using congrArg Fin.val h)))
  have htri : ∀ p q r : Fin 3, b (f p) + 1 < b (f q) → b (f q) + 1 < b (f r) → False := by
    intro p q r hpq hqr
    linarith [(hmeet (f p)).1, (hmeet (f r)).2]
  rcases h3 0 1 (by intro h; cases h) with h01 | h10 <;>
    rcases h3 1 2 (by intro h; cases h) with h12 | h21 <;>
    rcases h3 0 2 (by intro h; cases h) with h02 | h20
  · exact htri 0 1 2 h01 h12
  · linarith
  · exact htri 0 2 1 h02 h21
  · exact htri 2 0 1 h20 h01
  · exact htri 1 0 2 h10 h02
  · exact htri 1 2 0 h12 h20
  · linarith
  · exact htri 2 1 0 h21 h10

private lemma one_dim_two_mem_of {F : Set (Space 1)} (hF : IsConstantWidthOne 1 F) :
    2 ∈ admissibleCountsOf 1 F := by
  obtain ⟨a, rfl⟩ := (isConstantWidthOne_one_iff F).mp hF
  let Fs : Fin 2 → Set (Space 1) := fun i =>
    if i.1 = 0 then {x | a - 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a - 1 + 1}
    else {x | a + 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1 + 1}
  refine ⟨Fs, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i
    · exact mk1_cw (a - 1)
    · exact mk1_cw (a + 1)
  · refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · change a - 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a - 1 + 1 at hxi
      change a + 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1 + 1 at hxj
      linarith
    · change a + 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1 + 1 at hxi
      change a - 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a - 1 + 1 at hxj
      linarith
    · exact hij rfl
  · fin_cases i
    · refine ⟨WithLp.toLp 2 (fun _ => a), ?_, ?_⟩ <;> simp [Fs]
    · refine ⟨WithLp.toLp 2 (fun _ => a + 1), ?_, ?_⟩ <;> simp [Fs]

/-- For every constant-width-`1` body `F` in `R^1`, `maxDisjointTouchingOf 1 F = 2`. -/
theorem maxDisjointTouchingOf_one (F : Set (Space 1)) (hF : IsConstantWidthOne 1 F) :
    maxDisjointTouchingOf 1 F = 2 := by
  have hbdd : BddAbove (admissibleCountsOf 1 F) :=
    ⟨2, fun n ⟨Fs, hFs⟩ => one_dim_strict_le_two hF hFs⟩
  exact le_antisymm (csSup_le ⟨2, one_dim_two_mem_of hF⟩ fun n ⟨Fs, hFs⟩ =>
    one_dim_strict_le_two hF hFs) (le_csSup hbdd (one_dim_two_mem_of hF))

/-- Exact one-dimensional maximum: `maxDisjointTouching 1 = 2`. -/
theorem maxDisjointTouching_one : maxDisjointTouching 1 = 2 := by
  have hF : IsConstantWidthOne 1 (Metric.closedBall 0 (1 / 2)) := isConstantWidthOne_closedBall 0
  obtain ⟨Fs, hFs⟩ := one_dim_two_mem_of hF
  have hmem : 2 ∈ admissibleCounts 1 := ⟨_, Fs, hF, hFs⟩
  have hle : ∀ n ∈ admissibleCounts 1, n ≤ 2 := fun n ⟨_, _, hF', hFs'⟩ =>
    one_dim_strict_le_two hF' hFs'
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hle) (le_csSup ⟨2, hle⟩ hmem)

/-- Exact one-dimensional interior-disjoint maximum: `maxInteriorDisjointTouching 1 = 3`
(exhibiting the boundary-contact jump from `2` to `3` in dimension `1`). -/
theorem maxInteriorDisjointTouching_one : maxInteriorDisjointTouching 1 = 3 := by
  have hmem : 3 ∈ interiorAdmissibleCounts 1 := by
    let I : ℝ → Set (Space 1) := fun a => {x | a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a + 1}
    have hint : ∀ a x, x ∈ interior (I a) → a < x.ofLp 0 ∧ x.ofLp 0 < a + 1 := by
      intro a x hx
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      let δ : Space 1 := WithLp.toLp 2 (fun _ => ε / 2)
      have hδn : ‖δ‖ = ε / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
      have hl : a ≤ (x - δ).ofLp 0 := (hsub (by
        rw [Metric.mem_ball, dist_eq_norm, show x - δ - x = -δ by abel, norm_neg, hδn]
        linarith)).1
      have hr : (x + δ).ofLp 0 ≤ a + 1 := (hsub (by
        rw [Metric.mem_ball, dist_eq_norm, show x + δ - x = δ by abel, hδn]
        linarith)).2
      simp [δ] at hl hr; exact ⟨by linarith, by linarith⟩
    let Fs : Fin 3 → Set (Space 1) := ![I (-1), I 0, I 1]
    refine ⟨I 0, Fs, mk1_cw 0, fun i => by fin_cases i <;> simpa [Fs] using mk1_cw _,
      fun i j hij => Set.disjoint_left.mpr fun x hxi hxj => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j
      all_goals first | exact hij rfl |
        (have h1 := hint _ x hxi; have h2 := hint _ x hxj; linarith)
    · fin_cases i
      · exact ⟨WithLp.toLp 2 (fun _ => 0), by simp [Fs, I], by simp [I]⟩
      · exact ⟨WithLp.toLp 2 (fun _ => 0), by simp [Fs, I], by simp [I]⟩
      · exact ⟨WithLp.toLp 2 (fun _ => 1), by simp [Fs, I], by simp [I]⟩
  have hle : ∀ n ∈ interiorAdmissibleCounts 1, n ≤ 3 := by
    rintro n ⟨F, Fs, hF, hcw, hdisj, hmeet⟩
    by_contra hgt; push Not at hgt
    obtain ⟨a, rfl⟩ := (isConstantWidthOne_one_iff F).mp hF
    choose b hb using fun i : Fin n => (isConstantWidthOne_one_iff (Fs i)).mp (hcw i)
    have hopen : ∀ c : ℝ, {x : Space 1 | c < x.ofLp 0 ∧ x.ofLp 0 < c + 1} ⊆
        interior {x : Space 1 | c ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ c + 1} := fun c =>
      interior_maximal (fun _ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩)
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const))
    have hsep : ∀ i j : Fin n, i ≠ j → b i + 1 ≤ b j ∨ b j + 1 ≤ b i := by
      intro i j hij
      by_contra hno; push Not at hno
      let m : ℝ := (max (b i) (b j) + min (b i + 1) (b j + 1)) / 2
      have hlt : max (b i) (b j) < min (b i + 1) (b j + 1) :=
        lt_min (max_lt (by linarith) hno.1) (max_lt hno.2 (by linarith))
      let x : Space 1 := WithLp.toLp 2 (fun _ => m)
      have hxi : x ∈ interior (Fs i) := by
        rw [hb i]; refine hopen (b i) ⟨?_, ?_⟩ <;> simp [x, m] <;>
          linarith [le_max_left (b i) (b j), min_le_left (b i + 1) (b j + 1)]
      have hxj : x ∈ interior (Fs j) := by
        rw [hb j]; refine hopen (b j) ⟨?_, ?_⟩ <;> simp [x, m] <;>
          linarith [le_max_right (b i) (b j), min_le_right (b i + 1) (b j + 1)]
      exact Set.disjoint_left.mp (hdisj hij) hxi hxj
    have hbd : ∀ i : Fin n, a - 1 ≤ b i ∧ b i ≤ a + 1 := fun i => by
      obtain ⟨x, hxi, hxF⟩ := hmeet i; rw [hb i] at hxi
      exact ⟨by linarith [hxi.2, hxF.1], by linarith [hxi.1, hxF.2]⟩
    let f : Fin 4 → Fin n := fun k => ⟨k.1, lt_of_lt_of_le k.2 hgt⟩
    have hfsep : ∀ p q : Fin 4, p ≠ q → b (f p) ≤ b (f q) → b (f p) + 1 ≤ b (f q) := by
      intro p q hpq hle'
      have hne : f p ≠ f q := fun h => hpq (Fin.ext (by simpa [f] using congrArg Fin.val h))
      rcases hsep _ _ hne with h | h
      · exact h
      · linarith
    let s₀ : Finset (Fin 4) := Finset.univ
    obtain ⟨k₀, hk₀, hmin₀⟩ := s₀.exists_min_image (fun k => b (f k)) Finset.univ_nonempty
    let s₁ : Finset (Fin 4) := s₀.erase k₀
    have hs₁c : s₁.card = 3 := by simp [s₁, s₀, hk₀]
    obtain ⟨k₁, hk₁, hmin₁⟩ := s₁.exists_min_image (fun k => b (f k))
      (Finset.card_pos.mp (by omega))
    let s₂ : Finset (Fin 4) := s₁.erase k₁
    have hs₂c : s₂.card = 2 := by rw [Finset.card_erase_of_mem hk₁, hs₁c]
    obtain ⟨k₂, hk₂, hmin₂⟩ := s₂.exists_min_image (fun k => b (f k))
      (Finset.card_pos.mp (by omega))
    let s₃ : Finset (Fin 4) := s₂.erase k₂
    have hs₃c : s₃.card = 1 := by rw [Finset.card_erase_of_mem hk₂, hs₂c]
    obtain ⟨k₃, hk₃⟩ := Finset.card_pos.mp (show 0 < s₃.card by omega)
    have hk₃s₂ : k₃ ∈ s₂ := Finset.mem_of_mem_erase hk₃
    have hk₂s₁ : k₂ ∈ s₁ := Finset.mem_of_mem_erase hk₂
    have h01 := hfsep k₀ k₁ (Finset.ne_of_mem_erase hk₁).symm (hmin₀ k₁ (Finset.mem_univ _))
    have h12 := hfsep k₁ k₂ (Finset.ne_of_mem_erase hk₂).symm (hmin₁ k₂ hk₂s₁)
    have h23 := hfsep k₂ k₃ (Finset.ne_of_mem_erase hk₃).symm (hmin₂ k₃ hk₃s₂)
    linarith [(hbd (f k₀)).1, (hbd (f k₃)).2]
  exact le_antisymm (csSup_le ⟨3, hmem⟩ hle) (le_csSup ⟨3, hle⟩ hmem)

/-! ### Section 4: High-dimensional volume upper bound, revolved Reuleaux bodies, and `d = 3` -/

private lemma disjoint_balls_card_le {d n : ℕ} (hd : 1 ≤ d) {c : Fin n → Space d}
    {O : Space d} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) r) (Metric.ball (c j) r)))
    (hsub : ∀ i, Metric.ball (c i) r ⊆ Metric.ball O R) :
    (n : ℝ) ≤ (R / r) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  let μ : MeasureTheory.Measure (Space d) := MeasureTheory.volume
  have hsum : (∑ i : Fin n, μ (Metric.ball (c i) r)) ≤ μ (Metric.ball O R) := by
    rw [← MeasureTheory.measure_biUnion_finset
      (fun i _ j _ hij => hdisj hij) (fun _ _ => measurableSet_ball)]
    exact MeasureTheory.measure_mono (Set.iUnion₂_subset fun i _ => hsub i)
  have hvol : ∀ (x : Space d) {s : ℝ}, 0 < s →
      μ (Metric.ball x s) = ENNReal.ofReal s ^ d * μ (Metric.ball (0 : Space d) 1) := by
    intro x s hs
    have h1 := μ.addHaar_ball x hs.le
    rw [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_pow hs.le] at h1
    exact h1
  have hpos1 : μ (Metric.ball (0 : Space d) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hlt1 : μ (Metric.ball (0 : Space d) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  simp only [hvol _ hr, hvol _ hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at hsum
  have hle' : (n : ENNReal) * ENNReal.ofReal r ^ d ≤ ENNReal.ofReal R ^ d :=
    (ENNReal.mul_le_mul_iff_left hpos1 hlt1).mp hsum
  have hreal : (n : ℝ) * r ^ d ≤ R ^ d := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hle'
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hR.le d)).mp hle'
  rw [div_pow, le_div_iff₀ (pow_pos hr d)]
  exact hreal

private lemma interior_disjoint_card_le_exp {d n : ℕ} (hd : 1 ≤ d) {F : Set (Space d)}
    (hbdd : Bornology.IsBounded F) (hdiam : Metric.diam F ≤ 1)
    {Fs : Fin n → Set (Space d)} (hFs : IsInteriorDisjointTouching d n F Fs) :
    (n : ℝ) ≤ ((1 + jungRadius d) / (1 - jungRadius d)) ^ d := by
  by_cases hn : n = 0
  · subst hn
    have hR := jungRadius_bounds hd
    have hpos : 0 ≤ (1 + jungRadius d) / (1 - jungRadius d) :=
      div_nonneg (by linarith [hR.1]) (by linarith [hR.2.2])
    simpa using pow_nonneg hpos d
  · have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hR := jungRadius_bounds hd
    have hr : 0 < 1 - jungRadius d := by linarith [hR.2.2]
    choose p hpFs hpF using hFs.2.2
    obtain ⟨O, hOF⟩ := jung_enclosing_ball (Set.range p) ⟨p i₀, i₀, rfl⟩
      (hbdd.subset (Set.range_subset_iff.mpr hpF))
      ((Metric.diam_mono (Set.range_subset_iff.mpr hpF) hbdd).trans hdiam)
    choose c r' hr'lo _ hsub hsup using fun i => constantWidthOne_inradius_ge hd (Fs i) (hFs.1 i)
    have hball_int : ∀ i, Metric.ball (c i) (1 - jungRadius d) ⊆ interior (Fs i) := fun i =>
      interior_maximal ((Metric.ball_subset_ball (hr'lo i)).trans
        (Metric.ball_subset_closedBall.trans (hsub i))) Metric.isOpen_ball
    have hdisj : Pairwise (fun i j =>
        Disjoint (Metric.ball (c i) (1 - jungRadius d))
          (Metric.ball (c j) (1 - jungRadius d))) :=
      fun i j hij => (hFs.2.1 hij).mono (hball_int i) (hball_int j)
    have hencl : ∀ i, Metric.ball (c i) (1 - jungRadius d) ⊆
        Metric.ball O (1 + jungRadius d) := by
      intro i x hx
      have hcp : dist (c i) (p i) ≤ jungRadius d := by
        have h1 : dist (p i) (c i) ≤ 1 - r' i := Metric.mem_closedBall.mp (hsup i (hpFs i))
        rw [dist_comm]; linarith [hr'lo i]
      have hpO : dist (p i) O ≤ jungRadius d := Metric.mem_closedBall.mp (hOF ⟨i, rfl⟩)
      have hxc : dist x (c i) < 1 - jungRadius d := Metric.mem_ball.mp hx
      exact Metric.mem_ball.mpr (calc
        dist x O ≤ dist x (c i) + dist (c i) (p i) + dist (p i) O := dist_triangle4 _ _ _ _
        _ < (1 - jungRadius d) + jungRadius d + jungRadius d := by linarith
        _ = 1 + jungRadius d := by ring)
    exact disjoint_balls_card_le hd hr (by linarith [hR.1]) hdisj hencl

/-- For every `d >= 1`, both `admissibleCounts d` and `interiorAdmissibleCounts d` are nonempty and
bounded above. -/
theorem admissibleCounts_bddAbove {d : ℕ} (hd : 1 ≤ d) :
    (admissibleCounts d).Nonempty ∧ BddAbove (admissibleCounts d) ∧
      (interiorAdmissibleCounts d).Nonempty ∧ BddAbove (interiorAdmissibleCounts d) := by
  have hF : IsConstantWidthOne d (Metric.closedBall 0 (1 / 2)) := isConstantWidthOne_closedBall 0
  have h1 : 1 ∈ admissibleCounts d :=
    ⟨_, fun _ => Metric.closedBall 0 (1 / 2), hF, fun _ => hF,
      fun i j hij => (hij (Subsingleton.elim i j)).elim,
      fun _ => ⟨0, Metric.mem_closedBall_self (by norm_num),
        Metric.mem_closedBall_self (by norm_num)⟩⟩
  have hsub : admissibleCounts d ⊆ interiorAdmissibleCounts d := by
    rintro n ⟨F, Fs, hF', hcw, hdisj, hmeet⟩
    exact ⟨F, Fs, hF', hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩
  let M : ℕ := Nat.floor (((1 + jungRadius d) / (1 - jungRadius d)) ^ d)
  have hbdd : BddAbove (interiorAdmissibleCounts d) := by
    refine ⟨M, ?_⟩
    rintro n ⟨F, Fs, hF', hFs⟩
    have hdF : Metric.diam F ≤ 1 := (isConstantWidthOne_diam_and_interior hd F hF').1.le
    exact Nat.le_floor (interior_disjoint_card_le_exp hd hF'.2.1.isBounded hdF hFs)
  exact ⟨⟨1, h1⟩, hbdd.mono hsub, ⟨1, hsub h1⟩, hbdd⟩

/-- Universal exponential upper bound for all `d >= 1`:
`N(d) <= N^{int}(d) <= ((1 + R_d) / (1 - R_d)) ^ d < (3 + 2 * sqrt 2) ^ d`. -/
theorem maxDisjointTouching_le_exp {d : ℕ} (hd : 1 ≤ d) :
    maxDisjointTouching d ≤ maxInteriorDisjointTouching d ∧
      (maxInteriorDisjointTouching d : ℝ) ≤
        ((1 + jungRadius d) / (1 - jungRadius d)) ^ d ∧
      ((1 + jungRadius d) / (1 - jungRadius d)) ^ d < (3 + 2 * Real.sqrt 2) ^ d := by
  rcases admissibleCounts_bddAbove hd with ⟨hane, _, hine, hibdd⟩
  have hsub : admissibleCounts d ⊆ interiorAdmissibleCounts d := by
    rintro n ⟨F, Fs, hF', hcw, hdisj, hmeet⟩
    exact ⟨F, Fs, hF', hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩
  have h1 : maxDisjointTouching d ≤ maxInteriorDisjointTouching d :=
    csSup_le_csSup hibdd hane hsub
  have h2 : (maxInteriorDisjointTouching d : ℝ) ≤
      ((1 + jungRadius d) / (1 - jungRadius d)) ^ d := by
    obtain ⟨F, Fs, hF', hFs⟩ := Nat.sSup_mem hine hibdd
    exact interior_disjoint_card_le_exp hd hF'.2.1.isBounded
      (isConstantWidthOne_diam_and_interior hd F hF').1.le hFs
  have hR := jungRadius_bounds hd
  have hbase : (1 + jungRadius d) / (1 - jungRadius d) < 3 + 2 * Real.sqrt 2 := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr : 0 < 1 - jungRadius d := by linarith [hR.2.2]
    have hlt' : jungRadius d * Real.sqrt 2 < 1 := (lt_div_iff₀ hs2).mp hR.2.1
    rw [div_lt_iff₀ hr]
    have hfac : (3 + 2 * Real.sqrt 2) * (1 - jungRadius d) - (1 + jungRadius d) =
        (2 + 2 * Real.sqrt 2) * (1 - jungRadius d * Real.sqrt 2) := by
      linear_combination 2 * jungRadius d * hsq2
    have hpos_fac : 0 < (2 + 2 * Real.sqrt 2) * (1 - jungRadius d * Real.sqrt 2) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have hd0 : d ≠ 0 := Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hdiv0 : 0 ≤ (1 + jungRadius d) / (1 - jungRadius d) :=
    div_nonneg (by linarith [hR.1]) (by linarith [hR.2.2])
  exact ⟨h1, h2, pow_lt_pow_left₀ hbase hdiv0 hd0⟩

private lemma exists_unit_orth {d : ℕ} (hd : 2 ≤ d) (u : Space d) :
    ∃ v : Space d, ‖v‖ = 1 ∧ inner ℝ v u = 0 := by
  let e₀ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Space d := EuclideanSpace.single ⟨1, by omega⟩ 1
  have hli : ¬ ∃ c : ℝ, e₁ = c • e₀ := by
    rintro ⟨c, hc⟩
    have := congrArg (fun x : Space d => x.ofLp ⟨1, by omega⟩) hc
    simp [e₀, e₁] at this
  let w : Space d := inner ℝ e₁ u • e₀ - inner ℝ e₀ u • e₁
  by_cases hw : w = 0
  · have h0 : inner ℝ e₀ u = 0 := by
      by_contra hne
      apply hli ⟨(inner ℝ e₀ u)⁻¹ * inner ℝ e₁ u, ?_⟩
      have : inner ℝ e₀ u • e₁ = inner ℝ e₁ u • e₀ := (sub_eq_zero.mp hw).symm
      calc e₁ = (inner ℝ e₀ u)⁻¹ • (inner ℝ e₀ u • e₁) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = ((inner ℝ e₀ u)⁻¹ * inner ℝ e₁ u) • e₀ := by rw [this, smul_smul]
    exact ⟨e₀, by simp [e₀], h0⟩
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hwn)], ?_⟩
    simp only [w, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    ring

private lemma mRR {d : ℕ} (hd : 2 ≤ d) {u : Space d} (hu : ‖u‖ = 1)
    (x : Space d) :
    x ∈ revolvedReuleaux d u ↔
      let s : ℝ := inner ℝ x u
      let ρ : ℝ := ‖x - s • u‖
      s ^ 2 + ρ ^ 2 ≤ 1 ∧ (s - Real.sqrt 3 / 2) ^ 2 + (ρ + 1 / 2) ^ 2 ≤ 1 := by
  set s : ℝ := inner ℝ x u
  set z : Space d := x - s • u
  set ρ : ℝ := ‖z‖
  have hzu : inner ℝ z u = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp [s]
  have huz : inner ℝ u z = 0 := by rw [real_inner_comm, hzu]
  have hxnorm : ‖x‖ ^ 2 = s ^ 2 + ρ ^ 2 := by
    have hxeq : x = s • u + z := by simp [z]
    rw [hxeq, norm_add_sq_real, inner_smul_left, huz, norm_smul, hu]
    simp [ρ]
  have hball : ∀ v : Space d, ‖v‖ = 1 → inner ℝ v u = 0 →
      ‖x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v)‖ ^ 2 =
        (s - Real.sqrt 3 / 2) ^ 2 + ρ ^ 2 + inner ℝ z v + 1 / 4 := by
    intro v hv hvu
    have huv : inner ℝ u v = 0 := by rw [real_inner_comm, hvu]
    have hsplit : x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v) =
        (s - Real.sqrt 3 / 2) • u + (z + (1 / 2 : ℝ) • v) := by
      simp only [z, sub_smul]; abel
    have horth : inner ℝ ((s - Real.sqrt 3 / 2) • u) (z + (1 / 2 : ℝ) • v) = 0 := by
      rw [inner_smul_left, inner_add_right, inner_smul_right, huz, huv]; simp
    rw [hsplit, norm_add_sq_real, horth, norm_smul, hu, norm_add_sq_real, inner_smul_right,
      norm_smul, hv]
    simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero, ρ]
    norm_num; ring
  constructor
  · rintro ⟨hx0, hxv⟩
    have h1 : s ^ 2 + ρ ^ 2 ≤ 1 := by
      have : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx0
      nlinarith [norm_nonneg x]
    have h2 : (s - Real.sqrt 3 / 2) ^ 2 + (ρ + 1 / 2) ^ 2 ≤ 1 := by
      by_cases hz : z = 0
      · obtain ⟨v, hv, hvu⟩ := exists_unit_orth hd u
        have hm := Set.mem_iInter.mp hxv ⟨v, hv, hvu⟩
        have hle : ‖x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v)‖ ^ 2 ≤ 1 := by
          have : ‖x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v)‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hm
          nlinarith [norm_nonneg (x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v))]
        rw [hball v hv hvu] at hle
        have hρ0 : ρ = 0 := by simp [ρ, hz]
        simp [hz, hρ0] at hle ⊢; linarith
      · have hρp : 0 < ρ := norm_pos_iff.mpr hz
        let v : Space d := ρ⁻¹ • z
        have hv : ‖v‖ = 1 := by simp [v, ρ, norm_smul, inv_mul_cancel₀ (ne_of_gt hρp)]
        have hvu : inner ℝ v u = 0 := by simp [v, inner_smul_left, hzu]
        have hm := Set.mem_iInter.mp hxv ⟨v, hv, hvu⟩
        have hle : ‖x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v)‖ ^ 2 ≤ 1 := by
          have : ‖x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v)‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hm
          nlinarith [norm_nonneg (x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v))]
        rw [hball v hv hvu] at hle
        have hzv : inner ℝ z v = ρ := by
          simp only [v, inner_smul_right, real_inner_self_eq_norm_sq, ρ]
          field_simp
        rw [hzv] at hle; nlinarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Set.mem_iInter.mpr fun ⟨v, hv, hvu⟩ => ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    · simp only [Metric.mem_closedBall, dist_eq_norm]
      have hzv : inner ℝ z v ≤ ρ := by
        calc inner ℝ z v ≤ ‖z‖ * ‖v‖ := real_inner_le_norm z v
          _ = ρ := by rw [hv, mul_one]
      have hsq := hball v hv hvu
      have hle : ‖x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v)‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith [norm_nonneg (x - ((Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v))]

private lemma reuleaux_slice_props :
    (∀ s₁ ρ₁ s₂ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ →
      s₁ ^ 2 + ρ₁ ^ 2 ≤ 1 → (s₁ - Real.sqrt 3 / 2) ^ 2 + (ρ₁ + 1 / 2) ^ 2 ≤ 1 →
      s₂ ^ 2 + ρ₂ ^ 2 ≤ 1 → (s₂ - Real.sqrt 3 / 2) ^ 2 + (ρ₂ + 1 / 2) ^ 2 ≤ 1 →
      (s₁ - s₂) ^ 2 + (ρ₁ + ρ₂) ^ 2 ≤ 1) ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → 0 ≤ b →
      ∃ s₁ ρ₁ s₂ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧
        s₁ ^ 2 + ρ₁ ^ 2 ≤ 1 ∧ (s₁ - Real.sqrt 3 / 2) ^ 2 + (ρ₁ + 1 / 2) ^ 2 ≤ 1 ∧
        s₂ ^ 2 + ρ₂ ^ 2 ≤ 1 ∧ (s₂ - Real.sqrt 3 / 2) ^ 2 + (ρ₂ + 1 / 2) ^ 2 ≤ 1 ∧
        1 ≤ a * (s₂ - s₁) + b * (ρ₂ + ρ₁)) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcase : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ 1 / 2 → 0 ≤ y₂ → y₂ ≤ 1 / 2 →
      0 ≤ x₁ → x₁ ≤ x₂ → x₂ ^ 2 + y₂ ^ 2 ≤ 1 →
      (x₁ - Real.sqrt 3 / 2) ^ 2 + (y₁ + 1 / 2) ^ 2 ≤ 1 →
      (x₂ - x₁) ^ 2 + (y₁ + y₂) ^ 2 ≤ 1 := by
    intro x₁ y₁ x₂ y₂ hy₁ _ hy₂ hy₂h hx₁ hle hx2a hx1b
    by_cases hx2s : x₂ ≤ Real.sqrt 3 / 2
    · have h1 : (x₂ - x₁) ^ 2 ≤ (x₁ - Real.sqrt 3 / 2) ^ 2 := by
        rw [show (x₁ - Real.sqrt 3 / 2) ^ 2 = (Real.sqrt 3 / 2 - x₁) ^ 2 by ring]
        exact sq_le_sq' (by linarith) (by linarith)
      have h2 : (y₁ + y₂) ^ 2 ≤ (y₁ + 1 / 2) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      linarith
    · push Not at hx2s
      have hsub : (x₂ - x₁) ^ 2 + (y₁ + y₂) ^ 2 =
          (x₂ ^ 2 + y₂ ^ 2) + ((x₁ - Real.sqrt 3 / 2) ^ 2 + (y₁ + 1 / 2) ^ 2 - 1) +
          ((Real.sqrt 3 - 2 * x₂) * x₁ + (2 * y₂ - 1) * y₁) := by
        have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hs3]; norm_num
        linear_combination -h34
      have hneg1 : (Real.sqrt 3 - 2 * x₂) * x₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hx₁
      have hneg2 : (2 * y₂ - 1) * y₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hy₁
      linarith
  constructor
  · intro s₁ ρ₁ s₂ ρ₂ hρ₁ hρ₂ h1a h1b h2a h2b
    have hs0 : ∀ s ρ : ℝ, 0 ≤ ρ → (s - Real.sqrt 3 / 2) ^ 2 + (ρ + 1 / 2) ^ 2 ≤ 1 → 0 ≤ s := by
      intro s ρ hρ hb
      by_contra hlt; push Not at hlt
      have h1 : 3 / 4 < (s - Real.sqrt 3 / 2) ^ 2 := by
        have hgt : Real.sqrt 3 / 2 < Real.sqrt 3 / 2 - s := by linarith
        have hsq := sq_lt_sq' (by linarith) hgt
        rw [div_pow, hs3, show (Real.sqrt 3 / 2 - s) ^ 2 = (s - Real.sqrt 3 / 2) ^ 2 by ring]
          at hsq
        norm_num at hsq ⊢; exact hsq
      have h2 : 1 / 4 ≤ (ρ + 1 / 2) ^ 2 := by
        have hsq := sq_le_sq' (by linarith) (show (1 / 2 : ℝ) ≤ ρ + 1 / 2 by linarith)
        linarith
      linarith
    have hs₁0 : 0 ≤ s₁ := hs0 s₁ ρ₁ hρ₁ h1b
    have hs₂0 : 0 ≤ s₂ := hs0 s₂ ρ₂ hρ₂ h2b
    have hρ₁_hi : ρ₁ ≤ 1 / 2 := by nlinarith [sq_nonneg (s₁ - Real.sqrt 3 / 2)]
    have hρ₂_hi : ρ₂ ≤ 1 / 2 := by nlinarith [sq_nonneg (s₂ - Real.sqrt 3 / 2)]
    rcases le_total s₁ s₂ with h | h
    · rw [show (s₁ - s₂) ^ 2 = (s₂ - s₁) ^ 2 by ring]
      exact hcase s₁ ρ₁ s₂ ρ₂ hρ₁ hρ₁_hi hρ₂ hρ₂_hi hs₁0 h h2a h1b
    · rw [add_comm ρ₁ ρ₂]
      exact hcase s₂ ρ₂ s₁ ρ₁ hρ₂ hρ₂_hi hρ₁ hρ₁_hi hs₂0 h h1a h2b
  · intro a b hab hb0
    have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hs3]; norm_num
    have h_arc : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ y → y ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ x →
        (x - Real.sqrt 3 / 2) ^ 2 + (y + 1 / 2) ^ 2 ≤ 1 := by
      intro x y hxy _ hy hx
      have hid : (x - Real.sqrt 3 / 2) ^ 2 + (y + 1 / 2) ^ 2 = 2 - Real.sqrt 3 * x + y := by
        calc (x - Real.sqrt 3 / 2) ^ 2 + (y + 1 / 2) ^ 2
            = (x ^ 2 + y ^ 2) + (Real.sqrt 3 / 2) ^ 2 + 1 / 4 - Real.sqrt 3 * x + y := by ring
          _ = 2 - Real.sqrt 3 * x + y := by rw [hxy, h34]; ring
      have hpr : 3 / 2 ≤ Real.sqrt 3 * x := by
        have hm := mul_le_mul_of_nonneg_left hx hs3p.le
        have h32 : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
          calc Real.sqrt 3 * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 2 := by ring
            _ = 3 / 2 := by rw [hs3]
        linarith
      linarith
    have h_mid : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ x → 1 / 2 ≤ y →
        (Real.sqrt 3 / 2 - x) ^ 2 + (y - 1 / 2) ^ 2 ≤ 1 := by
      intro x y hxy hx hy
      have hid : (Real.sqrt 3 / 2 - x) ^ 2 + (y - 1 / 2) ^ 2 = 2 - (Real.sqrt 3 * x + y) := by
        calc (Real.sqrt 3 / 2 - x) ^ 2 + (y - 1 / 2) ^ 2
            = (x ^ 2 + y ^ 2) + (Real.sqrt 3 / 2) ^ 2 + 1 / 4 - (Real.sqrt 3 * x + y) := by ring
          _ = 2 - (Real.sqrt 3 * x + y) := by rw [hxy, h34]; ring
      have hsq : 1 ≤ (Real.sqrt 3 * x + y) ^ 2 := by
        have hexp : (Real.sqrt 3 * x + y) ^ 2 = 1 + 2 * x * (x + Real.sqrt 3 * y) := by
          calc (Real.sqrt 3 * x + y) ^ 2
              = Real.sqrt 3 ^ 2 * x ^ 2 + 2 * Real.sqrt 3 * x * y + y ^ 2 := by ring
            _ = (x ^ 2 + y ^ 2) + 2 * x * (x + Real.sqrt 3 * y) := by rw [hs3]; ring
            _ = 1 + 2 * x * (x + Real.sqrt 3 * y) := by rw [hxy]
        have hnn : 0 ≤ 2 * x * (x + Real.sqrt 3 * y) := by positivity
        linarith
      have hge1 : 1 ≤ Real.sqrt 3 * x + y := by
        have hpos : 0 ≤ Real.sqrt 3 * x + y := by positivity
        nlinarith
      linarith
    by_cases ha1 : Real.sqrt 3 / 2 ≤ a
    · have hb_le : b ≤ 1 / 2 := by
        have ha2 : 3 / 4 ≤ a ^ 2 := by have := sq_le_sq' (by linarith) ha1; linarith
        have hb2 : b ^ 2 ≤ (1 / 2) ^ 2 := by linarith
        nlinarith
      exact ⟨0, 0, a, b, le_rfl, hb0, by norm_num, by linarith, hab.le,
        h_arc a b hab hb0 hb_le ha1, by linarith [hab]⟩
    · by_cases ha2 : a ≤ -Real.sqrt 3 / 2
      · have hb_le : b ≤ 1 / 2 := by
          have ha2' : 3 / 4 ≤ a ^ 2 := by
            have := sq_le_sq' (by linarith) (show Real.sqrt 3 / 2 ≤ -a by linarith); linarith
          have hb2 : b ^ 2 ≤ (1 / 2) ^ 2 := by linarith
          nlinarith
        have hna : (-a) ^ 2 + b ^ 2 = 1 := by linarith [show (-a) ^ 2 = a ^ 2 by ring]
        exact ⟨-a, b, 0, 0, hb0, le_rfl, hna.le,
          h_arc (-a) b hna hb0 hb_le (by linarith), by norm_num, by linarith, by linarith [hab]⟩
      · push Not at ha1 ha2
        have hb_ge : 1 / 2 ≤ b := by
          have ha2' : a ^ 2 < 3 / 4 := by
            have := sq_lt_sq' (show -(Real.sqrt 3 / 2) < a by linarith) ha1; linarith
          have hb2 : (1 / 2) ^ 2 < b ^ 2 := by linarith
          nlinarith
        by_cases ha0 : 0 ≤ a
        · exact ⟨Real.sqrt 3 / 2 - a, b - 1 / 2, Real.sqrt 3 / 2, 1 / 2,
            by linarith, by norm_num, h_mid a b hab ha0 hb_ge, by linarith [hab],
            by linarith, by norm_num, by linarith [hab]⟩
        · push Not at ha0
          have hna : (-a) ^ 2 + b ^ 2 = 1 := by linarith [show (-a) ^ 2 = a ^ 2 by ring]
          have hm := h_mid (-a) b hna (by linarith) hb_ge
          rw [show Real.sqrt 3 / 2 - -a = Real.sqrt 3 / 2 + a by ring] at hm
          exact ⟨Real.sqrt 3 / 2, 1 / 2, Real.sqrt 3 / 2 + a, b - 1 / 2,
            by norm_num, by linarith, by linarith, by norm_num, hm,
            by linarith [hab], by linarith [hab]⟩

private lemma exists_unitVecLinearIsom {d : ℕ} {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ L : Space d ≃ₗᵢ[ℝ] Space d, L u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space d), huv⟩
  · let z : Space d := u - v
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzp
    have hzne : ‖z‖ ^ 2 ≠ 0 := ne_of_gt hz2
    let g : Space d → Space d := fun x => x - (2 * inner ℝ x z / ‖z‖ ^ 2) • z
    let f : Space d →ₗ[ℝ] Space d :=
      { toFun := g
        map_add' := fun x y => by
          dsimp only [g]; rw [inner_add_left, mul_add, add_div, add_smul]; abel
        map_smul' := fun r x => by
          dsimp only [g]
          have hsc : 2 * inner ℝ (r • x) z / ‖z‖ ^ 2 = r * (2 * inner ℝ x z / ‖z‖ ^ 2) := by
            rw [inner_smul_left, RCLike.conj_to_real]; ring
          change r • x - (2 * inner ℝ (r • x) z / ‖z‖ ^ 2) • z =
            r • (x - (2 * inner ℝ x z / ‖z‖ ^ 2) • z)
          rw [hsc, mul_smul]; exact (smul_sub r x _).symm }
    have hinv : ∀ x : Space d, f (f x) = x := fun x => by
      set t : ℝ := 2 * inner ℝ x z / ‖z‖ ^ 2
      have hfz : 2 * inner ℝ (x - t • z) z / ‖z‖ ^ 2 = -t := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have ht : t * ‖z‖ ^ 2 = 2 * inner ℝ x z := div_mul_cancel₀ _ hzne
        rw [ht]; dsimp only [t]; ring
      change (x - t • z) - (2 * inner ℝ (x - t • z) z / ‖z‖ ^ 2) • z = x
      rw [hfz, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : Space d, ‖f x‖ = ‖x‖ := fun x => by
      set t : ℝ := 2 * inner ℝ x z / ‖z‖ ^ 2
      have ht : t * ‖z‖ ^ 2 = 2 * inner ℝ x z := div_mul_cancel₀ _ hzne
      have hsq : ‖x - t • z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        linear_combination t * ht
      exact (sq_eq_sq₀ (norm_nonneg (x - t • z)) (norm_nonneg x)).mp hsq
    have hfu : f u = v := by
      have huz : 2 * inner ℝ u z = ‖z‖ ^ 2 := by
        have h1 : ‖z‖ ^ 2 = 2 - 2 * inner ℝ u v := by
          change ‖u - v‖ ^ 2 = _; rw [norm_sub_sq_real, hu, hv]; ring
        have h2 : inner ℝ u z = 1 - inner ℝ u v := by
          change inner ℝ u (u - v) = _; rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]; ring
        linarith
      change u - (2 * inner ℝ u z / ‖z‖ ^ 2) • z = v
      rw [huz, div_self hzne, one_smul]; dsimp only [z]; abel
    exact ⟨{ LinearEquiv.ofInvolutive f hinv with norm_map' := hnorm }, hfu⟩

private lemma revolvedReuleaux_congruent {d : ℕ} (hd : 2 ≤ d) {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    AreCongruent d (revolvedReuleaux d u) (revolvedReuleaux d v) := by
  obtain ⟨L, hLu⟩ := exists_unitVecLinearIsom hu hv
  refine ⟨L.toIsometryEquiv, ?_⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    change L x ∈ _
    rw [mRR hd hu] at hx
    rw [mRR hd hv]
    have hs : inner ℝ (L x) v = inner ℝ x u := by rw [← hLu, L.inner_map_map]
    have hρ : ‖L x - inner ℝ x u • v‖ = ‖x - inner ℝ x u • u‖ := by
      rw [← hLu, ← map_smul, ← map_sub, L.norm_map]
    exact ⟨by rw [hs, hρ]; exact hx.1, by rw [hs, hρ]; exact hx.2⟩
  · intro hy
    refine ⟨L.symm y, ?_, by change L (L.symm y) = y; simp⟩
    rw [mRR hd hv] at hy
    rw [mRR hd hu]
    have hs : inner ℝ (L.symm y) u = inner ℝ y v := by
      calc inner ℝ (L.symm y) u = inner ℝ (L (L.symm y)) (L u) := (L.inner_map_map _ _).symm
        _ = inner ℝ y v := by simp [hLu]
    have hρ : ‖L.symm y - inner ℝ y v • u‖ = ‖y - inner ℝ y v • v‖ := by
      have hsu : L.symm v = u := by rw [← hLu]; simp
      rw [← hsu, ← map_smul, ← map_sub, L.symm.norm_map]
    exact ⟨by rw [hs, hρ]; exact hy.1, by rw [hs, hρ]; exact hy.2⟩

/-- For every `d >= 2` and every unit vector `u` in `R^d`, the revolved Reuleaux body
`revolvedReuleaux d u` has constant width `1`, and any two such bodies are congruent. -/
theorem isConstantWidthOne_revolvedReuleaux {d : ℕ} (hd : 2 ≤ d) (u : Space d) (hu : ‖u‖ = 1) :
    IsConstantWidthOne d (revolvedReuleaux d u) ∧
      ∀ v : Space d, ‖v‖ = 1 → AreCongruent d (revolvedReuleaux d u) (revolvedReuleaux d v) := by
  have h0mem : (0 : Space d) ∈ revolvedReuleaux d u := by
    rw [mRR hd hu]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp; nlinarith
  have hcp : IsCompact (revolvedReuleaux d u) :=
    (isCompact_closedBall 0 1).of_isClosed_subset
      (Metric.isClosed_closedBall.inter (isClosed_iInter fun _ => Metric.isClosed_closedBall))
      Set.inter_subset_left
  have hcv : Convex ℝ (revolvedReuleaux d u) :=
    (convex_closedBall 0 1).inter (convex_iInter fun _ => convex_closedBall _ 1)
  have hcw : IsConstantWidthOne d (revolvedReuleaux d u) := by
    refine cw_of_diam_le_and_chord ⟨0, h0mem⟩ hcp hcv (fun x hx y hy => ?_) (fun w hw => ?_)
    · obtain ⟨h1a, h1b⟩ := (mRR hd hu x).mp hx
      obtain ⟨h2a, h2b⟩ := (mRR hd hu y).mp hy
      set s₁ := inner ℝ x u; set z₁ := x - s₁ • u
      set s₂ := inner ℝ y u; set z₂ := y - s₂ • u
      have hz₁u : inner ℝ u z₁ = 0 := by
        rw [real_inner_comm, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
        simp [s₁]
      have hz₂u : inner ℝ u z₂ = 0 := by
        rw [real_inner_comm, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
        simp [s₂]
      have horth : inner ℝ ((s₁ - s₂) • u) (z₁ - z₂) = 0 := by
        rw [inner_smul_left, inner_sub_right, hz₁u, hz₂u]; simp
      have hsplit : x - y = (s₁ - s₂) • u + (z₁ - z₂) := by simp [z₁, z₂, sub_smul]; abel
      have hsq : ‖x - y‖ ^ 2 ≤ (s₁ - s₂) ^ 2 + (‖z₁‖ + ‖z₂‖) ^ 2 := by
        rw [hsplit, norm_add_sq_real, horth, norm_smul, hu]
        simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero]
        have := norm_sub_le z₁ z₂
        nlinarith [norm_nonneg (z₁ - z₂)]
      have hle1 := reuleaux_slice_props.1 s₁ ‖z₁‖ s₂ ‖z₂‖ (norm_nonneg _) (norm_nonneg _)
        h1a h1b h2a h2b
      rw [dist_eq_norm]; nlinarith [norm_nonneg (x - y)]
    · let a : ℝ := inner ℝ w u
      let z : Space d := w - a • u
      let b : ℝ := ‖z‖
      have hzu : inner ℝ z u = 0 := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp [a]
      have huz : inner ℝ u z = 0 := by rw [real_inner_comm, hzu]
      have hab : a ^ 2 + b ^ 2 = 1 := by
        have hw' : w = a • u + z := by simp [z]
        have h1 : ‖w‖ ^ 2 = 1 := by rw [hw]; norm_num
        rw [hw', norm_add_sq_real, inner_smul_left, huz, norm_smul, hu] at h1
        simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero] at h1
        change a ^ 2 + ‖z‖ ^ 2 = 1; linarith
      obtain ⟨v, hv, hvu, hw_eq⟩ : ∃ v : Space d, ‖v‖ = 1 ∧ inner ℝ v u = 0 ∧
          w = a • u + b • v := by
        by_cases hz : z = 0
        · obtain ⟨v, hv, hvu⟩ := exists_unit_orth hd u
          have hb0 : b = 0 := by simp [b, hz]
          exact ⟨v, hv, hvu, by rw [hb0, zero_smul, add_zero]; exact sub_eq_zero.mp hz⟩
        · have hbp : 0 < b := norm_pos_iff.mpr hz
          refine ⟨b⁻¹ • z, by simp [b, norm_smul, inv_mul_cancel₀ (ne_of_gt hbp)],
            by simp [inner_smul_left, hzu], ?_⟩
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hbp), one_smul]; simp [z]
      have huv : inner ℝ u v = 0 := by rw [real_inner_comm, hvu]
      obtain ⟨s₁, ρ₁, s₂, ρ₂, hρ₁, hρ₂, h1a, h1b, h2a, h2b, hge⟩ :=
        reuleaux_slice_props.2 a b hab (norm_nonneg z)
      let x : Space d := s₁ • u - ρ₁ • v
      let y : Space d := s₂ • u + ρ₂ • v
      have hxK : x ∈ revolvedReuleaux d u := by
        rw [mRR hd hu]
        have hsx : inner ℝ x u = s₁ := by
          rw [inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hvu]
          simp
        have hρx : ‖x - s₁ • u‖ = ρ₁ := by
          have : x - s₁ • u = (-ρ₁) • v := by simp [x]
          rw [this, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ₁]
        exact ⟨by rwa [hsx, hρx], by rwa [hsx, hρx]⟩
      have hyK : y ∈ revolvedReuleaux d u := by
        rw [mRR hd hu]
        have hsy : inner ℝ y u = s₂ := by
          rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hvu]
          simp
        have hρy : ‖y - s₂ • u‖ = ρ₂ := by
          have : y - s₂ • u = ρ₂ • v := by simp [y]
          rw [this, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ₂]
        exact ⟨by rwa [hsy, hρy], by rwa [hsy, hρy]⟩
      refine ⟨x, hxK, y, hyK, ?_⟩
      have hval : inner ℝ (y - x) w = a * (s₂ - s₁) + b * (ρ₂ + ρ₁) := by
        have hyx : y - x = (s₂ - s₁) • u + (ρ₂ + ρ₁) • v := by
          simp [x, y, sub_smul, add_smul]; abel
        rw [hyx, hw_eq, inner_add_left, inner_add_right, inner_add_right]
        simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu, hv, hvu, huv]
        ring
      linarith
  exact ⟨hcw, fun v hv => revolvedReuleaux_congruent hd hu hv⟩

private lemma reuleaux_wedge_mono {T sb cb a b : ℝ} (hsb : 0 < sb) (hcb : 0 < cb)
    (hsc : sb ^ 2 + cb ^ 2 = 1) (hT1 : 1 < T) (hgt : sb < a) (hab : a ^ 2 + b ^ 2 = 1)
    (hb0 : 0 ≤ b) (hmarg : 1 < T * sb + (1 / 2) * cb) :
    1 < T * a + (1 / 2) * b := by
  have htp : 0 < T := by linarith
  by_cases hbig : 1 < T * a
  · linarith
  · push Not at hbig
    let q : ℝ := 1 / T
    have hqp : 0 < q := one_div_pos.mpr htp
    have hq_lt : q < 1 := (div_lt_one htp).mpr hT1
    have hq2_lt : q ^ 2 < 1 := by
      have := sq_lt_sq' (by linarith) hq_lt; linarith
    have ha_le : a ≤ q := (le_div_iff₀ htp).mpr (by linarith)
    have hsb_lt : sb < q := lt_of_lt_of_le hgt ha_le
    let r : ℝ := Real.sqrt (1 - q ^ 2)
    have hqr : q ^ 2 + r ^ 2 = 1 := by
      have hr2 : r ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
      linarith
    have hrp : 0 < r := Real.sqrt_pos.mpr (by linarith)
    let l : ℝ := (a - sb) / (q - sb)
    have hl0 : 0 < l := div_pos (by linarith) (by linarith)
    have hl1 : 0 ≤ 1 - l := by
      have hle : l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have ha_conv : a = (1 - l) * sb + l * q := by
      have hne : q - sb ≠ 0 := by linarith
      have hmul : l * (q - sb) = a - sb := div_mul_cancel₀ _ hne
      linarith
    have hpr_le : sb * q + cb * r ≤ 1 := by
      have hnn := sq_nonneg (sb * r - cb * q)
      have hid : (sb * q + cb * r) ^ 2 + (sb * r - cb * q) ^ 2 = 1 := by
        calc (sb * q + cb * r) ^ 2 + (sb * r - cb * q) ^ 2
            = (sb ^ 2 + cb ^ 2) * (q ^ 2 + r ^ 2) := by ring
          _ = 1 := by rw [hsc, hqr, one_mul]
      nlinarith
    have hb_ge : (1 - l) * cb + l * r ≤ b := by
      have hsq : ((1 - l) * cb + l * r) ^ 2 ≤ b ^ 2 := by
        have hid : a ^ 2 + ((1 - l) * cb + l * r) ^ 2 =
            (1 - l) ^ 2 * (sb ^ 2 + cb ^ 2) + l ^ 2 * (q ^ 2 + r ^ 2) +
            2 * (1 - l) * l * (sb * q + cb * r) := by rw [ha_conv]; ring
        rw [hsc, hqr] at hid
        have hle1 : 2 * (1 - l) * l * (sb * q + cb * r) ≤ 2 * (1 - l) * l := by
          have := mul_le_mul_of_nonneg_left hpr_le (show 0 ≤ 2 * (1 - l) * l by positivity)
          linarith
        have hsum1 : (1 - l) ^ 2 * 1 + l ^ 2 * 1 + 2 * (1 - l) * l = 1 := by ring
        linarith
      have hnn : 0 ≤ (1 - l) * cb + l * r := add_nonneg (mul_nonneg hl1 hcb.le) (mul_pos hl0 hrp).le
      nlinarith
    have hTq : T * q = 1 := mul_one_div_cancel (ne_of_gt htp)
    have hlin : T * a = (1 - l) * (T * sb) + l := by
      calc T * a = (1 - l) * (T * sb) + l * (T * q) := by rw [ha_conv]; ring
        _ = (1 - l) * (T * sb) + l := by rw [hTq, mul_one]
    have hgt1 : 1 - l ≤ (1 - l) * (T * sb + (1 / 2) * cb) := by
      have := mul_le_mul_of_nonneg_left hmarg.le hl1; linarith
    have hgt2 : l < l * (1 + (1 / 2) * r) := by
      have : 0 < l * ((1 / 2) * r) := mul_pos hl0 (by linarith)
      linarith
    linarith

private lemma rRlDisj {d : ℕ} (hd : 2 ≤ d) {u₁ u₂ : Space d}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {t₁ t₂ c sb cb : ℝ}
    (h12 : inner ℝ u₁ u₂ < c) (hc : c = 1 - 2 * sb ^ 2)
    (hsb : 0 < sb) (hcb : 0 < cb) (hsc : sb ^ 2 + cb ^ 2 = 1)
    (hm₁ : 1 < (t₁ + Real.sqrt 3 / 2) * sb + (1 / 2) * cb)
    (hm₂ : 1 < (t₂ + Real.sqrt 3 / 2) * sb + (1 / 2) * cb)
    (ht₁ : 1 < t₁ + Real.sqrt 3 / 2) (ht₂ : 1 < t₂ + Real.sqrt 3 / 2) :
    Disjoint ((fun x => t₁ • u₁ + x) '' revolvedReuleaux d u₁)
      ((fun x => t₂ • u₂ + x) '' revolvedReuleaux d u₂) := by
  let w : Space d := u₁ - u₂
  have hw2 : ‖w‖ ^ 2 = 2 - 2 * inner ℝ u₁ u₂ := by
    simp [w, norm_sub_sq_real, hu₁, hu₂]; ring
  have hw_gt : 4 * sb ^ 2 < ‖w‖ ^ 2 := by linarith
  have hwn : 2 * sb < ‖w‖ := by
    have : (2 * sb) ^ 2 < ‖w‖ ^ 2 := by linarith
    nlinarith [norm_nonneg w]
  have hwpos : 0 < ‖w‖ := by linarith
  let n : Space d := ‖w‖⁻¹ • w
  have hn1 : ‖n‖ = 1 := by simp [n, norm_smul, inv_mul_cancel₀ (ne_of_gt hwpos)]
  have hnu₁ : inner ℝ u₁ n = ‖w‖ / 2 := by
    change inner ℝ u₁ (‖w‖⁻¹ • (u₁ - u₂)) = ‖w‖ / 2
    rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu₁, one_pow]
    have h1 : 1 - inner ℝ u₁ u₂ = ‖w‖ ^ 2 / 2 := by linarith
    have hne : ‖w‖ ≠ 0 := ne_of_gt hwpos
    rw [h1]; field_simp
  have hnu₂ : inner ℝ u₂ (-n) = ‖w‖ / 2 := by
    change inner ℝ u₂ (-(‖w‖⁻¹ • (u₁ - u₂))) = ‖w‖ / 2
    rw [inner_neg_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu₂]
    have h21 : inner ℝ u₂ u₁ = inner ℝ u₁ u₂ := real_inner_comm u₁ u₂
    have h1 : 1 - inner ℝ u₁ u₂ = ‖w‖ ^ 2 / 2 := by linarith
    have hne : ‖w‖ ≠ 0 := ne_of_gt hwpos
    rw [h21, show -(‖w‖⁻¹ * (inner ℝ u₁ u₂ - 1 ^ 2)) = ‖w‖⁻¹ * (1 - inner ℝ u₁ u₂) by ring, h1]
    field_simp
  have hhalf : ∀ (u m : Space d) (t : ℝ), ‖u‖ = 1 → ‖m‖ = 1 → sb < inner ℝ u m →
      1 < (t + Real.sqrt 3 / 2) * sb + (1 / 2) * cb → 1 < t + Real.sqrt 3 / 2 →
      ∀ x ∈ revolvedReuleaux d u, 0 < inner ℝ (t • u + x) m := by
    intro u m t hu hm hgt hmarg hT1 x hx
    set a : ℝ := inner ℝ u m
    let p : Space d := m - a • u
    have hpu : inner ℝ p u = 0 := by
      change inner ℝ (m - a • u) u = 0
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu]
      have hmu : inner ℝ m u = a := by rw [real_inner_comm]
      rw [hmu]; ring
    have hup : inner ℝ u p = 0 := by rw [real_inner_comm, hpu]
    have hp2 : ‖p‖ ^ 2 = 1 - a ^ 2 := by
      have hm' : m = a • u + p := by simp [p]
      have h1 : ‖m‖ ^ 2 = 1 := by rw [hm]; norm_num
      rw [hm', norm_add_sq_real, inner_smul_left, hup, norm_smul, hu] at h1
      simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero] at h1; linarith
    let b : ℝ := ‖p‖
    have hab : a ^ 2 + b ^ 2 = 1 := by change a ^ 2 + ‖p‖ ^ 2 = 1; linarith
    obtain ⟨v, hv, hvu, hm_eq⟩ : ∃ v : Space d, ‖v‖ = 1 ∧ inner ℝ v u = 0 ∧
        m = a • u - b • v := by
      by_cases hp0 : p = 0
      · obtain ⟨v, hv, hvu⟩ := exists_unit_orth hd u
        have hb0 : b = 0 := by simp [b, hp0]
        exact ⟨v, hv, hvu, by rw [hb0, zero_smul, sub_zero]; exact sub_eq_zero.mp hp0⟩
      · have hbp : 0 < b := norm_pos_iff.mpr hp0
        refine ⟨(-b⁻¹) • p, by simp [b, norm_smul, inv_mul_cancel₀ (ne_of_gt hbp)],
          by simp [inner_smul_left, hpu], ?_⟩
        simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hbp), p]
    have huv : inner ℝ u v = 0 := by rw [real_inner_comm, hvu]
    let c₀ : Space d := (Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v
    have hxc : ‖x - c₀‖ ≤ 1 := by
      have := Set.mem_iInter.mp hx.2 ⟨v, hv, hvu⟩
      simpa [Metric.mem_closedBall, dist_eq_norm, c₀] using this
    have hlow : (t + Real.sqrt 3 / 2) * a + (1 / 2) * b - 1 ≤ inner ℝ (t • u + x) m := by
      have hsplit : inner ℝ (t • u + x) m =
          inner ℝ (t • u + c₀) m - inner ℝ (c₀ - x) m := by
        have : t • u + x = (t • u + c₀) - (c₀ - x) := by abel
        rw [this, inner_sub_left]
      have hcm : inner ℝ (t • u + c₀) m = (t + Real.sqrt 3 / 2) * a + (1 / 2) * b := by
        have htc : t • u + c₀ = (t + Real.sqrt 3 / 2) • u - (1 / 2 : ℝ) • v := by
          simp [c₀, add_smul]; abel
        rw [htc, hm_eq, inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu, hv, hvu, huv]
        ring
      have hcs : inner ℝ (c₀ - x) m ≤ 1 := by
        calc inner ℝ (c₀ - x) m ≤ ‖c₀ - x‖ * ‖m‖ := real_inner_le_norm _ _
          _ ≤ 1 := by rw [hm, mul_one, norm_sub_rev]; exact hxc
      linarith
    linarith [reuleaux_wedge_mono hsb hcb hsc hT1 hgt hab (norm_nonneg p) hmarg]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  have hp1 := hhalf u₁ n t₁ hu₁ hn1 (by rw [hnu₁]; linarith) hm₁ ht₁ x₁ hx₁
  have hp2 := hhalf u₂ (-n) t₂ hu₂ (by rw [norm_neg, hn1]) (by rw [hnu₂]; linarith) hm₂ ht₂ x₂ hx₂
  have heq' : t₂ • u₂ + x₂ = t₁ • u₁ + x₁ := heq
  rw [heq', inner_neg_right] at hp2; linarith

private lemma radSlE {d : ℕ} {F K : Set (Space d)} (hF : IsCompact F)
    (hK : IsCompact K) {u : Space d} (hu : ‖u‖ = 1) {t₀ : ℝ}
    (hmeet₀ : (((fun x => t₀ • u + x) '' K) ∩ F).Nonempty) :
    ∃ t : ℝ, t₀ ≤ t ∧ (((fun x => t • u + x) '' K) ∩ F).Nonempty ∧
      Disjoint (interior ((fun x => t • u + x) '' K)) (interior F) := by
  let S : Set ℝ := {t : ℝ | t₀ ≤ t ∧ (((fun x => t • u + x) '' K) ∩ F).Nonempty}
  have hSne : S.Nonempty := ⟨t₀, le_rfl, hmeet₀⟩
  obtain ⟨M₁, hM₁⟩ := hF.isBounded.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ := hK.isBounded.subset_closedBall 0
  have hSbdd : BddAbove S := by
    refine ⟨max 0 (M₁ + M₂), fun t ht => ?_⟩
    rcases ht with ⟨_, y, ⟨x, hxK, rfl⟩, hyF⟩
    have h1 : ‖t • u + x‖ ≤ M₁ := by simpa [Metric.mem_closedBall] using hM₁ hyF
    have h2 : ‖x‖ ≤ M₂ := by simpa [Metric.mem_closedBall] using hM₂ hxK
    by_cases htpos : 0 ≤ t
    · have h3 : t = ‖t • u‖ := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg htpos]
      have h4 : ‖t • u‖ ≤ ‖t • u + x‖ + ‖x‖ := by
        have := norm_add_le (t • u + x) (-x)
        simpa using this
      exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  let t : ℝ := sSup S
  have ht0 : t₀ ≤ t := le_csSup hSbdd ⟨le_rfl, hmeet₀⟩
  have hmeet : (((fun x => t • u + x) '' K) ∩ F).Nonempty := by
    have hex : ∀ k : ℕ, ∃ tk ∈ S, t - 1 / ((k : ℝ) + 1) < tk := fun k => by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
      exact exists_lt_of_lt_csSup hSne (sub_lt_self t hpos)
    choose tk htkS htklt using hex
    have htkle : ∀ k, tk k ≤ t := fun k => le_csSup hSbdd (htkS k)
    have htklim : Filter.Tendsto tk Filter.atTop (nhds t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by
          have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (tendsto_const_nhds (x := t)).sub h0)
        tendsto_const_nhds (Filter.Eventually.of_forall fun k => (htklt k).le)
        (Filter.Eventually.of_forall htkle)
    choose yk hykK hykF using fun k => (htkS k).2
    choose xk hxkK hxk_eq using hykK
    obtain ⟨x, hxK, φ, hφmono, hxφ⟩ := hK.tendsto_subseq hxkK
    have hyφ : Filter.Tendsto (fun k => yk (φ k)) Filter.atTop (nhds (t • u + x)) := by
      have heq : (fun k => yk (φ k)) = fun k => tk (φ k) • u + xk (φ k) :=
        funext fun k => (hxk_eq (φ k)).symm
      rw [heq]
      exact ((htklim.comp hφmono.tendsto_atTop).smul_const u).add hxφ
    have hyF : t • u + x ∈ F :=
      hF.isClosed.mem_of_tendsto hyφ (Filter.Eventually.of_forall fun k => hykF (φ k))
    exact ⟨t • u + x, ⟨x, hxK, rfl⟩, hyF⟩
  refine ⟨t, ht0, hmeet, Set.disjoint_left.mpr fun z hzK hzF => ?_⟩
  obtain ⟨ε, hε, hzball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzF)
  have hzK' : z ∈ (fun x => t • u + x) '' K := interior_subset hzK
  rcases hzK' with ⟨x, hxK, rfl⟩
  let t' : ℝ := t + ε / 2
  have hz'F : t' • u + x ∈ F := hzball (by
    have hsub : (t' • u + x) - (t • u + x) = (ε / 2) • u := by
      dsimp only [t']; rw [add_smul]; abel
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith)
  have ht'S : t' ∈ S := ⟨by dsimp [t']; linarith, ⟨t' • u + x, ⟨x, hxK, rfl⟩, hz'F⟩⟩
  have := le_csSup hSbdd ht'S
  dsimp [t'] at this; linarith

private lemma exists_spherical_code {d : ℕ} (hd : 2 ≤ d) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ (n : ℕ) (u : Fin n → Space d),
      (∀ i, ‖u i‖ = 1) ∧
      Pairwise (fun i j => inner ℝ (u i) (u j) < c) ∧
      (1 / s) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (n : ℝ) := by
  have hc1 : c < 1 := by nlinarith [sq_pos_of_pos hs]
  let ρ : ℝ := Real.sqrt (2 * (1 - c)) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let Adm : Set ℕ := {k : ℕ | ∃ v : Fin k → Space d,
    (∀ i, ‖v i‖ = 1) ∧ Pairwise (fun i j => inner ℝ (v i) (v j) < c)}
  obtain ⟨u₀, hu₀⟩ := unit_vec_exists (by omega : 1 ≤ d)
  have hAne : Adm.Nonempty :=
    ⟨1, fun _ => u₀, fun _ => hu₀, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hAbdd : BddAbove Adm := by
    refine ⟨Nat.floor (((1 + ρ) / ρ) ^ d), fun k ⟨v, hv1, hvsep⟩ => Nat.le_floor ?_⟩
    refine disjoint_balls_card_le (c := v) (O := 0) (by omega) hρ (by linarith)
      (fun i j hij => ?_) (fun i x hx => ?_)
    · refine Metric.ball_disjoint_ball ?_
      have hsq : ‖v i - v j‖ ^ 2 > (2 * ρ) ^ 2 := by
        have h1 : ‖v i - v j‖ ^ 2 = 2 - 2 * inner ℝ (v i) (v j) := by
          rw [norm_sub_sq_real, hv1 i, hv1 j]; ring
        have h2 : (2 * ρ) ^ 2 = 2 * (1 - c) := by
          dsimp [ρ]
          calc (2 * (Real.sqrt (2 * (1 - c)) / 2)) ^ 2 = Real.sqrt (2 * (1 - c)) ^ 2 := by ring
            _ = 2 * (1 - c) := Real.sq_sqrt (by linarith)
        linarith [hvsep hij]
      rw [dist_eq_norm]; nlinarith [norm_nonneg (v i - v j)]
    · have h1 : dist x (v i) < ρ := Metric.mem_ball.mp hx
      have h2 : dist (v i) 0 = 1 := by simp [hv1 i]
      exact Metric.mem_ball.mpr (by linarith [dist_triangle x (v i) 0])
  let n : ℕ := sSup Adm
  obtain ⟨u, hu1, husep⟩ := Nat.sSup_mem hAne hAbdd
  have hcov : ∀ w : Space d, ‖w‖ = 1 → ∃ i : Fin n, c ≤ inner ℝ w (u i) := by
    intro w hw
    by_contra hno; push Not at hno
    let v : Fin (n + 1) → Space d := Fin.cases w u
    have hv : n + 1 ∈ Adm := by
      refine ⟨v, fun i => Fin.cases hw hu1 i, fun i j => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => hno j') j
      · refine Fin.cases
          (fun _ => by change inner ℝ (u i') w < c; rw [real_inner_comm]; exact hno i')
          (fun j' h => husep fun heq => h (congrArg Fin.succ heq)) j
    have := le_csSup hAbdd hv; omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  let μd : MeasureTheory.Measure (Space (m + 1)) := MeasureTheory.volume
  let μm : MeasureTheory.Measure (Space m) := MeasureTheory.volume
  let μ1 : MeasureTheory.Measure ℝ := MeasureTheory.volume
  let split : Space (m + 1) → ℝ × Space m := fun y =>
    (y.ofLp 0, WithLp.toLp 2 (fun j : Fin m => y.ofLp j.succ))
  have hsplit_mp : MeasureTheory.MeasurePreserving split μd (μ1.prod μm) := by
    have e1 := PiLp.volume_preserving_ofLp (Fin (m + 1))
    have e2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have e3 := (MeasureTheory.MeasurePreserving.id μ1).prod (PiLp.volume_preserving_toLp (Fin m))
    exact (e3.comp e2).comp e1
  let cone : Fin n → Set (Space (m + 1)) := fun i =>
    {x ∈ Metric.ball (0 : Space (m + 1)) 1 | c * ‖x‖ ≤ inner ℝ x (u i)}
  have hball_sub : Metric.ball (0 : Space (m + 1)) 1 ⊆
      ({0} : Set (Space (m + 1))) ∪ ⋃ i : Fin n, cone i := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨i, hi⟩ := hcov (‖x‖⁻¹ • x) (by simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hxn)])
      rw [inner_smul_left] at hi; simp only [RCLike.conj_to_real] at hi
      refine Set.mem_iUnion.mpr ⟨i, hx, ?_⟩
      have := mul_le_mul_of_nonneg_left hi hxn.le
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hxn), one_mul, mul_comm ‖x‖ c] at this
  have hcone_vol : ∀ i : Fin n,
      μd (cone i) ≤ ENNReal.ofReal s ^ m * μm (Metric.ball 0 1) := by
    intro i
    let e₀ : Space (m + 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨L, hLu⟩ := exists_unitVecLinearIsom (hu1 i) he₀
    have hmp : MeasureTheory.MeasurePreserving (split ∘ L) μd (μ1.prod μm) :=
      hsplit_mp.comp (LinearIsometryEquiv.measurePreserving L)
    let box : Set (ℝ × Space m) := Set.Icc 0 1 ×ˢ Metric.ball (0 : Space m) s
    have hpre : cone i ⊆ (split ∘ L) ⁻¹' box := by
      intro x ⟨hxB, hxc⟩
      have hxn : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hxB
      have hy0 : (L x).ofLp 0 = inner ℝ x (u i) := by
        have h1 : inner ℝ (L x) e₀ = (L x).ofLp 0 := by
          simp [e₀, EuclideanSpace.inner_single_right]
        rw [← h1, ← hLu, L.inner_map_map]
      have hy_norm : ((L x).ofLp 0) ^ 2 + ‖(split (L x)).2‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by rw [L.norm_map]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h1
        have h2 : ‖(split (L x)).2‖ ^ 2 =
            ∑ j : Fin m, ((L x).ofLp j.succ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [split]
        simp only [Real.norm_eq_abs, sq_abs] at h1 h2; linarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 ≤ (L x).ofLp 0; rw [hy0]
        exact (mul_nonneg hc.le (norm_nonneg x)).trans hxc
      · change (L x).ofLp 0 ≤ 1; rw [hy0]
        calc inner ℝ x (u i) ≤ ‖x‖ * ‖u i‖ := real_inner_le_norm _ _
          _ ≤ 1 := by rw [hu1 i, mul_one]; exact hxn.le
      · refine Metric.mem_ball.mpr ?_
        rw [dist_zero_right]
        change ‖(split (L x)).2‖ < s
        have hx2_lt : ‖x‖ ^ 2 < 1 := by
          have := sq_lt_sq' (by linarith [norm_nonneg x]) hxn; linarith
        have hy02 : c ^ 2 * ‖x‖ ^ 2 ≤ ((L x).ofLp 0) ^ 2 := by
          rw [hy0, ← mul_pow]
          exact sq_le_sq' (by linarith [mul_nonneg hc.le (norm_nonneg x)]) hxc
        have htail : ‖(split (L x)).2‖ ^ 2 ≤ s ^ 2 * ‖x‖ ^ 2 := by
          have hid : c ^ 2 * ‖x‖ ^ 2 + s ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 := by
            linear_combination ‖x‖ ^ 2 * hcs
          linarith
        have hlt2 : ‖(split (L x)).2‖ ^ 2 < s ^ 2 :=
          lt_of_le_of_lt htail (by
            have := mul_lt_mul_of_pos_left hx2_lt (sq_pos_of_pos hs); linarith)
        nlinarith [norm_nonneg (split (L x)).2]
    have hmeas_box : MeasurableSet box := measurableSet_Icc.prod measurableSet_ball
    calc μd (cone i)
        ≤ μd ((split ∘ L) ⁻¹' box) := MeasureTheory.measure_mono hpre
      _ = (μ1.prod μm) box := hmp.measure_preimage hmeas_box.nullMeasurableSet
      _ = μ1 (Set.Icc 0 1) * μm (Metric.ball 0 s) := MeasureTheory.Measure.prod_prod _ _
      _ = ENNReal.ofReal s ^ m * μm (Metric.ball 0 1) := by
          have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
          have hv := μm.addHaar_ball (0 : Space m) hs.le
          rw [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_pow hs.le] at hv
          rw [Real.volume_Icc, hv]; simp
  let dR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hdR : 2 ≤ dR := by dsimp [dR]; exact_mod_cast hd
  let a : ℝ := 1 / Real.sqrt dR
  let r : ℝ := Real.sqrt (1 - 1 / dR)
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := by
    dsimp [r]; refine Real.sqrt_pos.mpr ?_
    have : 1 / dR < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hcyl_vol : ENNReal.ofReal (2 * a * r ^ m) * μm (Metric.ball 0 1) ≤
      μd (Metric.ball 0 1) := by
    let cyl : Set (ℝ × Space m) := Set.Ioo (-a) a ×ˢ Metric.ball (0 : Space m) r
    have hsub : split ⁻¹' cyl ⊆ Metric.ball (0 : Space (m + 1)) 1 := by
      intro y ⟨hy0, hyr⟩
      have h0 : (y.ofLp 0) ^ 2 < 1 / dR := by
        have habs : |y.ofLp 0| < a := abs_lt.mpr hy0
        have ha2 : a ^ 2 = 1 / dR := by
          dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        nlinarith [abs_nonneg (y.ofLp 0), sq_abs (y.ofLp 0)]
      have h1 : ‖(split y).2‖ ^ 2 < 1 - 1 / dR := by
        have hlt : ‖(split y).2‖ < r := by simpa [Metric.mem_ball] using hyr
        have hr2 : r ^ 2 = 1 - 1 / dR := Real.sq_sqrt (by
          have : 1 / dR ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith)
        nlinarith [norm_nonneg (split y).2]
      have hyn : ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 + ‖(split y).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
        simp [split]
      simp only [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg y]
    have hmeas : MeasurableSet cyl := measurableSet_Ioo.prod measurableSet_ball
    have hv := hsplit_mp.measure_preimage hmeas.nullMeasurableSet
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hbm := μm.addHaar_ball (0 : Space m) hr.le
    rw [finrank_euclideanSpace, Fintype.card_fin] at hbm
    have hprod : (μ1.prod μm) cyl =
        ENNReal.ofReal (2 * a * r ^ m) * μm (Metric.ball 0 1) := by
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, hbm,
        show a - -a = 2 * a by ring, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [← hprod, ← hv]
    exact MeasureTheory.measure_mono hsub
  have hcomb : ENNReal.ofReal (2 * a * r ^ m) * μm (Metric.ball 0 1) ≤
      (n : ENNReal) * ENNReal.ofReal s ^ m * μm (Metric.ball 0 1) := by
    calc ENNReal.ofReal (2 * a * r ^ m) * μm (Metric.ball 0 1)
        ≤ μd (Metric.ball 0 1) := hcyl_vol
      _ ≤ μd {0} + ∑ i : Fin n, μd (cone i) :=
          (MeasureTheory.measure_mono hball_sub).trans
            ((MeasureTheory.measure_union_le _ _).trans
              (add_le_add_right (MeasureTheory.measure_iUnion_fintype_le μd cone) _))
      _ = ∑ i : Fin n, μd (cone i) := by simp [μd]
      _ ≤ ∑ _ : Fin n, ENNReal.ofReal s ^ m * μm (Metric.ball 0 1) :=
          Finset.sum_le_sum fun i _ => hcone_vol i
      _ = (n : ENNReal) * ENNReal.ofReal s ^ m * μm (Metric.ball 0 1) := by
          simp [mul_assoc]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm0 : μm (Metric.ball 0 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μm (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hmT : μm (Metric.ball 0 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  have hleE : ENNReal.ofReal (2 * a * r ^ m) ≤ ENNReal.ofReal ((n : ℝ) * s ^ m) := by
    have h1 := (ENNReal.mul_le_mul_iff_left hm0 hmT).mp hcomb
    rwa [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at h1
  have hleR : 2 * a * r ^ m ≤ (n : ℝ) * s ^ m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hleE
  have hrm : (1 / 2 : ℝ) ≤ r ^ m := by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (m : ℝ))]
    have hpow_le : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
            pow_le_pow_left₀ (by positivity) hstep m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel (ne_of_gt hmR)]
    have hexp_le : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2) ≤ 2 := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith
      have hsq : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos (1 / 2)]
    have hprod1 : (r ^ 2 * (1 + 1 / (m : ℝ))) = 1 := by
      have hr2 : r ^ 2 = 1 - 1 / ((m : ℝ) + 1) := by
        have h1 : 1 / dR < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h2 : dR = (m : ℝ) + 1 := by dsimp [dR]; push_cast; ring
        dsimp [r]; rw [Real.sq_sqrt (by linarith), h2]
      have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [hr2]; field_simp; ring
    have hsq_ge : (1 / 4 : ℝ) ≤ (r ^ m) ^ 2 := by
      have h1 : (r ^ m) ^ 2 * (1 + 1 / (m : ℝ)) ^ m = 1 := by
        rw [show (r ^ m) ^ 2 = (r ^ 2) ^ m by rw [← pow_mul, mul_comm, pow_mul],
          ← mul_pow, hprod1, one_pow]
      have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ 4 := hpow_le.trans hexp_le
      nlinarith [pow_nonneg hr.le m]
    nlinarith [pow_nonneg hr.le m]
  have ha_le : a ≤ (n : ℝ) * s ^ m := by nlinarith
  refine ⟨n, u, hu1, husep, ?_⟩
  rw [Nat.add_sub_cancel, one_div_pow, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)),
    div_le_iff₀ (pow_pos hs m)]
  have ha_eq : a * Real.sqrt ((m + 1 : ℕ) : ℝ) = 1 :=
    one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hm1 := mul_le_mul_of_nonneg_right ha_le
    (Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ))
  rw [ha_eq] at hm1
  linarith

/-- General exponential lower bound for all `d >= 2` from revolved Reuleaux bodies around the ball
`closedBall 0 (1 / 2)`: `((11 / 8) ^ (d - 1)) / sqrt d <= N_{B(0, 1/2)}^{ext,strict}(d) <= N(d)`,
with base `11 / 8 = 1.375` strictly exceeding `2^(0.4014...)`. -/
theorem maxDisjointTouching_ge_exp {d : ℕ} (hd : 2 ≤ d) :
    ((11 : ℝ) / 8) ^ (d - 1) / Real.sqrt (d : ℝ) ≤
      (maxStrictExteriorTouchingOf d (Metric.closedBall 0 (1 / 2)) : ℝ) ∧
    ((11 : ℝ) / 8) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxDisjointTouching d : ℝ) := by
  let s : ℝ := 8 / 11
  let c : ℝ := Real.sqrt 57 / 11
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : 0 < s := by dsimp [s]; norm_num
  let sb : ℝ := Real.sqrt ((1 - c) / 2)
  let cb : ℝ := Real.sqrt ((1 + c) / 2)
  have hc1 : c < 1 := by nlinarith [sq_pos_of_pos hs]
  have hsb : 0 < sb := Real.sqrt_pos.mpr (by linarith)
  have hcb : 0 < cb := Real.sqrt_pos.mpr (by linarith)
  have hsb2 : sb ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  have hcb2 : cb ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hsc : sb ^ 2 + cb ^ 2 = 1 := by linarith
  have hmarg : 1 < (1 / 2 + Real.sqrt 3 / 2) * sb + (1 / 2) * cb := by
    have hs57 : (754983 : ℝ) / 100000 < Real.sqrt 57 ∧ Real.sqrt 57 < 754984 / 100000 := by
      constructor
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 754983 / 100000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 754984 / 100000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsb_gt : (39601 : ℝ) / 100000 < sb := by
      have hsq : (39601 / 100000 : ℝ) ^ 2 < sb ^ 2 := by
        have hc_hi : c < 754984 / 1100000 := by dsimp [c]; linarith [hs57.2]
        rw [hsb2]; linarith
      nlinarith
    have hcb_gt : (91824 : ℝ) / 100000 < cb := by
      have hsq : (91824 / 100000 : ℝ) ^ 2 < cb ^ 2 := by
        have hc_lo : (754983 : ℝ) / 1100000 < c := by dsimp [c]; linarith [hs57.1]
        rw [hcb2]; linarith
      nlinarith
    have hs3_gt : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173205 / 100000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hT_gt : (1 : ℝ) < 1 / 2 + Real.sqrt 3 / 2 := by
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨n, u, hu1, husep, hcard⟩ := exists_spherical_code hd hc hs hcs
  let Fs : Fin n → Set (Space d) := fun i =>
    (fun x => (1 / 2 : ℝ) • u i + x) '' revolvedReuleaux d (u i)
  have hcw : ∀ i, IsConstantWidthOne d (Fs i) := fun i =>
    cwTr (isConstantWidthOne_revolvedReuleaux hd (u i) (hu1 i)).1
      ((1 / 2 : ℝ) • u i)
  have hdisj : Pairwise (fun i j => Disjoint (Fs i) (Fs j)) := fun i j hij =>
    rRlDisj hd (hu1 i) (hu1 j) (husep hij) (by linarith)
      hsb hcb hsc hmarg hmarg hT_gt hT_gt
  have hmeet : ∀ i, (Fs i ∩ Metric.closedBall 0 (1 / 2)).Nonempty := fun i => by
    refine ⟨(1 / 2 : ℝ) • u i, ⟨0, ?_, by simp⟩, ?_⟩
    · rw [mRR hd (hu1 i)]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp; nlinarith
    · simp [Metric.mem_closedBall, norm_smul, hu1 i]
  have hext : ∀ i, Disjoint (interior (Fs i)) (interior (Metric.closedBall 0 (1 / 2))) := by
    intro i
    refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    rcases interior_subset hy1 with ⟨x, hx, rfl⟩
    have hyn : ‖(1 / 2 : ℝ) • u i + x‖ < 1 / 2 := by
      rw [interior_closedBall 0 (by norm_num)] at hy2
      simpa [Metric.mem_ball] using hy2
    have hxu : 0 ≤ inner ℝ x (u i) := by
      obtain ⟨_, h2⟩ := (mRR hd (hu1 i) x).mp hx
      by_contra hlt; push Not at hlt
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have ha : 3 / 4 < (inner ℝ x (u i) - Real.sqrt 3 / 2) ^ 2 := by
        have := sq_lt_sq' (by linarith)
          (show Real.sqrt 3 / 2 < Real.sqrt 3 / 2 - inner ℝ x (u i) by linarith)
        rw [div_pow, hs3] at this; linarith
      have hb : 1 / 4 ≤ (‖x - inner ℝ x (u i) • u i‖ + 1 / 2) ^ 2 := by
        nlinarith [norm_nonneg (x - inner ℝ x (u i) • u i)]
      linarith
    have hge : (1 / 2 : ℝ) ≤ inner ℝ ((1 / 2 : ℝ) • u i + x) (u i) := by
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu1 i]
      simp; linarith
    have hle : inner ℝ ((1 / 2 : ℝ) • u i + x) (u i) ≤ ‖(1 / 2 : ℝ) • u i + x‖ := by
      simpa [hu1 i] using real_inner_le_norm ((1 / 2 : ℝ) • u i + x) (u i)
    linarith
  have hmemS : n ∈ strictExteriorCountsOf d (Metric.closedBall 0 (1 / 2)) :=
    ⟨Fs, ⟨hcw, hdisj, hmeet⟩, hext⟩
  have hmemA : n ∈ admissibleCounts d :=
    ⟨Metric.closedBall 0 (1 / 2), Fs, isConstantWidthOne_closedBall 0, hcw, hdisj, hmeet⟩
  have hbddA := (admissibleCounts_bddAbove (by omega : 1 ≤ d)).2.1
  have hbddS : BddAbove (strictExteriorCountsOf d (Metric.closedBall 0 (1 / 2))) := by
    rcases hbddA with ⟨M, hM⟩
    exact ⟨M, fun k hk => by
      rcases hk with ⟨Gs, hG, _⟩
      exact hM ⟨Metric.closedBall 0 (1 / 2), Gs, isConstantWidthOne_closedBall 0, hG⟩⟩
  have h1s : 1 / s = (11 : ℝ) / 8 := by dsimp [s]; norm_num
  rw [h1s] at hcard
  exact ⟨hcard.trans (Nat.cast_le.mpr (le_csSup hbddS hmemS)),
    hcard.trans (Nat.cast_le.mpr (le_csSup hbddA hmemA))⟩

/-- Universal fixed-body exponential lower bound for all `d >= 2` and every constant-width-`1` body
`F` in `R^d`: `((7 / 6) ^ (d - 1)) / sqrt d <= N_F^{ext,strict}(d) <= N_F(d)`, realized by
strictly pairwise disjoint congruent revolved Reuleaux bodies touching `F` externally. -/
theorem maxStrictExteriorTouchingOf_ge_exp {d : ℕ} (hd : 2 ≤ d) (F : Set (Space d))
    (hF : IsConstantWidthOne d F) :
    ((7 : ℝ) / 6) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxStrictExteriorTouchingOf d F : ℝ) ∧
      ((7 : ℝ) / 6) ^ (d - 1) / Real.sqrt (d : ℝ) ≤ (maxDisjointTouchingOf d F : ℝ) := by
  obtain ⟨cF, rF, hrFlo, _, hballF, _⟩ := constantWidthOne_inradius_ge (by omega) F hF
  have hrF_ge : 1 - 1 / Real.sqrt 2 ≤ rF := by
    linarith [(jungRadius_bounds (by omega : 1 ≤ d)).2.1]
  have hrF0 : 0 < rF := by linarith [(jungRadius_bounds (by omega : 1 ≤ d)).2.2]
  let s : ℝ := 6 / 7
  let c : ℝ := Real.sqrt 13 / 7
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : 0 < s := by dsimp [s]; norm_num
  have hc1 : c < 1 := by nlinarith [sq_pos_of_pos hs]
  let sb : ℝ := Real.sqrt ((1 - c) / 2)
  let cb : ℝ := Real.sqrt ((1 + c) / 2)
  have hsb : 0 < sb := Real.sqrt_pos.mpr (by linarith)
  have hcb : 0 < cb := Real.sqrt_pos.mpr (by linarith)
  have hsb2 : sb ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  have hcb2 : cb ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hsc : sb ^ 2 + cb ^ 2 = 1 := by linarith
  have hmarg : ∀ t : ℝ, rF ≤ t → 1 < (t + Real.sqrt 3 / 2) * sb + (1 / 2) * cb := by
    intro t ht
    have hs13 : (3605 : ℝ) / 1000 < Real.sqrt 13 ∧ Real.sqrt 13 < 3606 / 1000 := by
      constructor
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3605 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3606 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsb_gt : (492 : ℝ) / 1000 < sb := by
      have : (492 / 1000 : ℝ) ^ 2 < sb ^ 2 := by rw [hsb2]; dsimp [c]; linarith [hs13.2]
      nlinarith
    have hcb_gt : (870 : ℝ) / 1000 < cb := by
      have : (870 / 1000 : ℝ) ^ 2 < cb ^ 2 := by rw [hcb2]; dsimp [c]; linarith [hs13.1]
      nlinarith
    have hs3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hr2 : (292 : ℝ) / 1000 < 1 - 1 / Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 > 1414 / 1000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have : 1 / Real.sqrt 2 < 708 / 1000 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith
    nlinarith
  have hT_gt : ∀ t : ℝ, rF ≤ t → 1 < t + Real.sqrt 3 / 2 := by
    intro t ht
    have hs3 : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs2 : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h12 : 1 / Real.sqrt 2 < 708 / 1000 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    linarith
  let F₀ : Set (Space d) := (fun x => -cF + x) '' F
  have hF₀cp : IsCompact F₀ := hF.2.1.image (continuous_const.add continuous_id)
  obtain ⟨n, u, hu1, husep, hcard⟩ := exists_spherical_code hd hc hs hcs
  have hslide : ∀ i : Fin n, ∃ t : ℝ, rF ≤ t ∧
      (((fun x => t • u i + x) '' revolvedReuleaux d (u i)) ∩ F₀).Nonempty ∧
      Disjoint (interior ((fun x => t • u i + x) '' revolvedReuleaux d (u i))) (interior F₀) := by
    intro i
    have hcwR := (isConstantWidthOne_revolvedReuleaux hd (u i) (hu1 i)).1
    refine radSlE hF₀cp hcwR.2.1 (hu1 i) ⟨rF • u i, ⟨0, ?_, by simp⟩, ?_⟩
    · rw [mRR hd (hu1 i)]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp; nlinarith
    · exact ⟨cF + rF • u i, hballF (by
        simp [Metric.mem_closedBall, norm_smul, hu1 i, Real.norm_of_nonneg hrF0.le]),
        neg_add_cancel_left cF (rF • u i)⟩
  choose t htr hmeet₀ hext₀ using hslide
  let Fs : Fin n → Set (Space d) := fun i =>
    (fun x => (cF + t i • u i) + x) '' revolvedReuleaux d (u i)
  have htranslate_apply : ∀ z : Space d, trIsom cF z = cF + z := fun z => by
    simp [trIsom, add_comm]
  have hshift : ∀ i, Fs i = (trIsom cF) ''
      ((fun x => t i • u i + x) '' revolvedReuleaux d (u i)) := fun i => by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨t i • u i + x, ⟨x, hx, rfl⟩, by
        rw [htranslate_apply]; exact (add_assoc cF (t i • u i) x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [htranslate_apply]; exact add_assoc cF (t i • u i) x⟩
  have hFshift : F = (trIsom cF) '' F₀ := by
    ext y; constructor
    · intro hy; exact ⟨-cF + y, ⟨y, hy, rfl⟩, by rw [htranslate_apply, add_neg_cancel_left]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [htranslate_apply, add_neg_cancel_left]; exact hx
  have hcw : ∀ i, IsConstantWidthOne d (Fs i) := fun i =>
    cwTr (isConstantWidthOne_revolvedReuleaux hd (u i) (hu1 i)).1
      (cF + t i • u i)
  have hdisj : Pairwise (fun i j => Disjoint (Fs i) (Fs j)) := fun i j hij => by
    change Disjoint (Fs i) (Fs j)
    rw [hshift i, hshift j]
    exact Set.disjoint_image_of_injective (trIsom cF).injective
      (rRlDisj hd (hu1 i) (hu1 j) (husep hij) (by linarith)
        hsb hcb hsc (hmarg (t i) (htr i)) (hmarg (t j) (htr j))
        (hT_gt (t i) (htr i)) (hT_gt (t j) (htr j)))
  have hmeet : ∀ i, (Fs i ∩ F).Nonempty := fun i => by
    obtain ⟨z, hz1, hz2⟩ := hmeet₀ i
    exact ⟨trIsom cF z, by rw [hshift i]; exact ⟨z, hz1, rfl⟩,
      by rw [hFshift]; exact ⟨z, hz2, rfl⟩⟩
  have hext : ∀ i, Disjoint (interior (Fs i)) (interior F) := fun i => by
    have hi1 : interior (Fs i) = (trIsom cF) ''
        interior ((fun x => t i • u i + x) '' revolvedReuleaux d (u i)) := by
      rw [hshift i]; exact ((trIsom cF).toHomeomorph.image_interior _).symm
    have hi2 : interior F = (trIsom cF) '' interior F₀ := by
      calc interior F = interior ((trIsom cF) '' F₀) := congrArg interior hFshift
        _ = (trIsom cF) '' interior F₀ :=
            ((trIsom cF).toHomeomorph.image_interior _).symm
    rw [hi1, hi2]
    exact Set.disjoint_image_of_injective (trIsom cF).injective (hext₀ i)
  have hmemS : n ∈ strictExteriorCountsOf d F := ⟨Fs, ⟨hcw, hdisj, hmeet⟩, hext⟩
  have hmemO : n ∈ admissibleCountsOf d F := ⟨Fs, hcw, hdisj, hmeet⟩
  rcases (admissibleCounts_bddAbove (by omega : 1 ≤ d)).2.1 with ⟨M, hM⟩
  have hbddO : BddAbove (admissibleCountsOf d F) :=
    ⟨M, fun k hk => by rcases hk with ⟨Gs, hG⟩; exact hM ⟨F, Gs, hF, hG⟩⟩
  have hbddS : BddAbove (strictExteriorCountsOf d F) :=
    ⟨M, fun k hk => by rcases hk with ⟨Gs, hG, _⟩; exact hM ⟨F, Gs, hF, hG⟩⟩
  have h1s : 1 / s = (7 : ℝ) / 6 := by dsimp [s]; norm_num
  rw [h1s] at hcard
  exact ⟨hcard.trans (Nat.cast_le.mpr (le_csSup hbddS hmemS)),
    hcard.trans (Nat.cast_le.mpr (le_csSup hbddO hmemO))⟩

private def code20Nat : ℕ → ℤ × ℤ × ℤ
  | 0 => (224, 41, 445)
  | 1 => (-162, 155, 447)
  | 2 => (0, -289, 408)
  | 3 => (199, 387, 246)
  | 4 => (-364, -162, 302)
  | 5 => (357, -270, 223)
  | 6 => (-189, 435, 159)
  | 7 => (-184, -456, 91)
  | 8 => (469, 112, 132)
  | 9 => (-467, 157, 84)
  | 10 => (179, -459, -84)
  | 11 => (90, 474, -132)
  | 12 => (-447, -204, -91)
  | 13 => (443, -168, -159)
  | 14 => (-286, 344, -223)
  | 15 => (-145, -371, -302)
  | 16 => (378, 217, -246)
  | 17 => (-289, -13, -408)
  | 18 => (162, -155, -447)
  | _ => (31, 226, -445)

private def code20Pt (i : Fin 20) : ℤ × ℤ × ℤ :=
  code20Nat i.1

private def intDot3 (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private def code20SepNat (i j : ℕ) : Prop :=
  intDot3 (code20Nat i) (code20Nat j) ≤ 0 ∨
    5184 * intDot3 (code20Nat i) (code20Nat j) ^ 2 <
      2401 * intDot3 (code20Nat i) (code20Nat i) * intDot3 (code20Nat j) (code20Nat j)

private lemma code20_norm_pos (i : Fin 20) : 0 < intDot3 (code20Pt i) (code20Pt i) := by
  fin_cases i <;> norm_num [intDot3, code20Pt, code20Nat]

private lemma code20_sep_a {i j : ℕ} (hi : i < 5) (hij : i < j) (hj : j < 20) :
    code20SepNat i j := by
  interval_cases i <;> interval_cases j <;>
    (norm_num [code20SepNat, code20Nat]; norm_num [intDot3])

private lemma code20_sep_b {i j : ℕ} (hi0 : 5 ≤ i) (hi1 : i < 10) (hij : i < j) (hj : j < 20) :
    code20SepNat i j := by
  interval_cases i <;> interval_cases j <;>
    (norm_num [code20SepNat, code20Nat]; norm_num [intDot3])

private lemma code20_sep_c {i j : ℕ} (hi0 : 10 ≤ i) (hi1 : i < 20) (hij : i < j) (hj : j < 20) :
    code20SepNat i j := by
  interval_cases i <;> interval_cases j <;>
    (norm_num [code20SepNat, code20Nat]; norm_num [intDot3])

private lemma code20_sep_row (i j : Fin 20) (hij : i < j) :
    code20SepNat i.1 j.1 := by
  have hlt : i.1 < j.1 := hij
  by_cases h5 : i.1 < 5
  · exact code20_sep_a h5 hlt j.2
  · by_cases h10 : i.1 < 10
    · exact code20_sep_b (by omega) h10 hlt j.2
    · exact code20_sep_c (by omega) i.2 hlt j.2

/-- Explicit three-dimensional lower bound: at least `20` strictly pairwise disjoint congruent
revolved Reuleaux bodies of constant width `1` in `R^3` touch `closedBall 0 (1 / 2)` externally
(strictly exceeding the three-dimensional Euclidean sphere kissing number `12`), so
`20 <= maxDisjointTouching 3`. -/
theorem maxDisjointTouching_three_ge_twenty :
    20 ≤ maxStrictExteriorTouchingOf 3 (Metric.closedBall 0 (1 / 2)) ∧
      20 ≤ maxDisjointTouching 3 := by
  let raw : Fin 20 → Space 3 := fun i =>
    WithLp.toLp 2 fun k : Fin 3 =>
      if k.1 = 0 then ((code20Pt i).1 : ℝ)
      else if k.1 = 1 then ((code20Pt i).2.1 : ℝ)
      else ((code20Pt i).2.2 : ℝ)
  have hraw_sq : ∀ i, ‖raw i‖ ^ 2 = (intDot3 (code20Pt i) (code20Pt i) : ℝ) := fun i => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [raw, intDot3]; ring
  have hraw_pos : ∀ i, 0 < ‖raw i‖ := fun i => by
    have h : (0 : ℝ) < ‖raw i‖ ^ 2 := by rw [hraw_sq]; exact_mod_cast code20_norm_pos i
    nlinarith [norm_nonneg (raw i)]
  let u : Fin 20 → Space 3 := fun i => ‖raw i‖⁻¹ • raw i
  have hu1 : ∀ i, ‖u i‖ = 1 := fun i => by
    simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt (hraw_pos i))]
  have husep : Pairwise (fun i j => inner ℝ (u i) (u j) < 49 / 72) := by
    have hlt : ∀ i j : Fin 20, i < j → inner ℝ (u i) (u j) < 49 / 72 := by
      intro i j hij
      have hdot : inner ℝ (raw i) (raw j) = (intDot3 (code20Pt i) (code20Pt j) : ℝ) := by
        simp [raw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          intDot3, mul_comm]
      have hin : inner ℝ (u i) (u j) =
          (intDot3 (code20Pt i) (code20Pt j) : ℝ) / (‖raw i‖ * ‖raw j‖) := by
        simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hdot]
        ring
      rw [hin, div_lt_div_iff₀ (mul_pos (hraw_pos i) (hraw_pos j)) (by norm_num)]
      rcases code20_sep_row i j hij with hle | hsq
      · have h1 : (intDot3 (code20Pt i) (code20Pt j) : ℝ) ≤ 0 := by exact_mod_cast hle
        have h2 : 0 < ‖raw i‖ * ‖raw j‖ := mul_pos (hraw_pos i) (hraw_pos j)
        linarith
      · have hsqR : (5184 : ℝ) * (intDot3 (code20Pt i) (code20Pt j) : ℝ) ^ 2 <
            2401 * ‖raw i‖ ^ 2 * ‖raw j‖ ^ 2 := by
          rw [hraw_sq i, hraw_sq j]; exact_mod_cast hsq
        have h2 : 0 < 49 * (‖raw i‖ * ‖raw j‖) := mul_pos (by norm_num)
          (mul_pos (hraw_pos i) (hraw_pos j))
        nlinarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [real_inner_comm]; exact hlt j i h
  let sb : ℝ := Real.sqrt 23 / 12
  let cb : ℝ := 11 / 12
  have hsc : sb ^ 2 + cb ^ 2 = 1 := by
    dsimp [sb, cb]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hmarg : 1 < (1 / 2 + Real.sqrt 3 / 2) * sb + (1 / 2) * cb := by
    have hs23 : (4795 : ℝ) / 1000 < Real.sqrt 23 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4795 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs3 : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [sb, cb]; nlinarith
  have hT_gt : (1 : ℝ) < 1 / 2 + Real.sqrt 3 / 2 := by
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let Fs : Fin 20 → Set (Space 3) := fun i =>
    (fun x => (1 / 2 : ℝ) • u i + x) '' revolvedReuleaux 3 (u i)
  have hd : 2 ≤ (3 : ℕ) := by norm_num
  have hcw : ∀ i, IsConstantWidthOne 3 (Fs i) := fun i =>
    cwTr (isConstantWidthOne_revolvedReuleaux hd (u i) (hu1 i)).1
      ((1 / 2 : ℝ) • u i)
  have hdisj : Pairwise (fun i j => Disjoint (Fs i) (Fs j)) := fun i j hij =>
    rRlDisj hd (hu1 i) (hu1 j) (husep hij)
      (by dsimp [sb]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      (by dsimp [sb]; positivity) (by dsimp [cb]; norm_num) hsc hmarg hmarg hT_gt hT_gt
  have hmeet : ∀ i, (Fs i ∩ Metric.closedBall 0 (1 / 2)).Nonempty := fun i =>
    ⟨(1 / 2 : ℝ) • u i, ⟨0, by
      rw [mRR hd (hu1 i)]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp; nlinarith, by simp⟩,
      by simp [Metric.mem_closedBall, norm_smul, hu1 i]⟩
  have hext : ∀ i, Disjoint (interior (Fs i)) (interior (Metric.closedBall 0 (1 / 2))) := by
    intro i
    refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    rcases interior_subset hy1 with ⟨x, hx, rfl⟩
    rw [interior_closedBall 0 (by norm_num)] at hy2
    have hyn : ‖(1 / 2 : ℝ) • u i + x‖ < 1 / 2 := by simpa [Metric.mem_ball] using hy2
    have hxu : 0 ≤ inner ℝ x (u i) := by
      obtain ⟨_, h2⟩ := (mRR hd (hu1 i) x).mp hx
      by_contra hlt; push Not at hlt
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have ha : 3 / 4 < (inner ℝ x (u i) - Real.sqrt 3 / 2) ^ 2 := by
        have := sq_lt_sq' (by linarith)
          (show Real.sqrt 3 / 2 < Real.sqrt 3 / 2 - inner ℝ x (u i) by linarith)
        rw [div_pow, hs3] at this; linarith
      have hb : 1 / 4 ≤ (‖x - inner ℝ x (u i) • u i‖ + 1 / 2) ^ 2 := by
        nlinarith [norm_nonneg (x - inner ℝ x (u i) • u i)]
      linarith
    have hge : (1 / 2 : ℝ) ≤ inner ℝ ((1 / 2 : ℝ) • u i + x) (u i) := by
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu1 i]; simp; linarith
    have hle : inner ℝ ((1 / 2 : ℝ) • u i + x) (u i) ≤ ‖(1 / 2 : ℝ) • u i + x‖ := by
      simpa [hu1 i] using real_inner_le_norm ((1 / 2 : ℝ) • u i + x) (u i)
    linarith
  rcases (admissibleCounts_bddAbove (by norm_num : 1 ≤ 3)).2.1 with ⟨M, hM⟩
  have hbddA : BddAbove (admissibleCounts 3) := ⟨M, hM⟩
  have hbddS : BddAbove (strictExteriorCountsOf 3 (Metric.closedBall 0 (1 / 2))) :=
    ⟨M, fun k hk => by
      rcases hk with ⟨Gs, hG, _⟩
      exact hM ⟨Metric.closedBall 0 (1 / 2), Gs, isConstantWidthOne_closedBall 0, hG⟩⟩
  have hmemS : 20 ∈ strictExteriorCountsOf 3 (Metric.closedBall 0 (1 / 2)) :=
    ⟨Fs, ⟨hcw, hdisj, hmeet⟩, hext⟩
  have hmemA : 20 ∈ admissibleCounts 3 :=
    ⟨_, Fs, isConstantWidthOne_closedBall 0, hcw, hdisj, hmeet⟩
  exact ⟨le_csSup hbddS hmemS, le_csSup hbddA hmemA⟩

/-! ### Section 5: Planar Reuleaux bodies, regular Reuleaux polygons, and disk hierarchy -/

private lemma planePoint_apply_zero (x y : ℝ) : (planePoint x y).ofLp 0 = x := rfl

private lemma planePoint_apply_one (x y : ℝ) : (planePoint x y).ofLp 1 = y := rfl

private lemma planePoint_zero : planePoint 0 0 = 0 := by
  ext i; fin_cases i <;> simp [planePoint]

private lemma pPt_add (x₁ y₁ x₂ y₂ : ℝ) :
    planePoint x₁ y₁ + planePoint x₂ y₂ = planePoint (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp [planePoint]

private lemma pPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planePoint x₁ y₁ - planePoint x₂ y₂ = planePoint (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp [planePoint]

private lemma pPt_smul (a x y : ℝ) :
    a • planePoint x y = planePoint (a * x) (a * y) := by
  ext i; fin_cases i <;> simp [planePoint]

private lemma pPt_self (p : Space 2) :
    planePoint (p.ofLp 0) (p.ofLp 1) = p := by
  ext i; fin_cases i <;> simp [planePoint]

private lemma planePoint_inner (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (planePoint x₁ y₁) (planePoint x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp [planePoint, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    mul_comm]

private lemma pPt_norm_sq (x y : ℝ) :
    ‖planePoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [planePoint]

private lemma planePoint_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖planePoint x y‖ = 1 := by
  have hsq : ‖planePoint x y‖ ^ 2 = 1 := by rw [pPt_norm_sq, h]
  nlinarith [norm_nonneg (planePoint x y)]

private noncomputable def pUnit (θ : ℝ) : Space 2 :=
  planePoint (Real.cos θ) (Real.sin θ)

private noncomputable def vAng (u v : Space 2) : ℝ :=
  Real.arccos (inner ℝ u v / (‖u‖ * ‖v‖))

private lemma pUnit_norm (θ : ℝ) : ‖pUnit θ‖ = 1 :=
  planePoint_unit (Real.cos_sq_add_sin_sq θ)

private lemma pU_in (θ₁ θ₂ : ℝ) :
    inner ℝ (pUnit θ₁) (pUnit θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [pUnit, pUnit, planePoint_inner, Real.cos_sub]

private lemma cos_sin_taylor {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have mono_ge : ∀ (f g : ℝ → ℝ), (∀ s, HasDerivAt f (g s) s) → (∀ s ≥ 0, 0 ≤ g s) →
      f 0 = 0 → ∀ t ≥ 0, 0 ≤ f t := fun f g hd hg hf0 t ht => by
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; exact hg s (interior_subset hs))
    simpa [hf0] using hm (Set.mem_Ici.mpr le_rfl) ht ht
  have hpow : ∀ (k : ℕ) (c s : ℝ), HasDerivAt (fun u : ℝ => u ^ (k + 1) / c)
      (((k + 1 : ℕ) : ℝ) * s ^ k / c) s := fun k c s => by
    simpa [div_eq_mul_inv, mul_assoc] using (hasDerivAt_pow (k + 1) s).div_const c
  have h1 : ∀ t ≥ (0 : ℝ), 0 ≤ t - Real.sin t :=
    mono_ge _ (fun s => 1 - Real.cos s)
      (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
      (fun s _ => sub_nonneg.mpr (Real.cos_le_one s)) (by simp)
  have h2 : ∀ t ≥ (0 : ℝ), 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    mono_ge _ (fun s => s - Real.sin s) (fun s =>
      ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub (hpow 1 2 s))).congr_deriv
        (by push_cast; ring)) h1 (by norm_num)
  have h3 : ∀ t ≥ (0 : ℝ), 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    mono_ge _ (fun s => Real.cos s - (1 - s ^ 2 / 2)) (fun s =>
      ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub (hpow 2 6 s))).congr_deriv
        (by push_cast; ring)) h2 (by norm_num)
  have h4 : ∀ t ≥ (0 : ℝ), 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t :=
    mono_ge _ (fun s => Real.sin s - (s - s ^ 3 / 6)) (fun s =>
      ((((hasDerivAt_const s 1).sub (hpow 1 2 s)).add (hpow 3 24 s)).sub
        (Real.hasDerivAt_cos s)).congr_deriv (by push_cast; ring)) h3 (by norm_num)
  have h5 : ∀ t ≥ (0 : ℝ), 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t :=
    mono_ge _ (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (fun s =>
      ((((hasDerivAt_id s).sub (hpow 2 6 s)).add (hpow 4 120 s)).sub
        (Real.hasDerivAt_sin s)).congr_deriv (by push_cast; ring)) h4 (by norm_num)
  have h6 : ∀ t ≥ (0 : ℝ), 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    mono_ge _ (fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) (fun s =>
      ((Real.hasDerivAt_cos s).sub
        ((((hasDerivAt_const s 1).sub (hpow 1 2 s)).add (hpow 3 24 s)).sub
          (hpow 5 720 s))).congr_deriv (by push_cast; ring)) h5 (by norm_num)
  have h7 : ∀ t ≥ (0 : ℝ), 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    mono_ge _ (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (fun s =>
      ((Real.hasDerivAt_sin s).sub
        ((((hasDerivAt_id s).sub (hpow 2 6 s)).add (hpow 4 120 s)).sub
          (hpow 6 5040 s))).congr_deriv (by push_cast; ring)) h6 (by norm_num)
  have h8 : ∀ t ≥ (0 : ℝ),
      0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t :=
    mono_ge _ (fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (fun s =>
      ((((((hasDerivAt_const s 1).sub (hpow 1 2 s)).add (hpow 3 24 s)).sub
        (hpow 5 720 s)).add (hpow 7 40320 s)).sub (Real.hasDerivAt_cos s)).congr_deriv
        (by push_cast; ring)) h7 (by norm_num)
  exact ⟨by linarith [h2 x hx], by linarith [h4 x hx], by linarith [h6 x hx],
    by linarith [h8 x hx]⟩

private noncomputable def polarAngle (v : Space 2) : ℝ :=
  if 0 ≤ v.ofLp 1 then Real.arccos (v.ofLp 0 / ‖v‖)
  else 2 * Real.pi - Real.arccos (v.ofLp 0 / ‖v‖)

private lemma polarAngle_spec {v : Space 2} (hv : v ≠ 0) :
    0 ≤ polarAngle v ∧ polarAngle v < 2 * Real.pi ∧
      v = ‖v‖ • pUnit (polarAngle v) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have habs : |v.ofLp 0 / ‖v‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    have : v.ofLp 0 ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v.ofLp 1)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this hn.le)
  have hlo : -1 ≤ v.ofLp 0 / ‖v‖ := (abs_le.mp habs).1
  have hhi : v.ofLp 0 / ‖v‖ ≤ 1 := (abs_le.mp habs).2
  have ha0 : 0 ≤ Real.arccos (v.ofLp 0 / ‖v‖) := Real.arccos_nonneg _
  have hapi : Real.arccos (v.ofLp 0 / ‖v‖) ≤ Real.pi := Real.arccos_le_pi _
  have hsin_sq : 1 - (v.ofLp 0 / ‖v‖) ^ 2 = (v.ofLp 1 / ‖v‖) ^ 2 := by
    field_simp [ne_of_gt hn]; linarith
  by_cases hy : 0 ≤ v.ofLp 1
  · have hpa : polarAngle v = Real.arccos (v.ofLp 0 / ‖v‖) := if_pos hy
    refine ⟨by rw [hpa]; exact ha0, by rw [hpa]; linarith [Real.pi_pos], ?_⟩
    have hc : Real.cos (polarAngle v) = v.ofLp 0 / ‖v‖ := by
      rw [hpa, Real.cos_arccos hlo hhi]
    have hs : Real.sin (polarAngle v) = v.ofLp 1 / ‖v‖ := by
      rw [hpa, Real.sin_arccos, hsin_sq, Real.sqrt_sq (div_nonneg hy hn.le)]
    rw [pUnit, pPt_smul, hc, hs, mul_div_cancel₀ _ (ne_of_gt hn),
      mul_div_cancel₀ _ (ne_of_gt hn), pPt_self]
  · push Not at hy
    have hpa : polarAngle v = 2 * Real.pi - Real.arccos (v.ofLp 0 / ‖v‖) := if_neg (not_le.mpr hy)
    have hapos : 0 < Real.arccos (v.ofLp 0 / ‖v‖) := by
      by_contra hle; push Not at hle
      have heq : Real.arccos (v.ofLp 0 / ‖v‖) = 0 := le_antisymm hle ha0
      have hc1 : v.ofLp 0 / ‖v‖ = 1 := by
        rw [← Real.cos_arccos hlo hhi, heq, Real.cos_zero]
      have hx : v.ofLp 0 = ‖v‖ := (div_eq_one_iff_eq (ne_of_gt hn)).mp hc1
      nlinarith [sq_pos_of_neg hy]
    refine ⟨by rw [hpa]; linarith, by rw [hpa]; linarith, ?_⟩
    have hc : Real.cos (polarAngle v) = v.ofLp 0 / ‖v‖ := by
      rw [hpa, Real.cos_two_pi_sub, Real.cos_arccos hlo hhi]
    have hs : Real.sin (polarAngle v) = v.ofLp 1 / ‖v‖ := by
      have : Real.sin (2 * Real.pi - Real.arccos (v.ofLp 0 / ‖v‖)) =
          -Real.sin (Real.arccos (v.ofLp 0 / ‖v‖)) := by
        rw [show 2 * Real.pi - Real.arccos (v.ofLp 0 / ‖v‖) =
          -Real.arccos (v.ofLp 0 / ‖v‖) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_neg]
      rw [hpa, this, Real.sin_arccos, hsin_sq, ← neg_sq,
        Real.sqrt_sq (by linarith [div_neg_of_neg_of_pos hy hn])]
      ring
    rw [pUnit, pPt_smul, hc, hs, mul_div_cancel₀ _ (ne_of_gt hn),
      mul_div_cancel₀ _ (ne_of_gt hn), pPt_self]

private def cArc {n : ℕ} (e : Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ k : Fin n,
    if (a.1 < b.1 ∧ a.1 ≤ k.1 ∧ k.1 < b.1) ∨ (b.1 < a.1 ∧ (a.1 ≤ k.1 ∨ k.1 < b.1))
    then e k else 0

private lemma cA_sym {n : ℕ} (e : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    cArc e a b + cArc e b a = ∑ k : Fin n, e k := by
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rw [cArc, cArc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : (a.1 < b.1 ∧ a.1 ≤ k.1 ∧ k.1 < b.1) ∨ (b.1 < a.1 ∧ (a.1 ≤ k.1 ∨ k.1 < b.1))
  · have h2 : ¬ ((b.1 < a.1 ∧ b.1 ≤ k.1 ∧ k.1 < a.1) ∨
        (a.1 < b.1 ∧ (b.1 ≤ k.1 ∨ k.1 < a.1))) := by omega
    rw [if_pos h1, if_neg h2, add_zero]
  · have h2 : (b.1 < a.1 ∧ b.1 ≤ k.1 ∧ k.1 < a.1) ∨
        (a.1 < b.1 ∧ (b.1 ≤ k.1 ∨ k.1 < a.1)) := by omega
    rw [if_neg h1, if_pos h2, zero_add]

private lemma cycArc_nonneg {n : ℕ} {e : Fin n → ℝ} (he : ∀ k, 0 ≤ e k) (a b : Fin n) :
    0 ≤ cArc e a b :=
  Finset.sum_nonneg fun k _ => by split_ifs; exacts [he k, le_rfl]

private lemma fin_sort_perm : ∀ {n : ℕ} (f : Fin n → ℝ),
    ∃ σ : Equiv.Perm (Fin n), Monotone (f ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun a => Fin.elim0 a⟩
  | n + 1, f => by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨τ, hτ⟩ := fin_sort_perm (fun j : Fin n => f (i₀.succAbove j))
    let e₁ : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := Fin.cases i₀ (fun j => i₀.succAbove (τ j))
        invFun := fun x =>
          if hx : x = i₀ then 0
          else (τ.symm ⟨if x < i₀ then x.1 else x.1 - 1, by
            have := x.2; have : x.1 ≠ i₀.1 := Fin.val_ne_of_ne hx
            split_ifs <;> omega⟩).succ
        left_inv := fun k => by
          refine Fin.cases (by simp) (fun j => ?_) k
          have hne : i₀.succAbove (τ j) ≠ i₀ := Fin.succAbove_ne i₀ (τ j)
          dsimp only; rw [Fin.cases_succ, dif_neg hne, Fin.succ_inj]
          apply τ.injective; rw [Equiv.apply_symm_apply]; ext
          by_cases hlt : (τ j).castSucc < i₀
          · have h1 : i₀.succAbove (τ j) = (τ j).castSucc := Fin.succAbove_of_castSucc_lt i₀ _ hlt
            change (if i₀.succAbove (τ j) < i₀ then (i₀.succAbove (τ j)).1
              else (i₀.succAbove (τ j)).1 - 1) = (τ j).1
            rw [if_pos (h1 ▸ hlt), h1]; rfl
          · push Not at hlt
            have h1 : i₀.succAbove (τ j) = (τ j).succ := Fin.succAbove_of_le_castSucc i₀ _ hlt
            have h2 : ¬ (i₀.succAbove (τ j) < i₀) :=
              not_lt.mpr (h1 ▸ le_trans hlt (Fin.castSucc_le_succ _))
            change (if i₀.succAbove (τ j) < i₀ then (i₀.succAbove (τ j)).1
              else (i₀.succAbove (τ j)).1 - 1) = (τ j).1
            rw [if_neg h2, h1]; rfl
        right_inv := fun x => by
          by_cases hx : x = i₀
          · simp [hx]
          · simp only [dif_neg hx, Fin.cases_succ, Equiv.apply_symm_apply]
            have hne : x.1 ≠ i₀.1 := Fin.val_ne_of_ne hx
            split_ifs with hlt
            · have hc : (⟨x.1, by omega⟩ : Fin n).castSucc < i₀ := hlt
              rw [Fin.succAbove_of_castSucc_lt i₀ _ hc]; rfl
            · have hc : i₀ ≤ (⟨x.1 - 1, by omega⟩ : Fin n).castSucc := by
                change i₀.1 ≤ x.1 - 1; omega
              rw [Fin.succAbove_of_le_castSucc i₀ _ hc]; ext; simp; omega }
    refine ⟨e₁, fun a b => ?_⟩
    refine Fin.cases (fun _ => hi₀ (e₁ b) (Finset.mem_univ _)) (fun ja => ?_) a
    refine Fin.cases (fun h => absurd h (Nat.not_succ_le_zero ja.1)) (fun jb h => ?_) b
    exact hτ (Fin.succ_le_succ_iff.mp h)

private lemma cyclic_polar_order {n : ℕ} (hn : 2 ≤ n) (v : Fin n → Space 2)
    (hv : ∀ i, v i ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin n)) (e : Fin n → ℝ),
      (∀ k, 0 ≤ e k) ∧ (∑ k : Fin n, e k = 2 * Real.pi) ∧
      (∀ k : Fin n,
        e k = cArc e k ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ a b : Fin n, a ≠ b →
        vAng (v (σ a)) (v (σ b)) =
          min (cArc e a b) (cArc e b a)) := by
  let θ₀ : Fin n → ℝ := fun i => polarAngle (v i)
  obtain ⟨σ, hmono⟩ := fin_sort_perm θ₀
  let θ : Fin n → ℝ := θ₀ ∘ σ
  have hnpos : 0 < n := by omega
  have hθ_rg : ∀ k : Fin n, 0 ≤ θ k ∧ θ k < 2 * Real.pi := fun k =>
    ⟨(polarAngle_spec (hv (σ k))).1, (polarAngle_spec (hv (σ k))).2.1⟩
  let e : Fin n → ℝ := fun k =>
    if hk : k.1 + 1 < n then θ ⟨k.1 + 1, hk⟩ - θ k
    else 2 * Real.pi + θ ⟨0, hnpos⟩ - θ k
  have he_nn : ∀ k : Fin n, 0 ≤ e k := fun k => by
    dsimp only [e]
    split_ifs with hk
    · exact sub_nonneg.mpr (hmono (show k ≤ ⟨k.1 + 1, hk⟩ from Nat.le_succ k.1))
    · linarith [(hθ_rg ⟨0, hnpos⟩).1, (hθ_rg k).2]
  have htel : ∀ m : ℕ, (hm : m < n) →
      (∑ j ∈ Finset.range m,
        (if h : j < n then e ⟨j, h⟩ else 0)) = θ ⟨m, hm⟩ - θ ⟨0, hnpos⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega)]
      have heq : e ⟨m, by omega⟩ = θ ⟨m + 1, hm⟩ - θ ⟨m, by omega⟩ := dif_pos hm
      rw [heq]; ring
  have he_sum : ∑ k : Fin n, e k = 2 * Real.pi := by
    have h1 : (∑ k : Fin n, e k) =
        ∑ j ∈ Finset.range n, (if h : j < n then e ⟨j, h⟩ else 0) := by
      refine Finset.sum_bij (fun (k : Fin n) _ => k.1)
        (fun k _ => Finset.mem_range.mpr k.2)
        (fun a _ b _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ => by simp [k.2])
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    rw [h1, Finset.sum_range_succ, htel m (Nat.lt_succ_self m), dif_pos (Nat.lt_succ_self m)]
    have hlast : e ⟨m, Nat.lt_succ_self m⟩ =
        2 * Real.pi + θ ⟨0, hnpos⟩ - θ ⟨m, Nat.lt_succ_self m⟩ := dif_neg (by simp)
    rw [hlast]; ring
  have harc_lt : ∀ a b : Fin n, a.1 < b.1 → cArc e a b = θ b - θ a := by
    intro a b hab
    have h1 : cArc e a b =
        (∑ j ∈ Finset.range b.1, if h : j < n then e ⟨j, h⟩ else 0) -
        (∑ j ∈ Finset.range a.1, if h : j < n then e ⟨j, h⟩ else 0) := by
      have hsub : ∀ r : ℕ, r < n →
          (∑ j ∈ Finset.range r, if h : j < n then e ⟨j, h⟩ else 0) =
          ∑ k : Fin n, if k.1 < r then e k else 0 := fun r hr => by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (k : Fin n) _ => k.1)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun x _ y _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, Nat.lt_trans (Finset.mem_range.mp hj) hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          (fun k _ => by simp [k.2])
      rw [hsub b.1 b.2, hsub a.1 a.2, cArc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1' : ¬ (b.1 < a.1) := by omega
      by_cases hkb : k.1 < b.1 <;> by_cases hka : k.1 < a.1
      · have hle : ¬ (a.1 ≤ k.1) := by omega
        simp [hab, h1', hkb, hka, hle]
      · have hle : a.1 ≤ k.1 := by omega
        simp [hab, h1', hkb, hka, hle]
      · omega
      · have hle : a.1 ≤ k.1 := by omega
        simp [hab, h1', hkb, hka, hle]
    rw [h1, htel b.1 b.2, htel a.1 a.2]; ring
  have he_edge : ∀ k : Fin n,
      e k = cArc e k ⟨(k.1 + 1) % n, Nat.mod_lt _ hnpos⟩ := fun k => by
    let kn : Fin n := ⟨(k.1 + 1) % n, Nat.mod_lt _ hnpos⟩
    rw [cArc]
    have hsingle : ∀ j : Fin n,
        ((k.1 < kn.1 ∧ k.1 ≤ j.1 ∧ j.1 < kn.1) ∨ (kn.1 < k.1 ∧ (k.1 ≤ j.1 ∨ j.1 < kn.1))) ↔
          j = k := fun j => by
      by_cases hk : k.1 + 1 < n
      · have hkn : kn.1 = k.1 + 1 := Nat.mod_eq_of_lt hk
        rw [hkn, Fin.ext_iff]; omega
      · have hk1 : k.1 + 1 = n := by have := k.2; omega
        have hkn : kn.1 = 0 := by dsimp [kn]; rw [hk1, Nat.mod_self]
        rw [hkn, Fin.ext_iff]; have := j.2; omega
    have hcongr : (∑ j : Fin n,
        if (k.1 < kn.1 ∧ k.1 ≤ j.1 ∧ j.1 < kn.1) ∨ (kn.1 < k.1 ∧ (k.1 ≤ j.1 ∨ j.1 < kn.1))
        then e j else 0) = ∑ j : Fin n, if j = k then e j else 0 :=
      Finset.sum_congr rfl fun j _ => if_congr (hsingle j) rfl rfl
    rw [hcongr]; simp
  have hang : ∀ a b : Fin n, a ≠ b →
      vAng (v (σ a)) (v (σ b)) =
        min (cArc e a b) (cArc e b a) := by
    intro a b hab
    have hsum : cArc e a b + cArc e b a = 2 * Real.pi := by
      rw [cA_sym e hab, he_sum]
    have hcos_arc : Real.cos (cArc e a b) = Real.cos (θ b - θ a) := by
      rcases lt_or_gt_of_ne (fun h : a.1 = b.1 => hab (Fin.ext h)) with h | h
      · rw [harc_lt a b h]
      · have hba := harc_lt b a h
        have : cArc e a b = 2 * Real.pi - (θ a - θ b) := by linarith
        rw [this, Real.cos_two_pi_sub, ← Real.cos_neg (θ a - θ b), neg_sub]
    let m : ℝ := min (cArc e a b) (cArc e b a)
    have hm0 : 0 ≤ m := le_min (cycArc_nonneg he_nn a b) (cycArc_nonneg he_nn b a)
    have hmpi : m ≤ Real.pi := by
      rcases min_cases (cArc e a b) (cArc e b a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hcosm : Real.cos m = Real.cos (θ b - θ a) := by
      rcases min_cases (cArc e a b) (cArc e b a) with ⟨h1, _⟩ | ⟨h1, _⟩
      · dsimp [m]; rw [h1, hcos_arc]
      · dsimp [m]; rw [h1, show cArc e b a = 2 * Real.pi - cArc e a b by linarith,
          Real.cos_two_pi_sub, hcos_arc]
    have hva := (polarAngle_spec (hv (σ a))).2.2
    have hvb := (polarAngle_spec (hv (σ b))).2.2
    have hna : 0 < ‖v (σ a)‖ := norm_pos_iff.mpr (hv (σ a))
    have hnb : 0 < ‖v (σ b)‖ := norm_pos_iff.mpr (hv (σ b))
    have hin : inner ℝ (v (σ a)) (v (σ b)) / (‖v (σ a)‖ * ‖v (σ b)‖) = Real.cos m := by
      have h1 : inner ℝ (v (σ a)) (v (σ b)) =
          ‖v (σ a)‖ * ‖v (σ b)‖ * Real.cos (θ b - θ a) := by
        conv_lhs => rw [hva, hvb]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, pU_in,
          ← Real.cos_neg, neg_sub]
        change ‖v (σ a)‖ * (‖v (σ b)‖ * Real.cos (θ b - θ a)) = _
        ring
      rw [h1, mul_div_cancel_left₀ _ (ne_of_gt (mul_pos hna hnb)), hcosm]
    rw [vAng, hin, Real.arccos_cos hm0 hmpi]
  exact ⟨σ, e, he_nn, he_sum, he_edge, hang⟩

private noncomputable def pRotE (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Space 2 ≃ₗᵢ[ℝ] Space 2 :=
  let toF : Space 2 →ₗ[ℝ] Space 2 :=
    { toFun := fun p => planePoint (c * p.ofLp 0 - s * p.ofLp 1) (s * p.ofLp 0 + c * p.ofLp 1)
      map_add' := fun p q => by
        ext i; fin_cases i
        · simp [planePoint]; ring
        · simp [planePoint]; ring
      map_smul' := fun a p => by
        ext i; fin_cases i
        · simp [planePoint]; ring
        · simp [planePoint]; ring }
  let invF : Space 2 →ₗ[ℝ] Space 2 :=
    { toFun := fun p => planePoint (c * p.ofLp 0 + s * p.ofLp 1) (-s * p.ofLp 0 + c * p.ofLp 1)
      map_add' := fun p q => by
        ext i; fin_cases i
        · simp [planePoint]; ring
        · simp [planePoint]; ring
      map_smul' := fun a p => by
        ext i; fin_cases i
        · simp [planePoint]; ring
        · simp [planePoint]; ring }
  { toLinearEquiv := LinearEquiv.ofLinearMap toF invF
      (by
        ext p i; fin_cases i <;> simp [toF, invF, planePoint]
        · linear_combination p.ofLp 0 * hcs
        · linear_combination p.ofLp 1 * hcs)
      (by
        ext p i; fin_cases i <;> simp [toF, invF, planePoint]
        · linear_combination p.ofLp 0 * hcs
        · linear_combination p.ofLp 1 * hcs)
    norm_map' := fun p => by
      have hsq : ‖toF p‖ ^ 2 = ‖p‖ ^ 2 := by
        change ‖planePoint (c * p.ofLp 0 - s * p.ofLp 1)
          (s * p.ofLp 0 + c * p.ofLp 1)‖ ^ 2 = ‖p‖ ^ 2
        rw [pPt_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        linear_combination (p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) * hcs
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private noncomputable def planeReflY : Space 2 ≃ₗᵢ[ℝ] Space 2 :=
  let f : Space 2 →ₗ[ℝ] Space 2 :=
    { toFun := fun p => planePoint (p.ofLp 0) (-p.ofLp 1)
      map_add' := fun p q => by
        ext i; fin_cases i
        · simp [planePoint]
        · simp [planePoint]; ring
      map_smul' := fun a p => by ext i; fin_cases i <;> simp [planePoint] }
  { toLinearEquiv := LinearEquiv.ofInvolutive f
      (fun p => by
        ext i; fin_cases i
        · simp [f, planePoint]
        · simp [f, planePoint])
    norm_map' := fun p => by
      have hsq : ‖f p‖ ^ 2 = ‖p‖ ^ 2 := by
        change ‖planePoint (p.ofLp 0) (-p.ofLp 1)‖ ^ 2 = ‖p‖ ^ 2
        rw [pPt_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma reuleauxTriangle_eq_revolved :
    reuleauxTriangle = revolvedReuleaux 2 (planePoint 1 0) := by
  ext x
  simp only [reuleauxTriangle, revolvedReuleaux, planePoint_zero, Set.mem_inter_iff,
    Set.mem_iInter, Metric.mem_closedBall, Subtype.forall]
  have h1 : (Real.sqrt 3 / 2 : ℝ) • planePoint 1 0 - (1 / 2 : ℝ) • planePoint 0 1 =
      planePoint (Real.sqrt 3 / 2) (-1 / 2) := by
    ext i; fin_cases i
    · simp [planePoint]
    · simp [planePoint]; ring
  have h2 : (Real.sqrt 3 / 2 : ℝ) • planePoint 1 0 - (1 / 2 : ℝ) • planePoint 0 (-1) =
      planePoint (Real.sqrt 3 / 2) (1 / 2) := by
    ext i; fin_cases i
    · simp [planePoint]
    · simp [planePoint]
  refine ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, fun w hw => ?_⟩,
    fun ⟨ha, hall⟩ => ⟨⟨ha, ?_⟩, ?_⟩⟩
  · rcases hw with ⟨hw1, hw0⟩
    have hwx : w.ofLp 0 = 0 := by
      have := planePoint_inner (w.ofLp 0) (w.ofLp 1) 1 0
      rw [pPt_self, hw0] at this; linarith
    have hwy : w.ofLp 1 = 1 ∨ w.ofLp 1 = -1 := by
      have : ‖w‖ ^ 2 = 1 := by rw [hw1]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [hwx] using this
    rcases hwy with hy | hy
    · have hw' : w = planePoint 0 1 := by rw [← pPt_self w, hwx, hy]
      rwa [hw', h1]
    · have hw' : w = planePoint 0 (-1) := by rw [← pPt_self w, hwx, hy]
      rwa [hw', h2]
  · have := hall (planePoint 0 1) ⟨planePoint_unit (by norm_num),
      by rw [planePoint_inner]; norm_num⟩
    rwa [h1] at this
  · have := hall (planePoint 0 (-1)) ⟨planePoint_unit (by norm_num),
      by rw [planePoint_inner]; norm_num⟩
    rwa [h2] at this

private lemma aCgRev2 {u : Space 2} (hu : ‖u‖ = 1) (t : ℝ) :
    AreCongruent 2 ((fun x => t • u + x) '' revolvedReuleaux 2 u) reuleauxTriangle := by
  rw [reuleauxTriangle_eq_revolved]
  rcases (isConstantWidthOne_revolvedReuleaux (by norm_num : 2 ≤ 2) u hu).2
    (planePoint 1 0) (planePoint_unit (by norm_num)) with ⟨e, he⟩
  refine ⟨(IsometryEquiv.vaddConst (-t • u)).trans e, ?_⟩
  rw [← he]; ext y
  simp only [Set.mem_image, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply, vadd_eq_add]
  refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ => ⟨x, hx, by rw [← hy]; congr 1; simp [neg_smul]⟩,
    fun ⟨x, hx, hy⟩ => ⟨t • u + x, ⟨x, hx, rfl⟩, by rw [← hy]; congr 1; simp [neg_smul]⟩⟩

/-- The standard planar Reuleaux triangle has constant width `1`. -/
theorem isConstantWidthOne_reuleauxTriangle : IsConstantWidthOne 2 reuleauxTriangle := by
  rw [reuleauxTriangle_eq_revolved]
  exact (isConstantWidthOne_revolvedReuleaux (by norm_num) (planePoint 1 0)
    (planePoint_unit (by norm_num))).1

/-- Every regular Reuleaux `(2 * m + 1)`-gon (`m >= 1`) in `R^2` is a convex body of constant
width `1`. -/
theorem isConstantWidthOne_reuleauxPolygon {m : ℕ} (hm : 1 ≤ m) :
    IsConstantWidthOne 2 (reuleauxPolygon m) := by
  let q : ℕ := 2 * m + 1
  have hq3 : 3 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  let α : ℝ := Real.pi / (2 * (q : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp [α]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    nlinarith [Real.pi_pos]
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hs2α : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let R : ℝ := 1 / (2 * Real.cos α)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let φ : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (q : ℝ)
  let v : ℕ → Space 2 := fun k => R • pUnit (φ k)
  have hv_mod : ∀ k : ℕ, v (k % q) = v k := fun k => by
    have hk : (k : ℝ) = ((q * (k / q) + k % q : ℕ) : ℝ) := by rw [Nat.div_add_mod]
    have hφ : φ k = φ (k % q) + (k / q : ℕ) * (2 * Real.pi) := by
      dsimp [φ]; rw [hk]; push_cast; field_simp [ne_of_gt hqpos]; ring
    dsimp [v, pUnit]; rw [hφ, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hK_eq : reuleauxPolygon m = ⋂ k : Fin q, Metric.closedBall (v k.1) 1 := by
    dsimp [reuleauxPolygon, q, R, α, v, φ, pUnit]
    simp only [pPt_smul]
  have hv_dist_sq : ∀ j k : ℕ,
      ‖v j - v k‖ ^ 2 = (Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / (q : ℝ)) / Real.cos α) ^ 2 := by
    intro j k
    have h1 : ‖v j - v k‖ ^ 2 = 2 * R ^ 2 * (1 - Real.cos (φ j - φ k)) := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hR_pos.le,
        pUnit_norm, pUnit_norm, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, pU_in]; ring
    let δ : ℝ := Real.pi * ((j : ℝ) - (k : ℝ)) / (q : ℝ)
    have h2 : φ j - φ k = 2 * δ := by dsimp [φ, δ]; ring
    have h3 : 1 - Real.cos (2 * δ) = 2 * Real.sin δ ^ 2 := by
      have := Real.cos_two_mul δ
      have := Real.sin_sq_add_cos_sq δ
      linarith
    rw [h1, h2, h3]; dsimp [R, δ]; field_simp [ne_of_gt hcα]
  have hv_le : ∀ j k : Fin q, dist (v j.1) (v k.1) ≤ 1 := by
    intro j k
    have hsin : |Real.sin (Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (q : ℝ))| ≤ Real.cos α := by
      have hd_lt : |(j.1 : ℝ) - (k.1 : ℝ)| < (q : ℝ) := by
        rw [abs_lt]
        have hj : (j.1 : ℝ) < (q : ℝ) := by exact_mod_cast j.2
        have hk : (k.1 : ℝ) < (q : ℝ) := by exact_mod_cast k.2
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      let d : ℕ := if k.1 ≤ j.1 then j.1 - k.1 else k.1 - j.1
      have hd_eq : |(j.1 : ℝ) - (k.1 : ℝ)| = (d : ℝ) := by
        dsimp [d]
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
        · push Not at h
          rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h)), neg_sub, Nat.cast_sub h.le]
      have hdq : d < q := by exact_mod_cast (hd_eq ▸ hd_lt)
      have habs : |Real.sin (Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (q : ℝ))| =
          Real.sin (Real.pi * (d : ℝ) / (q : ℝ)) := by
        have hnn : 0 ≤ Real.sin (Real.pi * (d : ℝ) / (q : ℝ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            ((div_le_iff₀ hqpos).mpr (by
              have : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdq.le
              nlinarith [Real.pi_pos]))
        have h1 : |Real.sin (Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (q : ℝ))| =
            |Real.sin (Real.pi * |(j.1 : ℝ) - (k.1 : ℝ)| / (q : ℝ))| := by
          rcases abs_cases ((j.1 : ℝ) - (k.1 : ℝ)) with ⟨he, _⟩ | ⟨he, _⟩
          · rw [he]
          · rw [he, show Real.pi * -((j.1 : ℝ) - (k.1 : ℝ)) / (q : ℝ) =
              -(Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (q : ℝ)) by ring, Real.sin_neg, abs_neg]
        rw [h1, hd_eq, abs_of_nonneg hnn]
      rw [habs]
      let t : ℕ := min d (q - d)
      have htm : t ≤ m := by dsimp [t, q] at *; omega
      have hst : Real.sin (Real.pi * (d : ℝ) / (q : ℝ)) =
          Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) := by
        by_cases hdm : d ≤ q - d
        · simp [t, hdm]
        · have hteq : t = q - d := min_eq_right (by omega)
          have hsub : Real.pi * (t : ℝ) / (q : ℝ) = Real.pi - Real.pi * (d : ℝ) / (q : ℝ) := by
            rw [hteq, Nat.cast_sub hdq.le]; field_simp [ne_of_gt hqpos]
          rw [hsub, Real.sin_pi_sub]
      have hcos_eq : Real.cos α = Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
        have : Real.pi * (m : ℝ) / (q : ℝ) = Real.pi / 2 - α := by
          dsimp [α, q]; push_cast; field_simp [ne_of_gt hqpos]; ring
        rw [this, Real.sin_pi_div_two_sub]
      rw [hst, hcos_eq]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have htm' : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm
      have hm_eq : Real.pi * (m : ℝ) / (q : ℝ) = Real.pi / 2 - α := by
        dsimp [α, q]; push_cast; field_simp [ne_of_gt hqpos]; ring
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [div_nonneg (mul_nonneg Real.pi_pos.le ht_nn) hqpos.le])
        (by linarith)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htm' Real.pi_pos.le) hqpos.le)
    rw [dist_eq_norm]
    have hsq : ‖v j.1 - v k.1‖ ^ 2 ≤ 1 := by
      rw [hv_dist_sq, div_pow, div_le_one (sq_pos_of_pos hcα), ← sq_abs,
        ← sq_abs (Real.cos α), abs_of_pos hcα]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith [norm_nonneg (v j.1 - v k.1)]
  have hv_mem : ∀ j : Fin q, v j.1 ∈ reuleauxPolygon m := fun j => by
    rw [hK_eq, Set.mem_iInter]; exact fun k => hv_le j k
  have hw_minus : ∀ k : ℕ, v (k + m) - v k = pUnit (φ k + Real.pi - α) := by
    intro k
    have hθ : φ (k + m) = φ k + Real.pi - 2 * α := by
      dsimp [φ, α, q]; push_cast; field_simp [ne_of_gt hqpos]; ring
    have hc : R * (Real.cos (φ k + Real.pi - 2 * α) - Real.cos (φ k)) =
        Real.cos (φ k + Real.pi - α) := by
      have h1 : Real.cos (φ k + Real.pi - 2 * α) = Real.cos ((φ k + Real.pi - α) - α) :=
        congrArg Real.cos (by ring1)
      have h2 : Real.cos (φ k) = Real.cos ((φ k + Real.pi - α) + α - Real.pi) :=
        congrArg Real.cos (by ring1)
      rw [h1, h2, Real.cos_sub_pi, Real.cos_sub, Real.cos_add]
      dsimp only [R]; rw [one_div_mul_eq_div, div_eq_iff (by linarith)]; ring1
    have hs : R * (Real.sin (φ k + Real.pi - 2 * α) - Real.sin (φ k)) =
        Real.sin (φ k + Real.pi - α) := by
      have h1 : Real.sin (φ k + Real.pi - 2 * α) = Real.sin ((φ k + Real.pi - α) - α) :=
        congrArg Real.sin (by ring1)
      have h2 : Real.sin (φ k) = Real.sin ((φ k + Real.pi - α) + α - Real.pi) :=
        congrArg Real.sin (by ring1)
      rw [h1, h2, Real.sin_sub_pi, Real.sin_sub, Real.sin_add]
      dsimp only [R]; rw [one_div_mul_eq_div, div_eq_iff (by linarith)]; ring1
    dsimp [v, pUnit]
    rw [hθ, pPt_smul, pPt_smul, pPt_sub, ← mul_sub, hc, ← mul_sub, hs]
  have hw_plus : ∀ k : ℕ, v (k + m + 1) - v k = pUnit (φ k + Real.pi + α) := by
    intro k
    have hθ : φ (k + m + 1) = φ k + Real.pi + 2 * α := by
      dsimp [φ, α, q]; push_cast; field_simp [ne_of_gt hqpos]; ring
    have hc : R * (Real.cos (φ k + Real.pi + 2 * α) - Real.cos (φ k)) =
        Real.cos (φ k + Real.pi + α) := by
      have h1 : Real.cos (φ k + Real.pi + 2 * α) = Real.cos ((φ k + Real.pi + α) + α) :=
        congrArg Real.cos (by ring1)
      have h2 : Real.cos (φ k) = Real.cos ((φ k + Real.pi + α) - α - Real.pi) :=
        congrArg Real.cos (by ring1)
      rw [h1, h2, Real.cos_sub_pi, Real.cos_add, Real.cos_sub]
      dsimp only [R]; rw [one_div_mul_eq_div, div_eq_iff (by linarith)]; ring1
    have hs : R * (Real.sin (φ k + Real.pi + 2 * α) - Real.sin (φ k)) =
        Real.sin (φ k + Real.pi + α) := by
      have h1 : Real.sin (φ k + Real.pi + 2 * α) = Real.sin ((φ k + Real.pi + α) + α) :=
        congrArg Real.sin (by ring1)
      have h2 : Real.sin (φ k) = Real.sin ((φ k + Real.pi + α) - α - Real.pi) :=
        congrArg Real.sin (by ring1)
      rw [h1, h2, Real.sin_sub_pi, Real.sin_add, Real.sin_sub]
      dsimp only [R]; rw [one_div_mul_eq_div, div_eq_iff (by linarith)]; ring1
    dsimp [v, pUnit]
    rw [hθ, pPt_smul, pPt_smul, pPt_sub, ← mul_sub, hc, ← mul_sub, hs]
  have hcone : ∀ (k : ℕ) {ψ : ℝ}, |ψ| ≤ α →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ a + b ∧
        pUnit (φ k + Real.pi + ψ) =
          a • (v (k + m) - v k) + b • (v (k + m + 1) - v k) := by
    intro k ψ hψ
    have hψ1 := (abs_le.mp hψ).1
    have hψ2 := (abs_le.mp hψ).2
    let a : ℝ := Real.sin (α - ψ) / Real.sin (2 * α)
    let b : ℝ := Real.sin (α + ψ) / Real.sin (2 * α)
    have ha : 0 ≤ a := div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs2α.le
    have hb : 0 ≤ b := div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs2α.le
    have hab : 1 ≤ a + b := by
      have hsum : a + b = Real.cos ψ / Real.cos α := by
        dsimp [a, b]
        rw [← add_div, Real.sin_sub, Real.sin_add,
          show (2 : ℝ) * α = 2 * α from rfl, Real.sin_two_mul]
        have hsα : Real.sin α ≠ 0 :=
          ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith))
        field_simp [hsα, ne_of_gt hcα]; ring
      rw [hsum, one_le_div hcα, ← Real.cos_abs ψ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) (by linarith) hψ
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [hw_minus, hw_plus]
    have htrig_c : a * Real.cos (φ k + Real.pi - α) + b * Real.cos (φ k + Real.pi + α) =
        Real.cos (φ k + Real.pi + ψ) := by
      let β : ℝ := φ k + Real.pi
      change a * Real.cos (β - α) + b * Real.cos (β + α) = Real.cos (β + ψ)
      dsimp [a, b]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (ne_of_gt hs2α),
        Real.sin_sub, Real.sin_add, Real.cos_sub β α, Real.cos_add β α, Real.cos_add β ψ,
        Real.sin_two_mul]
      ring
    have htrig_s : a * Real.sin (φ k + Real.pi - α) + b * Real.sin (φ k + Real.pi + α) =
        Real.sin (φ k + Real.pi + ψ) := by
      let β : ℝ := φ k + Real.pi
      change a * Real.sin (β - α) + b * Real.sin (β + α) = Real.sin (β + ψ)
      dsimp [a, b]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (ne_of_gt hs2α),
        Real.sin_sub, Real.sin_add, Real.sin_sub β α, Real.sin_add β α, Real.sin_add β ψ,
        Real.sin_two_mul]
      ring
    dsimp [pUnit]
    rw [pPt_smul, pPt_smul, pPt_add, htrig_c, htrig_s]
  have harc_width : ∀ (k : Fin q) {ψ : ℝ}, |ψ| ≤ α →
      let u := pUnit (φ k.1 + Real.pi + ψ)
      sSup ((fun x : Space 2 => inner ℝ x u) '' reuleauxPolygon m) -
        sInf ((fun x : Space 2 => inner ℝ x u) '' reuleauxPolygon m) = 1 := by
    intro k ψ hψ u
    obtain ⟨a, b, ha, hb, hab, hu_eq⟩ := hcone k.1 hψ
    have hwm1 : ‖v (k.1 + m) - v k.1‖ = 1 := by rw [hw_minus, pUnit_norm]
    have hwp1 : ‖v (k.1 + m + 1) - v k.1‖ = 1 := by rw [hw_plus, pUnit_norm]
    have hmem_km : ∀ y ∈ reuleauxPolygon m, ‖y - v (k.1 + m)‖ ≤ 1 := fun y hy => by
      rw [hK_eq, Set.mem_iInter] at hy
      have := hy ⟨(k.1 + m) % q, Nat.mod_lt _ (by omega)⟩
      rwa [Metric.mem_closedBall, dist_eq_norm, hv_mod] at this
    have hmem_kp : ∀ y ∈ reuleauxPolygon m, ‖y - v (k.1 + m + 1)‖ ≤ 1 := fun y hy => by
      rw [hK_eq, Set.mem_iInter] at hy
      have := hy ⟨(k.1 + m + 1) % q, Nat.mod_lt _ (by omega)⟩
      rwa [Metric.mem_closedBall, dist_eq_norm, hv_mod] at this
    have hp_mem : v k.1 + u ∈ reuleauxPolygon m := by
      rw [hK_eq, Set.mem_iInter]; intro j
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hjm := hmem_km (v j.1) (hv_mem j)
      have hjp := hmem_kp (v j.1) (hv_mem j)
      have hi1 : 2 * inner ℝ (v (k.1 + m) - v k.1) (v k.1 - v j.1) ≤
          -‖v k.1 - v j.1‖ ^ 2 := by
        have hsub : v j.1 - v (k.1 + m) = -(v (k.1 + m) - v k.1 + (v k.1 - v j.1)) := by abel
        have hsq : ‖v j.1 - v (k.1 + m)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v j.1 - v (k.1 + m))]
        rw [hsub, norm_neg, norm_add_sq_real, hwm1] at hsq; linarith
      have hi2 : 2 * inner ℝ (v (k.1 + m + 1) - v k.1) (v k.1 - v j.1) ≤
          -‖v k.1 - v j.1‖ ^ 2 := by
        have hsub : v j.1 - v (k.1 + m + 1) =
            -(v (k.1 + m + 1) - v k.1 + (v k.1 - v j.1)) := by abel
        have hsq : ‖v j.1 - v (k.1 + m + 1)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (v j.1 - v (k.1 + m + 1))]
        rw [hsub, norm_neg, norm_add_sq_real, hwp1] at hsq; linarith
      have hsq : ‖v k.1 + u - v j.1‖ ^ 2 ≤ 1 := by
        have hu1 : ‖u‖ = 1 := pUnit_norm _
        have hin_eq : inner ℝ u (v k.1 - v j.1) =
            a * inner ℝ (v (k.1 + m) - v k.1) (v k.1 - v j.1) +
            b * inner ℝ (v (k.1 + m + 1) - v k.1) (v k.1 - v j.1) := by
          change inner ℝ (pUnit (φ k.1 + Real.pi + ψ)) (v k.1 - v j.1) = _
          rw [hu_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real]
        rw [show v k.1 + u - v j.1 = u + (v k.1 - v j.1) by abel, norm_add_sq_real, hu1, hin_eq]
        nlinarith [sq_nonneg ‖v k.1 - v j.1‖]
      nlinarith [norm_nonneg (v k.1 + u - v j.1)]
    have hup : ∀ x ∈ reuleauxPolygon m, inner ℝ x u ≤ inner ℝ (v k.1) u + 1 := fun x hx => by
      rw [hK_eq, Set.mem_iInter] at hx
      have hxk : ‖x - v k.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx k
      have hcs : inner ℝ (x - v k.1) u ≤ 1 := by
        have := real_inner_le_norm (x - v k.1) u
        rw [show ‖u‖ = 1 from pUnit_norm _, mul_one] at this; linarith
      rw [inner_sub_left] at hcs; linarith
    have hdn : ∀ y ∈ reuleauxPolygon m, inner ℝ (v k.1) u ≤ inner ℝ y u := fun y hy => by
      have hym := hmem_km y hy
      have hyp := hmem_kp y hy
      have hi1 : 0 ≤ inner ℝ (y - v k.1) (v (k.1 + m) - v k.1) := by
        have hsub : y - v (k.1 + m) = (y - v k.1) - (v (k.1 + m) - v k.1) := by abel
        have hsq : ‖y - v (k.1 + m)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - v (k.1 + m))]
        rw [hsub, norm_sub_sq_real, hwm1] at hsq
        nlinarith [sq_nonneg ‖y - v k.1‖]
      have hi2 : 0 ≤ inner ℝ (y - v k.1) (v (k.1 + m + 1) - v k.1) := by
        have hsub : y - v (k.1 + m + 1) = (y - v k.1) - (v (k.1 + m + 1) - v k.1) := by abel
        have hsq : ‖y - v (k.1 + m + 1)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (y - v (k.1 + m + 1))]
        rw [hsub, norm_sub_sq_real, hwp1] at hsq
        nlinarith [sq_nonneg ‖y - v k.1‖]
      have hge : 0 ≤ inner ℝ (y - v k.1) u := by
        have hin_eq : inner ℝ (y - v k.1) u =
            a * inner ℝ (y - v k.1) (v (k.1 + m) - v k.1) +
            b * inner ℝ (y - v k.1) (v (k.1 + m + 1) - v k.1) := by
          change inner ℝ (y - v k.1) (pUnit (φ k.1 + Real.pi + ψ)) = _
          rw [hu_eq, inner_add_right, inner_smul_right, inner_smul_right]
        rw [hin_eq]; nlinarith
      rw [inner_sub_left] at hge; linarith
    have huu : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖u‖ = 1 from pUnit_norm _, one_pow]
    have hsup : sSup ((fun x : Space 2 => inner ℝ x u) '' reuleauxPolygon m) =
        inner ℝ (v k.1) u + 1 := by
      let S : Set ℝ := (fun x : Space 2 => inner ℝ x u) '' reuleauxPolygon m
      have hneS : S.Nonempty := ⟨inner ℝ (v k.1) u, v k.1, hv_mem k, rfl⟩
      have hubS : ∀ z ∈ S, z ≤ inner ℝ (v k.1) u + 1 := by rintro _ ⟨x, hx, rfl⟩; exact hup x hx
      have hmemS : inner ℝ (v k.1) u + 1 ∈ S :=
        ⟨v k.1 + u, hp_mem, by dsimp only; rw [inner_add_left, huu]⟩
      exact le_antisymm (csSup_le hneS hubS) (le_csSup ⟨inner ℝ (v k.1) u + 1, hubS⟩ hmemS)
    have hinf : sInf ((fun x : Space 2 => inner ℝ x u) '' reuleauxPolygon m) =
        inner ℝ (v k.1) u := by
      let S : Set ℝ := (fun x : Space 2 => inner ℝ x u) '' reuleauxPolygon m
      have hneS : S.Nonempty := ⟨inner ℝ (v k.1) u, v k.1, hv_mem k, rfl⟩
      have hlbS : ∀ z ∈ S, inner ℝ (v k.1) u ≤ z := by rintro _ ⟨y, hy, rfl⟩; exact hdn y hy
      have hmemS : inner ℝ (v k.1) u ∈ S := ⟨v k.1, hv_mem k, rfl⟩
      exact le_antisymm (csInf_le ⟨inner ℝ (v k.1) u, hlbS⟩ hmemS) (le_csInf hneS hlbS)
    rw [hsup, hinf, add_sub_cancel_left]
  have hne : (reuleauxPolygon m).Nonempty := ⟨v 0, hv_mem ⟨0, by omega⟩⟩
  have hcp : IsCompact (reuleauxPolygon m) := by
    rw [hK_eq]
    have hcl : IsClosed (⋂ k : Fin q, Metric.closedBall (v k.1) 1) :=
      isClosed_iInter fun k => Metric.isClosed_closedBall
    have hsub0 : (⋂ k : Fin q, Metric.closedBall (v k.1) 1) ⊆ Metric.closedBall (v 0) 1 :=
      fun x hx => Set.mem_iInter.mp hx ⟨0, by omega⟩
    exact (isCompact_closedBall (v 0) 1).of_isClosed_subset hcl hsub0
  have hcv : Convex ℝ (reuleauxPolygon m) := by
    rw [hK_eq]; exact convex_iInter fun k => convex_closedBall (v k.1) 1
  rw [isConstantWidthOne_iff_support]
  refine ⟨hne, hcp, hcv, fun u hu => ?_⟩
  have hunz : u ≠ 0 := by intro h; simp [h] at hu
  let θ : ℝ := polarAngle u
  have hu_eq : u = pUnit θ := by
    have := (polarAngle_spec hunz).2.2; simpa [hu, θ] using this
  let s : ℤ := ⌊θ / (2 * α) + 1 / 2⌋
  have hs_diff : |θ - (s : ℝ) * (2 * α)| ≤ α := by
    have h1 : (s : ℝ) ≤ θ / (2 * α) + 1 / 2 := Int.floor_le _
    have h2 : θ / (2 * α) + 1 / 2 < (s : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    have h1' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * α by linarith)
    have h2' := mul_le_mul_of_nonneg_right h2.le (show 0 ≤ 2 * α by linarith)
    rw [add_mul, div_mul_cancel₀ _ (by linarith)] at h1' h2'
    constructor <;> linarith
  let t : ℤ := if Even (s - (q : ℤ)) then s - (q : ℤ) else s
  have ht_even : Even t := by
    dsimp [t]
    split_ifs with he
    · exact he
    · have hqodd : Odd (q : ℤ) := ⟨m, by push_cast [q]; ring⟩
      rcases Int.even_or_odd s with hs | hs
      · exact hs
      · exact absurd (hs.sub_odd hqodd) he
  rcases ht_even with ⟨r, hr⟩
  have htr : t = 2 * r := by omega
  let k : Fin q := ⟨(r % (q : ℤ)).toNat, by
    have h1 : r % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos r (by omega)
    have h2 : 0 ≤ r % (q : ℤ) := Int.emod_nonneg r (by omega)
    omega⟩
  have hk_cast : (k.1 : ℤ) = r % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r (by omega))
  let d : ℤ := r / (q : ℤ)
  have hr_eq : (r : ℝ) = (q : ℝ) * (d : ℝ) + (k.1 : ℝ) := by
    have : r = (q : ℤ) * d + (k.1 : ℤ) := by rw [hk_cast]; exact (Int.mul_ediv_add_emod r q).symm
    exact_mod_cast this
  have h2α : (2 : ℝ) * α = Real.pi / (q : ℝ) := by dsimp [α]; ring
  by_cases he : Even (s - (q : ℤ))
  · have hs_eq : (s : ℝ) = 2 * (r : ℝ) + (q : ℝ) := by
      have : s - (q : ℤ) = 2 * r := by simpa [t, he] using htr
      have : s = 2 * r + (q : ℤ) := by omega
      exact_mod_cast this
    let ψ : ℝ := θ - (s : ℝ) * (2 * α)
    have hθ_eq : θ = (φ k.1 + Real.pi + ψ) + (d : ℝ) * (2 * Real.pi) := by
      dsimp [ψ, φ]; rw [h2α, hs_eq, hr_eq]; field_simp [ne_of_gt hqpos]; ring
    have hu2 : u = pUnit (φ k.1 + Real.pi + ψ) := by
      rw [hu_eq, hθ_eq]; dsimp [pUnit]
      rw [show (d : ℝ) * (2 * Real.pi) = (d : ℤ) * (2 * Real.pi) from rfl,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [hu2]; exact harc_width k hs_diff
  · have hs_eq : (s : ℝ) = 2 * (r : ℝ) := by
      have : s = 2 * r := by simpa [t, he] using htr
      exact_mod_cast this
    let ψ : ℝ := θ - (s : ℝ) * (2 * α)
    have hθ_eq : θ + Real.pi = (φ k.1 + Real.pi + ψ) + (d : ℝ) * (2 * Real.pi) := by
      dsimp [ψ, φ]; rw [h2α, hs_eq, hr_eq]; field_simp [ne_of_gt hqpos]; ring
    have hnu : -u = pUnit (φ k.1 + Real.pi + ψ) := by
      have : pUnit (θ + Real.pi) = -pUnit θ := by
        dsimp [pUnit]; rw [Real.cos_add_pi, Real.sin_add_pi]
        ext i; fin_cases i <;> simp [planePoint]
      rw [hu_eq, ← this, hθ_eq]; dsimp [pUnit]
      rw [show (d : ℝ) * (2 * Real.pi) = (d : ℤ) * (2 * Real.pi) from rfl,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hw : sFun (reuleauxPolygon m) (-u) - infFun (reuleauxPolygon m) (-u) = 1 := by
      rw [hnu]; exact harc_width k hs_diff
    change sFun (reuleauxPolygon m) u - infFun (reuleauxPolygon m) u = 1
    have h1 := infFun_eq_neg_suppFun_neg hne hcp u
    have h2 : infFun (reuleauxPolygon m) (-u) = -sFun (reuleauxPolygon m) u := by
      simpa using infFun_eq_neg_suppFun_neg hne hcp (-u)
    linarith

private lemma hepSep :
    Pairwise fun j k : Fin 7 =>
      inner ℝ (pUnit (2 * Real.pi * (j.1 : ℝ) / 7))
        (pUnit (2 * Real.pi * (k.1 : ℝ) / 7)) < 6236 / 10000 := by
  have hpi_lo : (392699 / 125000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hc27 : Real.cos (2 * Real.pi / 7) < 6236 / 10000 := by
    have harg : (8975 : ℝ) / 10000 < 2 * Real.pi / 7 := by linarith
    have hle : Real.cos (2 * Real.pi / 7) ≤ Real.cos (8975 / 10000) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) harg.le
    have hub := (cos_sin_taylor (by norm_num : (0 : ℝ) ≤ 8975 / 10000)).2.1
    have hub2 := (cos_sin_taylor (by norm_num : (0 : ℝ) ≤ 8975 / 10000)).1
    have hub3 := (cos_sin_taylor (by norm_num : (0 : ℝ) ≤ 8975 / 10000)).2.2.2
    linarith
  have hlt : ∀ j k : Fin 7, k < j →
      Real.cos (2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / 7) ≤ Real.cos (2 * Real.pi / 7) := by
    intro j k hkj
    let d : ℕ := j.1 - k.1
    have hd1 : 1 ≤ d := by have : k.1 < j.1 := hkj; omega
    have hd6 : d ≤ 6 := by have := j.2; omega
    have hdeq : (j.1 : ℝ) - (k.1 : ℝ) = (d : ℝ) := (Nat.cast_sub (le_of_lt hkj)).symm
    rw [hdeq]
    by_cases hd3 : d ≤ 3
    · have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h3 : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · have h1 : (1 : ℝ) ≤ ((7 - d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 7 - d by omega)
      have h3 : ((7 - d : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show 7 - d ≤ 3 by omega)
      have heq : 2 * Real.pi * (d : ℝ) / 7 =
          2 * Real.pi - 2 * Real.pi * ((7 - d : ℕ) : ℝ) / 7 := by
        rw [Nat.cast_sub (by omega : d ≤ 7)]; push_cast; ring
      rw [heq, Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  intro j k hjk
  rw [pU_in, show 2 * Real.pi * (j.1 : ℝ) / 7 - 2 * Real.pi * (k.1 : ℝ) / 7 =
    2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / 7 by ring]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [← Real.cos_neg, show -(2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / 7) =
      2 * Real.pi * ((k.1 : ℝ) - (j.1 : ℝ)) / 7 by ring]
    exact lt_of_le_of_lt (hlt k j h) hc27
  · exact lt_of_le_of_lt (hlt j k h) hc27

/-- Symmetric `8`-body configuration for the regular Reuleaux heptagon `reuleauxPolygon 3`:
one central disk `closedBall 0 (1 / 2)` together with `7` congruent radially placed Reuleaux
triangles whose apices touch the `7` vertices of `reuleauxPolygon 3`, all strictly pairwise
disjoint. -/
theorem reuleauxHeptagon_eight_disjointTouching :
    ∃ Fs : Fin 8 → Set (Space 2),
      IsDisjointTouching 2 8 (reuleauxPolygon 3) Fs ∧
        Fs 7 = Metric.closedBall 0 (1 / 2) ∧
        ∀ k : Fin 7, AreCongruent 2 (Fs k.castSucc) reuleauxTriangle := by
  let R : ℝ := 1 / (2 * Real.cos (Real.pi / 14))
  have hpi_lo : (392699 / 125000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hc_pos : 0 < Real.cos (Real.pi / 14) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc_lt1 : Real.cos (Real.pi / 14) < 9750 / 10000 := by
    have h1 : (2243 : ℝ) / 10000 < Real.pi / 14 := by linarith
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h1.le
    have h3 := (cos_sin_taylor (by norm_num : (0 : ℝ) ≤ 2243 / 10000)).2.1
    have h4 := (cos_sin_taylor (by norm_num : (0 : ℝ) ≤ 2243 / 10000)).2.2.2
    linarith
  have hR_gt : (1 / 2 : ℝ) < R := by
    dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  let u : Fin 7 → Space 2 := fun k => pUnit (2 * Real.pi * (k.1 : ℝ) / 7)
  have hu1 : ∀ k, ‖u k‖ = 1 := fun k => pUnit_norm _
  let Fs : Fin 8 → Set (Space 2) := fun i =>
    if hi : i.1 < 7 then
      (fun x => R • u ⟨i.1, hi⟩ + x) '' revolvedReuleaux 2 (u ⟨i.1, hi⟩)
    else Metric.closedBall 0 (1 / 2)
  have hd2 : 2 ≤ (2 : ℕ) := le_rfl
  have h0_reul : ∀ k : Fin 7, (0 : Space 2) ∈ revolvedReuleaux 2 (u k) := fun k => by
    rw [mRR hd2 (hu1 k)]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp; nlinarith
  have hcw : ∀ i : Fin 8, IsConstantWidthOne 2 (Fs i) := fun i => by
    dsimp only [Fs]; split_ifs with hi
    · exact cwTr
        (isConstantWidthOne_revolvedReuleaux hd2 _ (hu1 ⟨i.1, hi⟩)).1 _
    · exact isConstantWidthOne_closedBall 0
  let sb : ℝ := 4338 / 10000
  let cb : ℝ := Real.sqrt (1 - sb ^ 2)
  have hcb_gt : (9010 : ℝ) / 10000 < cb := by
    dsimp [cb, sb]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9010 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdisj_outer : ∀ j k : Fin 7, j ≠ k →
      Disjoint ((fun x => R • u j + x) '' revolvedReuleaux 2 (u j))
        ((fun x => R • u k + x) '' revolvedReuleaux 2 (u k)) := by
    intro j k hjk
    have hsb_eq : sb = 4338 / 10000 := rfl
    have hsc : sb ^ 2 + cb ^ 2 = 1 := by
      have h0 : (0 : ℝ) ≤ 1 - sb ^ 2 := by rw [hsb_eq]; norm_num
      have h1 : cb ^ 2 = 1 - sb ^ 2 := Real.sq_sqrt h0
      linarith
    have hm : 1 < (R + Real.sqrt 3 / 2) * sb + (1 / 2) * cb := by rw [hsb_eq]; nlinarith
    exact rRlDisj hd2 (hu1 j) (hu1 k)
      (lt_trans (hepSep hjk) (by rw [hsb_eq]; norm_num)) rfl
      (by rw [hsb_eq]; norm_num) (by linarith) hsc hm hm (by linarith) (by linarith)
  have hdisj_ball : ∀ k : Fin 7,
      Disjoint ((fun x => R • u k + x) '' revolvedReuleaux 2 (u k))
        (Metric.closedBall 0 (1 / 2)) := by
    intro k; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    have hyn : ‖R • u k + x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using hy
    have hxu : 0 ≤ inner ℝ x (u k) := by
      obtain ⟨_, h2⟩ := (mRR hd2 (hu1 k) x).mp hx
      by_contra hlt; push Not at hlt
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have ha : 3 / 4 < (inner ℝ x (u k) - Real.sqrt 3 / 2) ^ 2 := by
        have hsq := sq_lt_sq' (by linarith)
          (show Real.sqrt 3 / 2 < Real.sqrt 3 / 2 - inner ℝ x (u k) by linarith)
        rw [div_pow, hs3] at hsq; linarith
      nlinarith [norm_nonneg (x - inner ℝ x (u k) • u k),
        sq_nonneg ‖x - inner ℝ x (u k) • u k‖]
    have hge : R ≤ inner ℝ (R • u k + x) (u k) := by
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu1 k]; simp; linarith
    have hle : inner ℝ (R • u k + x) (u k) ≤ ‖R • u k + x‖ := by
      simpa [hu1 k] using real_inner_le_norm (R • u k + x) (u k)
    linarith
  have hdisj : Pairwise (fun i j => Disjoint (Fs i) (Fs j)) := by
    intro i j hij; dsimp only [Fs]
    split_ifs with hi hj hj
    · exact hdisj_outer ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
    · exact hdisj_ball ⟨i.1, hi⟩
    · exact (hdisj_ball ⟨j.1, hj⟩).symm
    · exact absurd (Fin.ext (by have := i.2; have := j.2; omega : i.1 = j.1)) hij
  have h0_mem : (0 : Space 2) ∈ reuleauxPolygon 3 := by
    simp only [reuleauxPolygon, Set.mem_iInter, Metric.mem_closedBall, dist_zero_left]
    intro k
    have hReq : (1 : ℝ) / (2 * Real.cos (Real.pi / (2 * ((2 * 3 + 1 : ℕ) : ℝ)))) = R := by
      dsimp [R]; norm_num
    rw [hReq]
    have hsq : ‖planePoint (R * Real.cos (2 * Real.pi * (k.1 : ℝ) / ((2 * 3 + 1 : ℕ) : ℝ)))
        (R * Real.sin (2 * Real.pi * (k.1 : ℝ) / ((2 * 3 + 1 : ℕ) : ℝ)))‖ ^ 2 = R ^ 2 := by
      rw [← pPt_smul, norm_smul, mul_pow, show ‖planePoint _ _‖ = 1 from
        planePoint_unit (Real.cos_sq_add_sin_sq _)]; simp
    have hR1 : R ≤ 1 := by
      dsimp [R]; rw [div_le_one (by positivity)]
      have h1 : Real.pi / 14 < (2245 : ℝ) / 10000 := by linarith
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1.le
      have h3 := (cos_sin_taylor (by norm_num : (0 : ℝ) ≤ 2245 / 10000)).1
      linarith
    nlinarith [norm_nonneg (planePoint
      (R * Real.cos (2 * Real.pi * (k.1 : ℝ) / ((2 * 3 + 1 : ℕ) : ℝ)))
      (R * Real.sin (2 * Real.pi * (k.1 : ℝ) / ((2 * 3 + 1 : ℕ) : ℝ))))]
  have hv_mem : ∀ k : Fin 7, R • u k ∈ reuleauxPolygon 3 := by
    intro k
    simp only [reuleauxPolygon, Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm]
    intro j
    have hReq : (1 : ℝ) / (2 * Real.cos (Real.pi / (2 * ((2 * 3 + 1 : ℕ) : ℝ)))) = R := by
      dsimp [R]; norm_num
    rw [hReq, show ((2 * 3 + 1 : ℕ) : ℝ) = 7 by norm_num, ← pPt_smul]
    change ‖R • u k - R • u j‖ ≤ 1
    have hsq : ‖R • u k - R • u j‖ ^ 2 ≤ 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R),
        hu1 k, hu1 j, inner_smul_left, inner_smul_right, RCLike.conj_to_real, pU_in]
      have hcos_ge : -Real.cos (Real.pi / 7) ≤
          Real.cos (2 * Real.pi * (k.1 : ℝ) / 7 - 2 * Real.pi * (j.1 : ℝ) / 7) := by
        let d : ℕ := if j.1 ≤ k.1 then k.1 - j.1 else j.1 - k.1
        have hd6 : d ≤ 6 := by
          have := k.2; have := j.2; dsimp only [d]; split_ifs <;> omega
        let t : ℕ := min d (7 - d)
        have ht3 : t ≤ 3 := by dsimp [t]; omega
        have hceq : Real.cos (2 * Real.pi * (k.1 : ℝ) / 7 - 2 * Real.pi * (j.1 : ℝ) / 7) =
            Real.cos (2 * Real.pi * (t : ℝ) / 7) := by
          have h1 : Real.cos (2 * Real.pi * (k.1 : ℝ) / 7 - 2 * Real.pi * (j.1 : ℝ) / 7) =
              Real.cos (2 * Real.pi * (d : ℝ) / 7) := by
            dsimp [d]; split_ifs with h
            · rw [Nat.cast_sub h]; congr 1; ring
            · push Not at h
              rw [← Real.cos_neg, Nat.cast_sub h.le]; congr 1; ring
          rw [h1]
          by_cases hd3 : d ≤ 7 - d
          · simp [t, hd3]
          · have hteq : t = 7 - d := min_eq_right (by omega)
            rw [hteq, Nat.cast_sub (by omega : d ≤ 7),
              show 2 * Real.pi * (((7 : ℕ) : ℝ) - (d : ℝ)) / 7 =
                2 * Real.pi - 2 * Real.pi * (d : ℝ) / 7 by push_cast; ring,
              Real.cos_two_pi_sub]
        have hneg : -Real.cos (Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          rw [show (6 : ℝ) * Real.pi / 7 = Real.pi - Real.pi / 7 by ring, Real.cos_pi_sub]
        rw [hceq, hneg]
        have ht3' : (t : ℝ) ≤ 3 := by exact_mod_cast ht3
        have ht0' : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) (by nlinarith)
      have hdup : 1 + Real.cos (Real.pi / 7) = 2 * Real.cos (Real.pi / 14) ^ 2 := by
        have := Real.cos_two_mul (Real.pi / 14)
        rw [show 2 * (Real.pi / 14) = Real.pi / 7 by ring] at this; linarith
      have h1 : 2 * R ^ 2 * (1 - Real.cos (2 * Real.pi * (k.1 : ℝ) / 7 -
          2 * Real.pi * (j.1 : ℝ) / 7)) ≤ 2 * R ^ 2 * (1 + Real.cos (Real.pi / 7)) := by
        nlinarith [sq_nonneg R]
      have h2 : 2 * R ^ 2 * (1 + Real.cos (Real.pi / 7)) = 1 := by
        rw [hdup]; dsimp [R]; field_simp [ne_of_gt hc_pos]
      linarith
    nlinarith [norm_nonneg (R • u k - R • u j)]
  have hmeet : ∀ i : Fin 8, (Fs i ∩ reuleauxPolygon 3).Nonempty := fun i => by
    dsimp only [Fs]; split_ifs with hi
    · exact ⟨R • u ⟨i.1, hi⟩, ⟨0, h0_reul ⟨i.1, hi⟩, by simp⟩, hv_mem ⟨i.1, hi⟩⟩
    · exact ⟨0, by simp [Metric.mem_closedBall], h0_mem⟩
  refine ⟨Fs, ⟨hcw, hdisj, hmeet⟩, dif_neg (by norm_num), fun k => ?_⟩
  have hk : (Fs k.castSucc) = (fun x => R • u k + x) '' revolvedReuleaux 2 (u k) := dif_pos k.2
  rw [hk]; exact aCgRev2 (hu1 k) R

/-- Universal strict planar exterior lower bound: every planar body `F` of constant width `1`
admits `7` strictly pairwise disjoint congruent Reuleaux triangles touching `F` externally. -/
theorem universal_seven_strictExterior_reuleaux (F : Set (Space 2))
    (hF : IsConstantWidthOne 2 F) :
    ∃ Fs : Fin 7 → Set (Space 2),
      IsStrictExteriorTouching 2 7 F Fs ∧ ∀ i, AreCongruent 2 (Fs i) reuleauxTriangle := by
  obtain ⟨c, r_in, hrin_ge, _, hball_in, _⟩ := constantWidthOne_inradius_ge (by norm_num) F hF
  let r₀ : ℝ := 1 - jungRadius 2
  have hball : Metric.closedBall c r₀ ⊆ F :=
    (Metric.closedBall_subset_closedBall hrin_ge).trans hball_in
  have hj2_eq : jungRadius 2 = 1 / Real.sqrt 3 := by
    unfold jungRadius
    rw [show ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) + 1)) = 1 / 3 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hr₀_eq : r₀ = 1 - 1 / Real.sqrt 3 := by dsimp [r₀]; rw [hj2_eq]
  have hs3_lo : (17320 : ℝ) / 10000 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_hi : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17321 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr₀_lo : (4226 : ℝ) / 10000 < r₀ := by
    rw [hr₀_eq]
    have : (1 : ℝ) / Real.sqrt 3 < 10000 / 17320 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let F' : Set (Space 2) := (fun x => -c + x) '' F
  have hF'cp : IsCompact F' := hF.2.1.image (continuous_const.add continuous_id)
  let u : Fin 7 → Space 2 := fun k => pUnit (2 * Real.pi * (k.1 : ℝ) / 7)
  have hu1 : ∀ k, ‖u k‖ = 1 := fun k => pUnit_norm _
  have hd2 : 2 ≤ (2 : ℕ) := le_rfl
  have hslide : ∀ k : Fin 7, ∃ t : ℝ, r₀ ≤ t ∧
      (((fun x => t • u k + x) '' revolvedReuleaux 2 (u k)) ∩ F').Nonempty ∧
      Disjoint (interior ((fun x => t • u k + x) '' revolvedReuleaux 2 (u k))) (interior F') := by
    intro k
    have h0 : (0 : Space 2) ∈ revolvedReuleaux 2 (u k) := by
      rw [mRR hd2 (hu1 k)]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp; nlinarith
    have hcpK := (isConstantWidthOne_revolvedReuleaux hd2 (u k) (hu1 k)).1.2.1
    refine radSlE hF'cp hcpK (hu1 k) ⟨r₀ • u k, ⟨0, h0, by simp⟩, ?_⟩
    refine ⟨c + r₀ • u k, hball ?_, neg_add_cancel_left c (r₀ • u k)⟩
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, hu1 k, abs_of_pos (by linarith : 0 < r₀)]
  choose t ht_ge ht_meet ht_ext using hslide
  let sb : ℝ := 4338 / 10000
  let cb : ℝ := Real.sqrt (1 - sb ^ 2)
  have hcb_gt : (9010 : ℝ) / 10000 < cb := by
    dsimp [cb, sb]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9010 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let Fs : Fin 7 → Set (Space 2) := fun k =>
    (fun x => (c + t k • u k) + x) '' revolvedReuleaux 2 (u k)
  have hshift_eq : ∀ k : Fin 7,
      Fs k = (fun y => c + y) '' ((fun x => t k • u k + x) '' revolvedReuleaux 2 (u k)) := by
    intro k; ext z; simp only [Fs, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨t k • u k + x, ⟨x, hx, rfl⟩, (add_assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, add_assoc _ _ _⟩
  refine ⟨Fs, ⟨⟨fun k => cwTr
      (isConstantWidthOne_revolvedReuleaux hd2 (u k) (hu1 k)).1 _,
    fun j k hjk => ?_, fun k => ?_⟩, fun k => ?_⟩, fun k => ?_⟩
  · have hsb_eq : sb = 4338 / 10000 := rfl
    have hsc : sb ^ 2 + cb ^ 2 = 1 := by
      have h0 : (0 : ℝ) ≤ 1 - sb ^ 2 := by rw [hsb_eq]; norm_num
      have h1 : cb ^ 2 = 1 - sb ^ 2 := Real.sq_sqrt h0
      linarith
    have htj := ht_ge j; have htk := ht_ge k
    have hmj : 1 < (t j + Real.sqrt 3 / 2) * sb + (1 / 2) * cb := by rw [hsb_eq]; nlinarith
    have hmk : 1 < (t k + Real.sqrt 3 / 2) * sb + (1 / 2) * cb := by rw [hsb_eq]; nlinarith
    have hd' : Disjoint ((fun x => t j • u j + x) '' revolvedReuleaux 2 (u j))
        ((fun x => t k • u k + x) '' revolvedReuleaux 2 (u k)) :=
      rRlDisj hd2 (hu1 j) (hu1 k)
        (lt_trans (hepSep hjk) (by rw [hsb_eq]; norm_num)) rfl
        (by rw [hsb_eq]; norm_num) (by linarith) hsc hmj hmk (by linarith) (by linarith)
    change Disjoint (Fs j) (Fs k); rw [hshift_eq j, hshift_eq k]
    exact Set.disjoint_image_of_injective (fun a b h => add_left_cancel h) hd'
  · rcases ht_meet k with ⟨y, hy1, ⟨z, hzF, hyz⟩⟩
    rw [← hyz] at hy1
    exact ⟨z, by rw [hshift_eq k]; exact ⟨-c + z, hy1, add_neg_cancel_left c z⟩, hzF⟩
  · let he : Homeomorph (Space 2) (Space 2) := Homeomorph.addLeft c
    have hcoe : (he : Space 2 → Space 2) = fun y => c + y := rfl
    have hF_eq : F = he '' F' := by
      rw [hcoe]; ext z; simp only [F', Set.mem_image]
      refine ⟨fun hz => ⟨-c + z, ⟨z, hz, rfl⟩, add_neg_cancel_left c z⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, hwz⟩ => by rwa [← hwz, add_neg_cancel_left]⟩
    have h1 : Fs k = he '' ((fun x => t k • u k + x) '' revolvedReuleaux 2 (u k)) := by
      rw [hcoe]; exact hshift_eq k
    rw [h1, hF_eq, ← he.image_interior, ← he.image_interior]
    exact Set.disjoint_image_of_injective he.injective (ht_ext k)
  · rcases aCgRev2 (hu1 k) (t k) with ⟨e, he⟩
    refine ⟨(IsometryEquiv.vaddConst (-c)).trans e, ?_⟩
    rw [hshift_eq k, ← he]; ext y
    simp only [Set.mem_image, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    refine ⟨fun ⟨_, ⟨w, hw, rfl⟩, hwy⟩ => ⟨w, hw, by rw [← hwy, add_neg_cancel_comm]⟩,
      fun ⟨w, hw, hwy⟩ => ⟨c + w, ⟨w, hw, rfl⟩, by rw [← hwy, add_neg_cancel_comm]⟩⟩

private lemma arccos_anti_le {x y : ℝ} (hx : -1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.arccos y ≤ Real.arccos x := by
  by_contra hlt; push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi y) hlt
  rw [Real.cos_arccos hx (le_trans hxy hy), Real.cos_arccos (le_trans hx hxy) hy] at this
  linarith

private lemma arccos_anti_lt {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    Real.arccos y < Real.arccos x := by
  by_contra hle; push Not at hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi y) hle
  rw [Real.cos_arccos hx (le_trans hxy.le hy), Real.cos_arccos (le_trans hx hxy.le) hy] at this
  linarith

private lemma disk_angle_ge_pi_div_three {u v : Space 2} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (hd : 1 ≤ ‖u - v‖) :
    Real.pi / 3 ≤ vAng u v := by
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hsq : 1 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
    have : 1 ≤ ‖u - v‖ ^ 2 := by nlinarith [norm_nonneg (u - v)]
    rw [norm_sub_sq_real] at this; linarith
  have hab : ‖u‖ ^ 2 + ‖v‖ ^ 2 - 1 ≤ ‖u‖ * ‖v‖ := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hup.le (sub_nonpos.mpr h),
        (sq_le_one_iff₀ hvp.le).mpr hv1]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hvp.le (sub_nonpos.mpr h),
        (sq_le_one_iff₀ hup.le).mpr hu1]
  have hdiv : inner ℝ u v / (‖u‖ * ‖v‖) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos hup hvp) (by norm_num)]; linarith
  have hac : Real.pi / 3 = Real.arccos (1 / 2) := by
    rw [← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [vAng, hac]
  exact arccos_anti_le (by
    rw [le_div_iff₀ (mul_pos hup hvp)]
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm u v)
    linarith [mul_pos hup hvp]) hdiv (by norm_num)

private lemma disk_angle_gt_pi_div_three {u v : Space 2} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (hd : 1 < ‖u - v‖) :
    Real.pi / 3 < vAng u v := by
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hsq : 1 < ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
    have : 1 < ‖u - v‖ ^ 2 := by nlinarith [norm_nonneg (u - v)]
    rw [norm_sub_sq_real] at this; linarith
  have hab : ‖u‖ ^ 2 + ‖v‖ ^ 2 - 1 ≤ ‖u‖ * ‖v‖ := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hup.le (sub_nonpos.mpr h),
        (sq_le_one_iff₀ hvp.le).mpr hv1]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hvp.le (sub_nonpos.mpr h),
        (sq_le_one_iff₀ hup.le).mpr hu1]
  have hdiv : inner ℝ u v / (‖u‖ * ‖v‖) < 1 / 2 := by
    rw [div_lt_div_iff₀ (mul_pos hup hvp) (by norm_num)]; linarith
  have hac : Real.pi / 3 = Real.arccos (1 / 2) := by
    rw [← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [vAng, hac]
  exact arccos_anti_lt (by
    rw [le_div_iff₀ (mul_pos hup hvp)]
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm u v)
    linarith [mul_pos hup hvp]) hdiv (by norm_num)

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
  have hmeet_norm : ∀ c : Space 2,
      (Metric.closedBall c (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty → ‖c‖ ≤ 1 := by
    intro c ⟨y, hy1, hy2⟩
    have h1 : ‖y - c‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy1
    have h2 : ‖y‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using hy2
    have h3 : ‖c‖ ≤ ‖y‖ + ‖y - c‖ := by
      have := norm_sub_le y (y - c); simpa using this
    linarith
  have hunit_meet : ∀ c : Space 2, ‖c‖ = 1 →
      (Metric.closedBall c (1 / 2) ∩ Metric.closedBall 0 (1 / 2)).Nonempty := fun c hc =>
    ⟨(1 / 2 : ℝ) • c,
      by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show (1 / 2 : ℝ) • c - c = (-1 / 2 : ℝ) • c from by ext j; simp; ring, norm_smul, hc]
        norm_num,
      by simp [Metric.mem_closedBall, norm_smul, hc]⟩
  have hdisj_of_gt : ∀ a b : Space 2, 1 < ‖a - b‖ →
      Disjoint (Metric.closedBall a (1 / 2)) (Metric.closedBall b (1 / 2)) := fun a b h => by
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    have h1 : dist x a ≤ 1 / 2 := Metric.mem_closedBall.mp hxa
    have h2 : dist x b ≤ 1 / 2 := Metric.mem_closedBall.mp hxb
    have h3 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    rw [dist_comm a x, dist_eq_norm] at h3; linarith
  have hgt_of_disj : ∀ a b : Space 2,
      Disjoint (Metric.closedBall a (1 / 2)) (Metric.closedBall b (1 / 2)) → 1 < ‖a - b‖ := by
    intro a b hd; by_contra hle; push Not at hle
    have hm1 : (1 / 2 : ℝ) • (a + b) ∈ Metric.closedBall a (1 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show (1 / 2 : ℝ) • (a + b) - a = (-1 / 2 : ℝ) • (a - b) from by ext j; simp; ring,
        norm_smul, Real.norm_eq_abs]; norm_num; linarith
    have hm2 : (1 / 2 : ℝ) • (a + b) ∈ Metric.closedBall b (1 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show (1 / 2 : ℝ) • (a + b) - b = (1 / 2 : ℝ) • (a - b) from by ext j; simp; ring,
        norm_smul, Real.norm_eq_abs]; norm_num; linarith
    exact Set.disjoint_left.mp hd hm1 hm2
  have hidisj_iff : ∀ a b : Space 2,
      Disjoint (interior (Metric.closedBall a (1 / 2)))
        (interior (Metric.closedBall b (1 / 2))) ↔ 1 ≤ ‖a - b‖ := fun a b => by
    rw [interior_closedBall a (by norm_num), interior_closedBall b (by norm_num)]
    refine ⟨fun hd => ?_, fun h => Set.disjoint_left.mpr fun x hxa hxb => ?_⟩
    · by_contra hlt; push Not at hlt
      have hm1 : (1 / 2 : ℝ) • (a + b) ∈ Metric.ball a (1 / 2) := by
        rw [Metric.mem_ball, dist_eq_norm,
          show (1 / 2 : ℝ) • (a + b) - a = (-1 / 2 : ℝ) • (a - b) from by ext j; simp; ring,
          norm_smul, Real.norm_eq_abs]; norm_num; linarith
      have hm2 : (1 / 2 : ℝ) • (a + b) ∈ Metric.ball b (1 / 2) := by
        rw [Metric.mem_ball, dist_eq_norm,
          show (1 / 2 : ℝ) • (a + b) - b = (1 / 2 : ℝ) • (a - b) from by ext j; simp; ring,
          norm_smul, Real.norm_eq_abs]; norm_num; linarith
      exact Set.disjoint_left.mp hd hm1 hm2
    · have h1 : dist x a < 1 / 2 := Metric.mem_ball.mp hxa
      have h2 : dist x b < 1 / 2 := Metric.mem_ball.mp hxb
      have h3 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
      rw [dist_comm a x, dist_eq_norm] at h3; linarith
  have hno7 : ¬ ∃ vs : Fin 7 → Space 2,
      (∀ i, vs i ≠ 0 ∧ ‖vs i‖ ≤ 1) ∧ Pairwise (fun i j => 1 ≤ ‖vs i - vs j‖) := by
    rintro ⟨vs, hvn, hvd⟩
    obtain ⟨σ, e, _, he_sum, he_edge, hang⟩ :=
      cyclic_polar_order (by norm_num) vs (fun i => (hvn i).1)
    have hge : ∀ k : Fin 7, Real.pi / 3 ≤ e k := fun k => by
      let kn : Fin 7 := ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩
      have hne : k ≠ kn := fun h => by have := congrArg Fin.val h; dsimp [kn] at this; omega
      have ha := disk_angle_ge_pi_div_three (hvn (σ k)).1 (hvn (σ kn)).1
        (hvn (σ k)).2 (hvn (σ kn)).2 (hvd (σ.injective.ne hne))
      rw [hang k kn hne] at ha
      rw [he_edge k]; exact le_trans ha (min_le_left _ _)
    have hsum : ∑ _k : Fin 7, (Real.pi / 3) ≤ ∑ k : Fin 7, e k :=
      Finset.sum_le_sum fun k _ => hge k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith [Real.pi_pos]
  let hex : Fin 6 → Space 2 := fun k => pUnit ((k.1 : ℝ) * (Real.pi / 3))
  have hhex_norm : ∀ k : Fin 6, ‖hex k‖ = 1 := fun k => pUnit_norm _
  have hhex_sep : Pairwise (fun i j : Fin 6 => 1 ≤ ‖hex i - hex j‖) := by
    intro i j hij
    have hcos : Real.cos ((i.1 : ℝ) * (Real.pi / 3) - (j.1 : ℝ) * (Real.pi / 3)) ≤ 1 / 2 := by
      let d : ℕ := if j.1 ≤ i.1 then i.1 - j.1 else j.1 - i.1
      have hd1 : 1 ≤ d := by
        have := i.2; have := j.2; have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        dsimp only [d]; split_ifs <;> omega
      have hd5 : d ≤ 5 := by
        have := i.2; have := j.2; dsimp only [d]; split_ifs <;> omega
      have hceq : Real.cos ((i.1 : ℝ) * (Real.pi / 3) - (j.1 : ℝ) * (Real.pi / 3)) =
          Real.cos ((d : ℝ) * (Real.pi / 3)) := by
        dsimp [d]; split_ifs with h
        · rw [Nat.cast_sub h]; congr 1; ring
        · push Not at h; rw [← Real.cos_neg, Nat.cast_sub h.le]; congr 1; ring
      rw [hceq, show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]]
      by_cases hd3 : d ≤ 3
      · have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have h3 : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      · have heq : (d : ℝ) * (Real.pi / 3) =
            2 * Real.pi - ((6 - d : ℕ) : ℝ) * (Real.pi / 3) := by
          rw [Nat.cast_sub (by omega : d ≤ 6)]; push_cast; ring
        have h1 : (1 : ℝ) ≤ ((6 - d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 - d by omega)
        have h3 : ((6 - d : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show 6 - d ≤ 3 by omega)
        rw [heq, Real.cos_two_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsq : 1 ≤ ‖hex i - hex j‖ ^ 2 := by
      rw [norm_sub_sq_real, hhex_norm i, hhex_norm j, pU_in]; linarith
    nlinarith [norm_nonneg (hex i - hex j)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · let pent : Fin 5 → Space 2 := fun k => pUnit (2 * Real.pi * (k.1 : ℝ) / 5)
    refine ⟨pent, fun i j hij => hdisj_of_gt _ _ ?_, fun i => hunit_meet _ (pUnit_norm _)⟩
    have hcos : Real.cos (2 * Real.pi * (i.1 : ℝ) / 5 - 2 * Real.pi * (j.1 : ℝ) / 5) < 1 / 2 := by
      let d : ℕ := if j.1 ≤ i.1 then i.1 - j.1 else j.1 - i.1
      have hd1 : 1 ≤ d := by
        have := i.2; have := j.2; have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        dsimp only [d]; split_ifs <;> omega
      have hd4 : d ≤ 4 := by
        have := i.2; have := j.2; dsimp only [d]; split_ifs <;> omega
      let t : ℕ := min d (5 - d)
      have ht1 : 1 ≤ t := by dsimp [t]; omega
      have ht2 : t ≤ 2 := by dsimp [t]; omega
      have hceq : Real.cos (2 * Real.pi * (i.1 : ℝ) / 5 - 2 * Real.pi * (j.1 : ℝ) / 5) =
          Real.cos (2 * Real.pi * (t : ℝ) / 5) := by
        have h1 : Real.cos (2 * Real.pi * (i.1 : ℝ) / 5 - 2 * Real.pi * (j.1 : ℝ) / 5) =
            Real.cos (2 * Real.pi * (d : ℝ) / 5) := by
          dsimp [d]; split_ifs with h
          · rw [Nat.cast_sub h]; congr 1; ring
          · push Not at h; rw [← Real.cos_neg, Nat.cast_sub h.le]; congr 1; ring
        rw [h1]
        by_cases hd2 : d ≤ 5 - d
        · simp [t, hd2]
        · have hteq : t = 5 - d := min_eq_right (by omega)
          rw [hteq, Nat.cast_sub (by omega : d ≤ 5),
            show 2 * Real.pi * (((5 : ℕ) : ℝ) - (d : ℝ)) / 5 =
              2 * Real.pi - 2 * Real.pi * (d : ℝ) / 5 by push_cast; ring,
            Real.cos_two_pi_sub]
      rw [hceq, show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]]
      have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have ht2' : (t : ℝ) ≤ 2 := by exact_mod_cast ht2
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsq : 1 < ‖pent i - pent j‖ ^ 2 := by
      rw [norm_sub_sq_real, pUnit_norm, pUnit_norm, pU_in]; linarith
    nlinarith [norm_nonneg (pent i - pent j)]
  · rintro ⟨cs, hdisj, hmeet⟩
    have hn1 : ∀ i, ‖cs i‖ ≤ 1 := fun i => hmeet_norm (cs i) (hmeet i)
    have hnz : ∀ i, cs i ≠ 0 := by
      intro i hi
      let j : Fin 6 := if i = 0 then 1 else 0
      have hgt := hgt_of_disj (cs i) (cs j) (hdisj (by
        intro heq; dsimp [j] at heq; split_ifs at heq with h
        · rw [h] at heq; exact absurd (congrArg Fin.val heq) (by norm_num)
        · exact h heq))
      rw [hi, zero_sub, norm_neg] at hgt; linarith [hn1 j]
    obtain ⟨σ, e, _, he_sum, he_edge, hang⟩ := cyclic_polar_order (by norm_num) cs hnz
    have hgt : ∀ k : Fin 6, Real.pi / 3 < e k := fun k => by
      let kn : Fin 6 := ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
      have hne : k ≠ kn := fun h => by have := congrArg Fin.val h; dsimp [kn] at this; omega
      have ha := disk_angle_gt_pi_div_three (hnz (σ k)) (hnz (σ kn))
        (hn1 (σ k)) (hn1 (σ kn)) (hgt_of_disj _ _ (hdisj (σ.injective.ne hne)))
      rw [hang k kn hne] at ha; rw [he_edge k]; exact lt_of_lt_of_le ha (min_le_left _ _)
    have hsum : ∑ _k : Fin 6, (Real.pi / 3) < ∑ k : Fin 6, e k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hgt k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  · exact ⟨hex, fun i j hij => (hidisj_iff _ _).mpr (hhex_sep hij),
      fun i => hunit_meet _ (hhex_norm i),
      fun i => (hidisj_iff _ _).mpr (by simpa using (hhex_norm i).ge)⟩
  · rintro ⟨cs, hdisj, hmeet, hext⟩
    exact hno7 ⟨cs, fun i => ⟨by
        have h1 : 1 ≤ ‖cs i‖ := by simpa using (hidisj_iff (cs i) 0).mp (hext i)
        intro h0; simp [h0] at h1; linarith,
      hmeet_norm (cs i) (hmeet i)⟩,
      fun i j hij => (hidisj_iff _ _).mp (hdisj hij)⟩
  · let cs7 : Fin 7 → Space 2 := fun i =>
      if hi : i.1 < 6 then hex ⟨i.1, hi⟩ else 0
    refine ⟨cs7, fun i j hij => (hidisj_iff _ _).mpr ?_, fun i => ?_⟩
    · dsimp only [cs7]; split_ifs with hi hj hj
      · exact hhex_sep (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simpa using (hhex_norm ⟨i.1, hi⟩).ge
      · simpa using (hhex_norm ⟨j.1, hj⟩).ge
      · exact absurd (Fin.ext (by have := i.2; have := j.2; omega : i.1 = j.1)) hij
    · dsimp only [cs7]; split_ifs with hi
      · exact hunit_meet _ (hhex_norm ⟨i.1, hi⟩)
      · exact ⟨0, by simp [Metric.mem_closedBall], by simp [Metric.mem_closedBall]⟩
  · rintro ⟨cs, hdisj, hmeet⟩
    by_cases hex0 : ∃ i₀ : Fin 8, cs i₀ = 0
    · rcases hex0 with ⟨i₀, hi₀⟩
      let vs : Fin 7 → Space 2 := fun k => cs (i₀.succAbove k)
      refine hno7 ⟨vs, fun k => ⟨fun h0 => ?_, hmeet_norm _ (hmeet _)⟩, fun j k hjk =>
        (hidisj_iff _ _).mp (hdisj ((Fin.succAbove_right_injective (p := i₀)).ne hjk))⟩
      have h1 := (hidisj_iff (cs (i₀.succAbove k)) (cs i₀)).mp
        (hdisj (Fin.succAbove_ne i₀ k))
      change 1 ≤ ‖vs k - cs i₀‖ at h1; rw [h0, hi₀, sub_self, norm_zero] at h1; linarith
    · push Not at hex0
      exact hno7 ⟨fun k => cs k.castSucc,
        fun k => ⟨hex0 k.castSucc, hmeet_norm _ (hmeet _)⟩,
        fun j k hjk => (hidisj_iff _ _).mp (hdisj (Fin.castSucc_injective 7 |>.ne hjk))⟩

/-! ### Section 6: Universal planar invariance `N_F(2) = 8` via four Reuleaux templates -/

private lemma p3Antp {F : Set (Space 2)} (hF : IsConstantWidthOne 2 F) :
    ∃ (e : Space 2 ≃ᵢ Space 2) (r : ℝ),
      1 - 1 / Real.sqrt 3 ≤ r ∧ r ≤ 1 / 2 ∧
      Metric.closedBall 0 r ⊆ e '' F ∧
      (r < 1 / 2 →
        let c_lo : ℝ := 1 - 1 / (2 * (1 - r) ^ 2)
        let c_hi : ℝ := -Real.sqrt ((1 + c_lo) / 2)
        ∃ c₁ c₂ : ℝ,
          c_lo ≤ c₁ ∧ c₁ ≤ c_hi ∧ c_lo ≤ c₂ ∧ c₂ ≤ c_hi ∧
          planePoint (1 - r) 0 ∈ e '' F ∧
          planePoint ((1 - r) * c₁) ((1 - r) * Real.sqrt (1 - c₁ ^ 2)) ∈ e '' F ∧
          planePoint ((1 - r) * c₂) (-((1 - r) * Real.sqrt (1 - c₂ ^ 2))) ∈ e '' F) := by
  obtain ⟨c, r, t, w, _, hball, hr_lo, hr_hi, _, ht_ne, ht_card, hcont, hw_pos, _, hw_zero⟩ :=
    exists_max_inball_contacts (by norm_num : 1 ≤ 2) hF
  have hj2 : jungRadius 2 = 1 / Real.sqrt 3 := by
    unfold jungRadius
    rw [show ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) + 1)) = 1 / 3 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [hj2] at hr_lo
  have hdiam : Metric.diam F = 1 :=
    (isConstantWidthOne_diam_and_interior (by norm_num) F hF).1
  by_cases hlt : r < 1 / 2
  · have h1r : 1 / 2 < 1 - r := by linarith
    have ht1 : t.card ≠ 1 := by
      intro h1; rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
      simp only [Finset.sum_singleton, smul_eq_zero] at hw_zero
      rcases hw_zero with hw0 | hu0
      · linarith [hw_pos u (Finset.mem_singleton_self u)]
      · have := (hcont u (Finset.mem_singleton_self u)).1; simp [hu0] at this
    have ht2 : t.card ≠ 2 := by
      intro h2; rcases Finset.card_eq_two.mp h2 with ⟨u₁, u₂, h12, rfl⟩
      rw [Finset.sum_pair h12] at hw_zero
      have hw1 : 0 < w u₁ := hw_pos u₁ (by simp)
      have hw2 : 0 < w u₂ := hw_pos u₂ (by simp)
      have hu1 : ‖u₁‖ = 1 := (hcont u₁ (by simp)).1
      have hu2 : ‖u₂‖ = 1 := (hcont u₂ (by simp)).1
      have heq : w u₁ • u₁ = -(w u₂ • u₂) := eq_neg_of_add_eq_zero_left hw_zero
      have hweq : w u₁ = w u₂ := by
        have := congrArg norm heq
        simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hw1, abs_of_pos hw2,
          hu1, hu2, mul_one] using this
      have hu2_eq : u₂ = -u₁ := by
        have hsm : w u₂ • (u₂ - (-u₁)) = 0 := by
          rw [smul_sub, smul_neg, sub_neg_eq_add]
          rw [show w u₂ • u₁ = w u₁ • u₁ by rw [hweq], add_comm]; exact hw_zero
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left (ne_of_gt hw2))
      have hp1 : c - (1 - r) • u₁ ∈ F := (hcont u₁ (by simp)).2.2
      have hp2 : c - (1 - r) • u₂ ∈ F := (hcont u₂ (by simp)).2.2
      have hd : dist (c - (1 - r) • u₁) (c - (1 - r) • u₂) ≤ 1 := by
        have := Metric.dist_le_diam_of_mem hF.2.1.isBounded hp1 hp2; linarith
      rw [hu2_eq, dist_eq_norm,
        show (c - (1 - r) • u₁) - (c - (1 - r) • (-u₁)) = (-(2 * (1 - r))) • u₁ from by
          ext j; simp; ring,
        norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)] at hd
      linarith
    have ht3 : t.card = 3 := by
      have := ht_ne.card_pos; omega
    rcases Finset.card_eq_three.mp ht3 with ⟨a₀, a₁, a₂, h01, h02, h12, rfl⟩
    have hpair : ∃ u₀ u₁ u₂ : Space 2,
        ({u₀, u₁, u₂} : Finset (Space 2)) = {a₀, a₁, a₂} ∧
        u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
        inner ℝ u₀ u₁ ≤ inner ℝ u₁ u₂ ∧ inner ℝ u₀ u₂ ≤ inner ℝ u₁ u₂ := by
      by_cases hab : inner ℝ a₀ a₁ ≤ inner ℝ a₁ a₂ ∧ inner ℝ a₀ a₂ ≤ inner ℝ a₁ a₂
      · exact ⟨a₀, a₁, a₂, rfl, h01, h02, h12, hab.1, hab.2⟩
      · by_cases hac : inner ℝ a₁ a₀ ≤ inner ℝ a₀ a₂ ∧ inner ℝ a₁ a₂ ≤ inner ℝ a₀ a₂
        · refine ⟨a₁, a₀, a₂, Finset.insert_comm a₁ a₀ {a₂}, h01.symm, h12, h02, hac.1, hac.2⟩
        · have hset2 : ({a₂, a₀, a₁} : Finset (Space 2)) = {a₀, a₁, a₂} := by
            rw [Finset.insert_comm a₂ a₀ {a₁}, Finset.pair_comm a₂ a₁]
          have h10 : inner ℝ a₁ a₀ = inner ℝ a₀ a₁ := real_inner_comm a₀ a₁
          have h20 : inner ℝ a₂ a₀ = inner ℝ a₀ a₂ := real_inner_comm a₀ a₂
          have h21 : inner ℝ a₂ a₁ = inner ℝ a₁ a₂ := real_inner_comm a₁ a₂
          have hle_a : inner ℝ a₀ a₂ ≤ inner ℝ a₀ a₁ := by
            rcases not_and_or.mp hab with h | h <;> rcases not_and_or.mp hac with h' | h' <;>
              linarith
          have hle_b : inner ℝ a₁ a₂ ≤ inner ℝ a₀ a₁ := by
            rcases not_and_or.mp hab with h | h <;> rcases not_and_or.mp hac with h' | h' <;>
              linarith
          exact ⟨a₂, a₀, a₁, hset2, h02.symm, h12.symm, h01,
            by linarith, by linarith⟩
    obtain ⟨u₀, u₁, u₂, hset, hu01, hu02, hu12, hle1, hle2⟩ := hpair
    have hmem0 : u₀ ∈ ({a₀, a₁, a₂} : Finset (Space 2)) := by rw [← hset]; simp
    have hmem1 : u₁ ∈ ({a₀, a₁, a₂} : Finset (Space 2)) := by rw [← hset]; simp
    have hmem2 : u₂ ∈ ({a₀, a₁, a₂} : Finset (Space 2)) := by rw [← hset]; simp
    have hwsum : w u₀ • u₀ + w u₁ • u₁ + w u₂ • u₂ = 0 := by
      rw [← hset, Finset.sum_insert (by simp [hu01, hu02]), Finset.sum_pair hu12,
        ← add_assoc] at hw_zero
      exact hw_zero
    let c_lo : ℝ := 1 - 1 / (2 * (1 - r) ^ 2)
    have hclo_gt : -1 < c_lo := by
      dsimp [c_lo]
      have : 1 / (2 * (1 - r) ^ 2) < 2 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hclo_lt : c_lo ≤ -1 / 2 := by
      dsimp [c_lo]
      have hs3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h1r_le : (1 - r) ^ 2 ≤ 1 / 3 := by
        rw [← hs3]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have : (3 / 2 : ℝ) ≤ 1 / (2 * (1 - r) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hin_ge : ∀ x y, x ∈ ({a₀, a₁, a₂} : Finset (Space 2)) →
        y ∈ ({a₀, a₁, a₂} : Finset (Space 2)) → c_lo ≤ inner ℝ x y := by
      intro x y hx hy
      have hd : dist (c - (1 - r) • x) (c - (1 - r) • y) ≤ 1 := by
        have := Metric.dist_le_diam_of_mem hF.2.1.isBounded (hcont x hx).2.2 (hcont y hy).2.2
        linarith
      have hsq : ‖(1 - r) • (y - x)‖ ^ 2 ≤ 1 := by
        rw [show (1 - r) • (y - x) = (c - (1 - r) • x) - (c - (1 - r) • y) from by
          ext j; simp; ring,
          ← dist_eq_norm]
        nlinarith [dist_nonneg (x := c - (1 - r) • x) (y := c - (1 - r) • y)]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by linarith), norm_sub_sq_real,
        (hcont x hx).1, (hcont y hy).1, real_inner_comm x y] at hsq
      have hmul : (1 - inner ℝ x y) * (2 * (1 - r) ^ 2) ≤ 1 := by
        have h1 : (1 - r) ^ 2 * (1 - 2 * inner ℝ x y + 1) ≤ 1 := by
          convert hsq using 2; ring
        linarith
      dsimp [c_lo]; rw [sub_le_comm, le_div_iff₀ (by positivity)]; exact hmul
    have hnu0 : ‖-u₀‖ = 1 := by rw [norm_neg, (hcont u₀ hmem0).1]
    let R₀ : Space 2 ≃ₗᵢ[ℝ] Space 2 :=
      (pRotE ((-u₀).ofLp 0) ((-u₀).ofLp 1) (by
        have : ‖-u₀‖ ^ 2 = 1 := by rw [hnu0]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa using this)).symm
    have hR₀ : R₀ (-u₀) = planePoint 1 0 := by
      apply R₀.symm.injective
      have happ : R₀.symm (planePoint 1 0) = -u₀ := by
        ext i; fin_cases i <;> simp [R₀, pRotE, planePoint]
      rw [R₀.symm_apply_apply, happ]
    let L : Space 2 ≃ₗᵢ[ℝ] Space 2 :=
      if 0 ≤ (R₀ (-u₁)).ofLp 1 then R₀ else R₀.trans planeReflY
    have hL0 : L (-u₀) = planePoint 1 0 := by
      dsimp only [L]; split_ifs
      · exact hR₀
      · simp [hR₀, planeReflY, planePoint]
    let v₁ : Space 2 := L (-u₁)
    let v₂ : Space 2 := L (-u₂)
    have hv1n : ‖v₁‖ = 1 := by simp [v₁, (hcont u₁ hmem1).1]
    have hv2n : ‖v₂‖ = 1 := by simp [v₂, (hcont u₂ hmem2).1]
    let c₁ : ℝ := v₁.ofLp 0
    let c₂ : ℝ := v₂.ofLp 0
    have hc1_eq : c₁ = inner ℝ u₀ u₁ := by
      have : inner ℝ (L (-u₀)) v₁ = inner ℝ u₀ u₁ := by simp [v₁]
      rw [hL0, ← pPt_self v₁, planePoint_inner] at this; linarith
    have hc2_eq : c₂ = inner ℝ u₀ u₂ := by
      have : inner ℝ (L (-u₀)) v₂ = inner ℝ u₀ u₂ := by simp [v₂]
      rw [hL0, ← pPt_self v₂, planePoint_inner] at this; linarith
    have hc1_lo : c_lo ≤ c₁ := hc1_eq ▸ hin_ge u₀ u₁ hmem0 hmem1
    have hc2_lo : c_lo ≤ c₂ := hc2_eq ▸ hin_ge u₀ u₂ hmem0 hmem2
    have hLv_zero : w u₀ • planePoint 1 0 + w u₁ • v₁ + w u₂ • v₂ = 0 := by
      have := congrArg (fun z => L (-z)) hwsum
      simp only [neg_add_rev, neg_zero, map_zero, map_add, ← smul_neg, map_smul, hL0] at this
      dsimp [v₁, v₂]; rw [← this]; abel
    have hy_zero : w u₁ * v₁.ofLp 1 + w u₂ * v₂.ofLp 1 = 0 := by
      have := congrArg (fun p : Space 2 => p.ofLp 1) hLv_zero
      simpa [planePoint] using this
    have hx_zero : w u₀ + w u₁ * c₁ + w u₂ * c₂ = 0 := by
      have := congrArg (fun p : Space 2 => p.ofLp 0) hLv_zero
      simpa [planePoint, c₁, c₂] using this
    have hv1y_nn : 0 ≤ v₁.ofLp 1 := by
      dsimp only [v₁, L]; split_ifs with h
      · exact h
      · push Not at h; change 0 ≤ -(R₀ (-u₁)).ofLp 1; linarith
    have hv1_sq : c₁ ^ 2 + v₁.ofLp 1 ^ 2 = 1 := by
      have : ‖v₁‖ ^ 2 = 1 := by rw [hv1n]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [c₁] using this
    have hv2_sq : c₂ ^ 2 + v₂.ofLp 1 ^ 2 = 1 := by
      have : ‖v₂‖ ^ 2 = 1 := by rw [hv2n]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [c₂] using this
    have hv1y_pos : 0 < v₁.ofLp 1 := by
      rcases eq_or_lt_of_le hv1y_nn with h0 | hp
      · exfalso
        have hc1_1 : c₁ = 1 := by
          have : c₁ ^ 2 = 1 := by rw [← hv1_sq, ← h0]; ring
          rcases sq_eq_one_iff.mp this with h | h
          · exact h
          · linarith
        have : ‖u₀ - u₁‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, (hcont u₀ hmem0).1, (hcont u₁ hmem1).1, ← hc1_eq, hc1_1]; norm_num
        exact hu01 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this)))
      · exact hp
    have hw0p : 0 < w u₀ := hw_pos u₀ hmem0
    have hw1p : 0 < w u₁ := hw_pos u₁ hmem1
    have hw2p : 0 < w u₂ := hw_pos u₂ hmem2
    have hv2y_neg : v₂.ofLp 1 < 0 :=
      neg_of_mul_neg_right (by linarith [mul_pos hw1p hv1y_pos]) hw2p.le
    have hv1y_eq : v₁.ofLp 1 = Real.sqrt (1 - c₁ ^ 2) := by
      rw [show 1 - c₁ ^ 2 = v₁.ofLp 1 ^ 2 by linarith, Real.sqrt_sq hv1y_nn]
    have hv2y_eq : v₂.ofLp 1 = -Real.sqrt (1 - c₂ ^ 2) := by
      rw [show 1 - c₂ ^ 2 = (-v₂.ofLp 1) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; ring
    have hin12 : inner ℝ u₁ u₂ = c₁ * c₂ + v₁.ofLp 1 * v₂.ofLp 1 := by
      have : inner ℝ v₁ v₂ = inner ℝ u₁ u₂ := by simp [v₁, v₂]
      rw [← this, ← pPt_self v₁, ← pPt_self v₂, planePoint_inner]
      rfl
    have hc1_neg : c₁ < 0 := by
      by_contra hnn; push Not at hnn
      have hc2_neg : c₂ < 0 :=
        neg_of_mul_neg_right (by linarith [mul_nonneg hw1p.le hnn]) hw2p.le
      have hneg12 : inner ℝ u₁ u₂ < 0 := by
        rw [hin12]
        have h1 : c₁ * c₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnn hc2_neg.le
        have h2 : v₁.ofLp 1 * v₂.ofLp 1 < 0 := mul_neg_of_pos_of_neg hv1y_pos hv2y_neg
        linarith
      linarith [hc1_eq ▸ hle1]
    have hc2_neg : c₂ < 0 := by
      by_contra hnn; push Not at hnn
      have hneg12 : inner ℝ u₁ u₂ < 0 := by
        rw [hin12]
        have h1 : c₁ * c₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc1_neg.le hnn
        have h2 : v₁.ofLp 1 * v₂.ofLp 1 < 0 := mul_neg_of_pos_of_neg hv1y_pos hv2y_neg
        linarith
      linarith [hc2_eq ▸ hle2]
    let c_hi : ℝ := -Real.sqrt ((1 + c_lo) / 2)
    have hupper : ∀ (a b : ℝ), c_lo ≤ a → a < 0 → c_lo ≤ b → b < 0 →
        a ≤ a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) → a ≤ c_hi := by
      intro a b ha_lo ha_neg hb_lo hb_neg hineq
      let θ₀ : ℝ := Real.arccos c_lo
      let θa : ℝ := Real.arccos a
      let θb : ℝ := Real.arccos b
      have hθ₀_lt : θ₀ < Real.pi := by
        rw [← Real.arccos_neg_one]; exact arccos_anti_lt le_rfl hclo_gt (by linarith)
      have hθ₀_pos : 0 ≤ θ₀ := Real.arccos_nonneg _
      have hθa_le : θa ≤ θ₀ := arccos_anti_le (by linarith) ha_lo (by linarith)
      have hθb_le : θb ≤ θ₀ := arccos_anti_le (by linarith) hb_lo (by linarith)
      have hθa_gt : Real.pi / 2 < θa := by
        rw [← Real.arccos_zero]; exact arccos_anti_lt (by linarith) ha_neg zero_le_one
      have hθb_gt : Real.pi / 2 < θb := by
        rw [← Real.arccos_zero]; exact arccos_anti_lt (by linarith) hb_neg zero_le_one
      have hcos_ineq : Real.cos θa ≤ Real.cos (2 * Real.pi - (θa + θb)) := by
        rw [Real.cos_two_pi_sub, Real.cos_add, Real.cos_arccos (by linarith) (by linarith),
          Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos, Real.sin_arccos]
        exact hineq
      have hangle : 2 * Real.pi - (θa + θb) ≤ θa := by
        by_contra hgt; push Not at hgt
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg a) (by linarith) hgt
        linarith
      have hhalf : Real.pi - θa ≤ θ₀ / 2 := by linarith
      have hc_ge : Real.cos (θ₀ / 2) ≤ -a := by
        have h1 : -a = Real.cos (Real.pi - θa) := by
          rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) (by linarith)]
        rw [h1]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.arccos_le_pi a])
          (by linarith) hhalf
      have hch : Real.cos (θ₀ / 2) = Real.sqrt ((1 + c_lo) / 2) := by
        have hpos : 0 ≤ Real.cos (θ₀ / 2) :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
        have hsq : Real.cos (θ₀ / 2) ^ 2 = (1 + c_lo) / 2 := by
          have := Real.cos_two_mul (θ₀ / 2)
          rw [show 2 * (θ₀ / 2) = θ₀ by ring,
            Real.cos_arccos (by linarith) (by linarith)] at this
          linarith
        rw [← hsq, Real.sqrt_sq hpos]
      dsimp [c_hi]; linarith
    have h12_eq : inner ℝ u₁ u₂ =
        c₁ * c₂ - Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) := by
      rw [hin12, hv1y_eq, hv2y_eq]; ring
    have hc1_hi : c₁ ≤ c_hi :=
      hupper c₁ c₂ hc1_lo hc1_neg hc2_lo hc2_neg (by linarith [hc1_eq ▸ hle1])
    have hc2_hi : c₂ ≤ c_hi :=
      hupper c₂ c₁ hc2_lo hc2_neg hc1_lo hc1_neg (by linarith [hc2_eq ▸ hle2])
    let e : Space 2 ≃ᵢ Space 2 := (IsometryEquiv.vaddConst (-c)).trans L.toIsometryEquiv
    have he_app : ∀ x : Space 2, e x = L (x - c) := fun x => by
      simp [e, sub_eq_add_neg]
    refine ⟨e, r, hr_lo, hr_hi, fun y hy => ?_, fun _ => ⟨c₁, c₂, hc1_lo, hc1_hi, hc2_lo, hc2_hi,
      ?_, ?_, ?_⟩⟩
    · refine ⟨c + L.symm y, hball ?_, by simp [he_app]⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    · refine ⟨c - (1 - r) • u₀, (hcont u₀ hmem0).2.2, ?_⟩
      rw [he_app, show c - (1 - r) • u₀ - c = (1 - r) • (-u₀) from by ext j; simp, map_smul,
        hL0,
        pPt_smul]; simp
    · refine ⟨c - (1 - r) • u₁, (hcont u₁ hmem1).2.2, ?_⟩
      rw [he_app, show c - (1 - r) • u₁ - c = (1 - r) • (-u₁) from by ext j; simp, map_smul]
      change (1 - r) • v₁ = _; rw [← pPt_self v₁, hv1y_eq, pPt_smul]
    · refine ⟨c - (1 - r) • u₂, (hcont u₂ hmem2).2.2, ?_⟩
      rw [he_app, show c - (1 - r) • u₂ - c = (1 - r) • (-u₂) from by ext j; simp, map_smul]
      change (1 - r) • v₂ = _
      rw [← pPt_self v₂, hv2y_eq, pPt_smul, mul_neg]
  · let e : Space 2 ≃ᵢ Space 2 := IsometryEquiv.vaddConst (-c)
    refine ⟨e, r, hr_lo, hr_hi, fun y hy => ⟨c + y, hball ?_, by simp [e]⟩,
      fun h => absurd h hlt⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy

private def equilReuleaux (a b c : Space 2) : Set (Space 2) :=
  Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1

private noncomputable def ratAxisReuleaux (ax ay q : ℚ) : Set (Space 2) :=
  let ux : ℝ := ((1 - q ^ 2) / (1 + q ^ 2) : ℚ)
  let uy : ℝ := (2 * q / (1 + q ^ 2) : ℚ)
  equilReuleaux (planePoint ax ay)
    (planePoint ((ax : ℝ) + Real.sqrt 3 / 2 * ux + uy / 2)
      ((ay : ℝ) + Real.sqrt 3 / 2 * uy - ux / 2))
    (planePoint ((ax : ℝ) + Real.sqrt 3 / 2 * ux - uy / 2)
      ((ay : ℝ) + Real.sqrt 3 / 2 * uy + ux / 2))

private lemma ratAxisReuleaux_cw_congr (ax ay q : ℚ) :
    IsConstantWidthOne 2 (ratAxisReuleaux ax ay q) ∧
      AreCongruent 2 (ratAxisReuleaux ax ay q) reuleauxTriangle := by
  let ux : ℝ := ((1 - q ^ 2) / (1 + q ^ 2) : ℚ)
  let uy : ℝ := (2 * q / (1 + q ^ 2) : ℚ)
  have hpos : (0 : ℝ) < 1 + (q : ℝ) ^ 2 := by positivity
  have hunit : ux ^ 2 + uy ^ 2 = 1 := by
    dsimp [ux, uy]; push_cast; field_simp [ne_of_gt hpos]; ring
  let L := pRotE ux uy hunit
  let e : Space 2 ≃ᵢ Space 2 :=
    L.toIsometryEquiv.trans (IsometryEquiv.vaddConst (planePoint ax ay))
  have he_img : e '' reuleauxTriangle = ratAxisReuleaux ax ay q := by
    have hmap : ∀ p : Space 2, e '' Metric.closedBall p 1 = Metric.closedBall (e p) 1 :=
      fun p => e.image_closedBall p 1
    have he0 : e (planePoint 0 0) = planePoint ax ay := by
      ext i; fin_cases i <;> simp [e, L, pRotE, planePoint]
    have he1 : e (planePoint (Real.sqrt 3 / 2) (-1 / 2)) =
        planePoint ((ax : ℝ) + Real.sqrt 3 / 2 * ux + uy / 2)
          ((ay : ℝ) + Real.sqrt 3 / 2 * uy - ux / 2) := by
      ext i; fin_cases i
      · simp [e, L, pRotE, planePoint]; ring
      · simp [e, L, pRotE, planePoint]; ring
    have he2 : e (planePoint (Real.sqrt 3 / 2) (1 / 2)) =
        planePoint ((ax : ℝ) + Real.sqrt 3 / 2 * ux - uy / 2)
          ((ay : ℝ) + Real.sqrt 3 / 2 * uy + ux / 2) := by
      ext i; fin_cases i
      · simp [e, L, pRotE, planePoint]; ring
      · simp [e, L, pRotE, planePoint]; ring
    dsimp [reuleauxTriangle, ratAxisReuleaux, equilReuleaux]
    rw [Set.image_inter e.injective, Set.image_inter e.injective, hmap, hmap, hmap, he0, he1, he2]
  refine ⟨he_img ▸ isConstantWidthOne_isometry isConstantWidthOne_reuleauxTriangle e,
    ⟨e.symm, by rw [← he_img]; exact e.toEquiv.symm_image_image reuleauxTriangle⟩⟩

private noncomputable def centralReuleaux (sx : ℚ) : Set (Space 2) :=
  equilReuleaux (planePoint ((sx : ℝ) - Real.sqrt 3 / 3) 0)
    (planePoint ((sx : ℝ) + Real.sqrt 3 / 6) (-1 / 2))
    (planePoint ((sx : ℝ) + Real.sqrt 3 / 6) (1 / 2))

private lemma centralReuleaux_cw_congr (sx : ℚ) :
    IsConstantWidthOne 2 (centralReuleaux sx) ∧
      AreCongruent 2 (centralReuleaux sx) reuleauxTriangle := by
  let e : Space 2 ≃ᵢ Space 2 :=
    IsometryEquiv.vaddConst (planePoint ((sx : ℝ) - Real.sqrt 3 / 3) 0)
  have he_img : e '' reuleauxTriangle = centralReuleaux sx := by
    have hmap : ∀ p : Space 2, e '' Metric.closedBall p 1 = Metric.closedBall (e p) 1 :=
      fun p => e.image_closedBall p 1
    have h0 : e (planePoint 0 0) = planePoint ((sx : ℝ) - Real.sqrt 3 / 3) 0 := by
      ext i; fin_cases i <;> simp [e, planePoint]
    have h1 : e (planePoint (Real.sqrt 3 / 2) (-1 / 2)) =
        planePoint ((sx : ℝ) + Real.sqrt 3 / 6) (-1 / 2) := by
      ext i; fin_cases i
      · simp [e, planePoint]; ring
      · simp [e, planePoint]
    have h2 : e (planePoint (Real.sqrt 3 / 2) (1 / 2)) =
        planePoint ((sx : ℝ) + Real.sqrt 3 / 6) (1 / 2) := by
      ext i; fin_cases i
      · simp [e, planePoint]; ring
      · simp [e, planePoint]
    dsimp [reuleauxTriangle, centralReuleaux, equilReuleaux]
    rw [Set.image_inter e.injective, Set.image_inter e.injective, hmap, hmap, hmap, h0, h1, h2]
  exact ⟨he_img ▸ isConstantWidthOne_isometry isConstantWidthOne_reuleauxTriangle e,
    ⟨e.symm, by rw [← he_img]; exact e.toEquiv.symm_image_image reuleauxTriangle⟩⟩

private abbrev Q3Pt : Type := (ℚ × ℚ) × (ℚ × ℚ)

private noncomputable def evQ3 (p : Q3Pt) : Space 2 :=
  planePoint ((p.1.1 : ℝ) + (p.1.2 : ℝ) * Real.sqrt 3)
    ((p.2.1 : ℝ) + (p.2.2 : ℝ) * Real.sqrt 3)

private def q3SqLb (p q : ℚ) : ℚ :=
  p ^ 2 + 3 * q ^ 2 +
    2 * p * q * (if 0 ≤ 2 * p * q then 17320508 / 10000000 else 17320509 / 10000000)

private def q3DL (a b : Q3Pt) : ℚ :=
  q3SqLb (a.1.1 - b.1.1) (a.1.2 - b.1.2) + q3SqLb (a.2.1 - b.2.1) (a.2.2 - b.2.2)

private lemma q3DL_le (a b : Q3Pt) :
    (q3DL a b : ℝ) ≤ ‖evQ3 a - evQ3 b‖ ^ 2 := by
  have hlo : (17320508 : ℝ) / 10000000 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320508 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 3 < (17320509 : ℝ) / 10000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320509 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : ∀ p q : ℚ, (q3SqLb p q : ℝ) ≤ ((p : ℝ) + (q : ℝ) * Real.sqrt 3) ^ 2 := by
    intro p q
    have hexp : ((p : ℝ) + (q : ℝ) * Real.sqrt 3) ^ 2 =
        (p : ℝ) ^ 2 + 3 * (q : ℝ) ^ 2 + 2 * (p : ℝ) * (q : ℝ) * Real.sqrt 3 := by
      linear_combination (q : ℝ) ^ 2 * hs3
    rw [hexp]; unfold q3SqLb
    split_ifs with h
    · have h' : (0 : ℝ) ≤ 2 * (p : ℝ) * (q : ℝ) := by exact_mod_cast h
      push_cast; nlinarith
    · push Not at h
      have h' : 2 * (p : ℝ) * (q : ℝ) < 0 := by exact_mod_cast h
      push_cast; nlinarith
  unfold q3DL evQ3
  rw [pPt_sub, pPt_norm_sq,
    show (a.1.1 : ℝ) + (a.1.2 : ℝ) * Real.sqrt 3 - ((b.1.1 : ℝ) + (b.1.2 : ℝ) * Real.sqrt 3) =
      ((a.1.1 - b.1.1 : ℚ) : ℝ) + ((a.1.2 - b.1.2 : ℚ) : ℝ) * Real.sqrt 3 by push_cast; ring,
    show (a.2.1 : ℝ) + (a.2.2 : ℝ) * Real.sqrt 3 - ((b.2.1 : ℝ) + (b.2.2 : ℝ) * Real.sqrt 3) =
      ((a.2.1 - b.2.1 : ℚ) : ℝ) + ((a.2.2 - b.2.2 : ℚ) : ℝ) * Real.sqrt 3 by push_cast; ring,
    Rat.cast_add]
  exact add_le_add (h1 _ _) (h1 _ _)

private def tVert (sx : ℚ) (ap : ℕ → ℚ × ℚ) (qs : ℕ → ℚ) (i s : ℕ) : Q3Pt :=
  if i = 0 then
    if s = 0 then ((sx, -1 / 3), (0, 0))
    else if s = 1 then ((sx, 1 / 6), (-1 / 2, 0))
    else ((sx, 1 / 6), (1 / 2, 0))
  else
    let ax : ℚ := if i ≤ 4 then (ap (i - 1)).1 else (ap (8 - i)).1
    let ay : ℚ := if i ≤ 4 then (ap (i - 1)).2 else -(ap (8 - i)).2
    let q : ℚ := if i ≤ 4 then qs (i - 1) else -qs (8 - i)
    let ux : ℚ := (1 - q ^ 2) / (1 + q ^ 2)
    let uy : ℚ := 2 * q / (1 + q ^ 2)
    if s = 0 then ((ax, 0), (ay, 0))
    else if s = 1 then ((ax + uy / 2, ux / 2), (ay - ux / 2, uy / 2))
    else ((ax - uy / 2, ux / 2), (ay + ux / 2, uy / 2))

private noncomputable def tBdy (sx : ℚ) (ap : ℕ → ℚ × ℚ) (qs : ℕ → ℚ) (i : Fin 8) :
    Set (Space 2) :=
  equilReuleaux (evQ3 (tVert sx ap qs i.1 0))
    (evQ3 (tVert sx ap qs i.1 1)) (evQ3 (tVert sx ap qs i.1 2))

private lemma tBdy_cw_congr (sx : ℚ) (ap : ℕ → ℚ × ℚ) (qs : ℕ → ℚ) (i : Fin 8) :
    IsConstantWidthOne 2 (tBdy sx ap qs i) ∧
      AreCongruent 2 (tBdy sx ap qs i) reuleauxTriangle := by
  have heq3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Space 2, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
      equilReuleaux a₁ b₁ c₁ = equilReuleaux a₂ b₂ c₂ := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  by_cases hi : i.1 = 0
  · have heq : tBdy sx ap qs i = centralReuleaux sx := by
      simp only [tBdy, tVert, hi, ↓reduceIte, centralReuleaux, evQ3]
      apply heq3
      · ext k; fin_cases k
        · simp [planePoint]; ring
        · simp [planePoint]
      · ext k; fin_cases k
        · simp [planePoint]; ring
        · simp [planePoint]
      · ext k; fin_cases k
        · simp [planePoint]; ring
        · simp [planePoint]
    rw [heq]; exact centralReuleaux_cw_congr sx
  · let ax : ℚ := if i.1 ≤ 4 then (ap (i.1 - 1)).1 else (ap (8 - i.1)).1
    let ay : ℚ := if i.1 ≤ 4 then (ap (i.1 - 1)).2 else -(ap (8 - i.1)).2
    let q : ℚ := if i.1 ≤ 4 then qs (i.1 - 1) else -qs (8 - i.1)
    have heq : tBdy sx ap qs i = ratAxisReuleaux ax ay q := by
      simp only [tBdy, tVert, hi, ↓reduceIte, ratAxisReuleaux, evQ3, ax, ay, q]
      apply heq3
      · ext k; fin_cases k
        · simp [planePoint]
        · simp [planePoint]
      · ext k; fin_cases k
        · simp [planePoint]; ring
        · simp [planePoint]; ring
      · ext k; fin_cases k
        · simp [planePoint]; ring
        · simp [planePoint]; ring
    rw [heq]; exact ratAxisReuleaux_cw_congr ax ay q

private def tWt (i j : ℕ) : ℕ × ℕ :=
  if i = 0 then
    if j ≤ 2 then (0, 1) else if j = 3 then (1, 2) else if j = 4 then (1, 1)
    else if j = 5 then (2, 2) else if j = 6 then (2, 1) else (0, 2)
  else if j = i + 1 then (1, 2) else if i = 1 ∧ j = 7 then (2, 1) else (1, 1)

private def q3Qt (b₁ b₂ : Q3Pt) : Q3Pt :=
  (((b₁.1.1 + 3 * b₂.1.1) / 4, (b₁.1.2 + 3 * b₂.1.2) / 4),
    ((b₁.2.1 + 3 * b₂.2.1) / 4, (b₁.2.2 + 3 * b₂.2.2) / 4))

private def tpOk (sx : ℚ) (ap : ℕ → ℚ × ℚ) (qs : ℕ → ℚ) (i j : ℕ) : Prop :=
  4 < q3DL (tVert sx ap qs i (tWt i j).1) (tVert sx ap qs j (tWt i j).2) ∨
    (1 + 4507 / 5000) ^ 2 <
      q3DL (tVert sx ap qs i 1)
        (q3Qt (tVert sx ap qs j 1) (tVert sx ap qs j 2)) ∨
    (1 + 4507 / 5000) ^ 2 <
      q3DL (tVert sx ap qs i 2)
        (q3Qt (tVert sx ap qs j 2) (tVert sx ap qs j 1))

private lemma tBdy_disjoint_of_ok {sx : ℚ} {ap : ℕ → ℚ × ℚ} {qs : ℕ → ℚ}
    (hok : ∀ i j : ℕ, i < j → j < 8 → tpOk sx ap qs i j) :
    Pairwise fun i j : Fin 8 => Disjoint (tBdy sx ap qs i) (tBdy sx ap qs j) := by
  have hmem_v : ∀ (i : Fin 8) (s : ℕ) {x : Space 2}, x ∈ tBdy sx ap qs i →
      ‖x - evQ3 (tVert sx ap qs i.1 s)‖ ≤ 1 := by
    intro i s x ⟨⟨h0, h1⟩, h2⟩
    by_cases hs0 : s = 0
    · subst hs0; simpa [Metric.mem_closedBall, dist_eq_norm] using h0
    · by_cases hs1 : s = 1
      · subst hs1; simpa [Metric.mem_closedBall, dist_eq_norm] using h1
      · have hveq : tVert sx ap qs i.1 s = tVert sx ap qs i.1 2 := by
          simp [tVert, hs0, hs1]
        rw [hveq]; simpa [Metric.mem_closedBall, dist_eq_norm] using h2
  have hquarter : ∀ {x a b₁ b₂ : Space 2}, ‖x - a‖ ≤ 1 → ‖x - b₁‖ ≤ 1 → ‖x - b₂‖ ≤ 1 →
      ‖b₁ - b₂‖ = 1 → (1 + 4507 / 5000 : ℝ) ^ 2 < ‖a - ((1 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂)‖ ^ 2 →
      False := by
    intro x a b₁ b₂ ha hb1 hb2 h12 hgt
    let m : Space 2 := (1 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂
    have hxm_sq : ‖x - m‖ ^ 2 ≤ 13 / 16 := by
      have hid : ‖x - m‖ ^ 2 = (1 / 4 : ℝ) * ‖x - b₁‖ ^ 2 + (3 / 4 : ℝ) * ‖x - b₂‖ ^ 2 -
          (3 / 16 : ℝ) * ‖b₁ - b₂‖ ^ 2 := by
        let u : Space 2 := x - b₁
        let v : Space 2 := x - b₂
        have hsub : x - m = (1 / 4 : ℝ) • u + (3 / 4 : ℝ) • v := by
          dsimp only [m, u, v]
          rw [smul_sub, smul_sub, ← add_sub_add_comm,
            show (1 / 4 : ℝ) • x + (3 / 4 : ℝ) • x = x by rw [← add_smul]; norm_num]
        have h12' : b₁ - b₂ = v - u := by dsimp only [u, v]; abel
        have h1 : ‖x - m‖ ^ 2 = ((1 / 4 : ℝ) * ‖u‖) ^ 2 +
            2 * ((1 / 4 : ℝ) * ((3 / 4 : ℝ) * inner ℝ u v)) + ((3 / 4 : ℝ) * ‖v‖) ^ 2 := by
          rw [hsub, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
          simp only [Real.norm_eq_abs, RCLike.conj_to_real]
          norm_num [abs_of_pos]
        have h2 : ‖b₁ - b₂‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ u v + ‖u‖ ^ 2 := by
          rw [h12', norm_sub_sq_real, real_inner_comm v u]
        change ‖x - m‖ ^ 2 = (1 / 4 : ℝ) * ‖u‖ ^ 2 + (3 / 4 : ℝ) * ‖v‖ ^ 2 -
          (3 / 16 : ℝ) * ‖b₁ - b₂‖ ^ 2
        linarith only [h1, h2]
      rw [hid, h12]
      have h1 : ‖x - b₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - b₁)]
      have h2 : ‖x - b₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - b₂)]
      linarith
    have hxm : ‖x - m‖ < 4507 / 5000 := by
      have : ‖x - m‖ ^ 2 < (4507 / 5000 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg (x - m)]
    have htri : ‖a - m‖ ≤ ‖x - a‖ + ‖x - m‖ := by
      rw [norm_sub_rev x a]; simpa using norm_add_le (a - x) (x - m)
    nlinarith [norm_nonneg (a - m)]
  have hb12_norm : ∀ j : Fin 8,
      ‖evQ3 (tVert sx ap qs j.1 1) - evQ3 (tVert sx ap qs j.1 2)‖ = 1 := by
    intro j
    by_cases hj : j.1 = 0
    · simp only [tVert, hj, ↓reduceIte, evQ3, pPt_sub]
      apply planePoint_unit; push_cast; norm_num
    · simp only [tVert, hj, ↓reduceIte, evQ3, pPt_sub]
      apply planePoint_unit
      let q : ℚ := if j.1 ≤ 4 then qs (j.1 - 1) else -qs (8 - j.1)
      have hpos : (0 : ℝ) < 1 + (q : ℝ) ^ 2 := by positivity
      change (((_ : ℚ) + (_ : ℚ) * Real.sqrt 3) - ((_ : ℚ) + (_ : ℚ) * Real.sqrt 3)) ^ 2 +
        (((_ : ℚ) + (_ : ℚ) * Real.sqrt 3) - ((_ : ℚ) + (_ : ℚ) * Real.sqrt 3)) ^ 2 = 1
      push_cast; dsimp [q] at hpos; field_simp [ne_of_gt hpos]; ring
  have hq_eval : ∀ b₁ b₂ : Q3Pt,
      evQ3 (q3Qt b₁ b₂) = (1 / 4 : ℝ) • evQ3 b₁ + (3 / 4 : ℝ) • evQ3 b₂ := by
    intro b₁ b₂; dsimp [q3Qt, evQ3]
    ext k; fin_cases k
    · simp [planePoint]; ring
    · simp [planePoint]; ring
  have hlt : ∀ i j : Fin 8, i < j → Disjoint (tBdy sx ap qs i) (tBdy sx ap qs j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    rcases hok i.1 j.1 hij j.2 with h4 | hq1 | hq2
    · have hgt : (4 : ℝ) < ‖evQ3 (tVert sx ap qs i.1 (tWt i.1 j.1).1) -
          evQ3 (tVert sx ap qs j.1 (tWt i.1 j.1).2)‖ ^ 2 :=
        lt_of_lt_of_le (by exact_mod_cast h4) (q3DL_le _ _)
      have h1 := hmem_v i (tWt i.1 j.1).1 hxi
      have h2 := hmem_v j (tWt i.1 j.1).2 hxj
      have htri : ‖evQ3 (tVert sx ap qs i.1 (tWt i.1 j.1).1) -
          evQ3 (tVert sx ap qs j.1 (tWt i.1 j.1).2)‖ ≤ 2 := by
        have := norm_sub_le (x - evQ3 (tVert sx ap qs j.1 (tWt i.1 j.1).2))
          (x - evQ3 (tVert sx ap qs i.1 (tWt i.1 j.1).1))
        rw [show (x - evQ3 (tVert sx ap qs j.1 (tWt i.1 j.1).2)) -
          (x - evQ3 (tVert sx ap qs i.1 (tWt i.1 j.1).1)) =
          evQ3 (tVert sx ap qs i.1 (tWt i.1 j.1).1) -
            evQ3 (tVert sx ap qs j.1 (tWt i.1 j.1).2) by abel] at this
        linarith
      nlinarith [norm_nonneg (evQ3 (tVert sx ap qs i.1 (tWt i.1 j.1).1) -
        evQ3 (tVert sx ap qs j.1 (tWt i.1 j.1).2))]
    · have hq1' : ((1 + 4507 / 5000 : ℝ)) ^ 2 <
          (q3DL (tVert sx ap qs i.1 1)
            (q3Qt (tVert sx ap qs j.1 1) (tVert sx ap qs j.1 2)) : ℝ) := by
        have : (((1 + 4507 / 5000 : ℚ) ^ 2 : ℚ) : ℝ) < _ := Rat.cast_lt.mpr hq1
        push_cast at this; exact this
      have hgt : (1 + 4507 / 5000 : ℝ) ^ 2 < ‖evQ3 (tVert sx ap qs i.1 1) -
          ((1 / 4 : ℝ) • evQ3 (tVert sx ap qs j.1 1) +
            (3 / 4 : ℝ) • evQ3 (tVert sx ap qs j.1 2))‖ ^ 2 := by
        rw [← hq_eval]; exact lt_of_lt_of_le hq1' (q3DL_le _ _)
      exact hquarter (hmem_v i 1 hxi) (hmem_v j 1 hxj) (hmem_v j 2 hxj) (hb12_norm j) hgt
    · have hq2' : ((1 + 4507 / 5000 : ℝ)) ^ 2 <
          (q3DL (tVert sx ap qs i.1 2)
            (q3Qt (tVert sx ap qs j.1 2) (tVert sx ap qs j.1 1)) : ℝ) := by
        have : (((1 + 4507 / 5000 : ℚ) ^ 2 : ℚ) : ℝ) < _ := Rat.cast_lt.mpr hq2
        push_cast at this; exact this
      have hgt : (1 + 4507 / 5000 : ℝ) ^ 2 < ‖evQ3 (tVert sx ap qs i.1 2) -
          ((1 / 4 : ℝ) • evQ3 (tVert sx ap qs j.1 2) +
            (3 / 4 : ℝ) • evQ3 (tVert sx ap qs j.1 1))‖ ^ 2 := by
        rw [← hq_eval]; exact lt_of_lt_of_le hq2' (q3DL_le _ _)
      exact hquarter (hmem_v i 2 hxi) (hmem_v j 2 hxj) (hmem_v j 1 hxj)
        (by rw [norm_sub_rev]; exact hb12_norm j) hgt
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private def ap1 : ℕ → ℚ × ℚ
  | 0 => (1403 / 2500, 0)
  | 1 => (3749 / 10000, 541 / 2500)
  | 2 => (-681 / 5000, 2227 / 5000)
  | _ => (-167 / 500, 1621 / 5000)

private def qs1 : ℕ → ℚ
  | 0 => 0 | 1 => 567 / 1000 | 2 => 527 / 500 | _ => 5111 / 1000

private def ap2 : ℕ → ℚ × ℚ
  | 0 => (1373 / 2500, 0)
  | 1 => (3837 / 10000, 551 / 2500)
  | 2 => (-67 / 500, 4381 / 10000)
  | _ => (-167 / 500, 319 / 1000)

private def qs2 : ℕ → ℚ
  | 0 => 0 | 1 => 287 / 500 | 2 => 527 / 500 | _ => 5083 / 1000

private def ap3 : ℕ → ℚ × ℚ
  | 0 => (2691 / 5000, 0)
  | 1 => (1953 / 5000, 451 / 2000)
  | 2 => (-669 / 5000, 2189 / 5000)
  | _ => (-3361 / 10000, 1577 / 5000)

private def qs3 : ℕ → ℚ
  | 0 => 0 | 1 => 291 / 500 | 2 => 527 / 500 | _ => 1263 / 250

private def ap4 : ℕ → ℚ × ℚ
  | 0 => (2301 / 5000, 0)
  | 1 => (3393 / 10000, 3109 / 10000)
  | 2 => (-799 / 10000, 1133 / 2500)
  | _ => (-1647 / 5000, 1607 / 5000)

private def qs4 : ℕ → ℚ
  | 0 => 0 | 1 => 503 / 1000 | 2 => 113 / 100 | _ => 2373 / 500

private lemma tpl1_pairs {i j : ℕ} (hij : i < j) (hj : j < 8) :
    tpOk (-251 / 5000) ap1 qs1 i j := by
  have hi : i < 7 := by omega
  interval_cases i <;> interval_cases j <;>
    (left; dsimp only [tWt]; norm_num [tVert, ap1, qs1]
     norm_num [q3DL]; norm_num [q3SqLb])

private lemma tpl2_pairs {i j : ℕ} (hij : i < j) (hj : j < 8) :
    tpOk (-207 / 5000) ap2 qs2 i j := by
  have hi : i < 7 := by omega
  interval_cases i <;> interval_cases j <;>
    (left; dsimp only [tWt]; norm_num [tVert, ap2, qs2]
     norm_num [q3DL]; norm_num [q3SqLb])

private lemma tpl3_pairs {i j : ℕ} (hij : i < j) (hj : j < 8) :
    tpOk (-377 / 10000) ap3 qs3 i j := by
  have hi : i < 7 := by omega
  interval_cases i <;> interval_cases j <;>
    (left; dsimp only [tWt]; norm_num [tVert, ap3, qs3]
     norm_num [q3DL]; norm_num [q3SqLb])

private lemma tpl4_pairs {i j : ℕ} (hij : i < j) (hj : j < 8) :
    tpOk (-21 / 500) ap4 qs4 i j := by
  have hi : i < 7 := by omega
  by_cases h3 : i = 0 ∧ j = 3
  · rcases h3 with ⟨rfl, rfl⟩; right; left
    norm_num [tVert, ap4, qs4]; norm_num [q3Qt, q3DL]; norm_num [q3SqLb]
  · by_cases h6 : i = 0 ∧ j = 6
    · rcases h6 with ⟨rfl, rfl⟩; right; right
      norm_num [tVert, ap4, qs4]; norm_num [q3Qt, q3DL]; norm_num [q3SqLb]
    · interval_cases i <;> interval_cases j <;>
        first | omega | (left; dsimp only [tWt]; norm_num [tVert, ap4, qs4]
                         norm_num [q3DL]; norm_num [q3SqLb])

private lemma antipodal_ylb {r r₁ r₂ μ py qy : ℝ} (h1r : 1 / 2 < 1 - r)
    (h1r1 : 1 / 2 < 1 - r₁) (h1r2 : 1 / 2 < 1 - r₂) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hr_comb : r = (1 - μ) * r₁ + μ * r₂)
    (hpy2 : 0 ≤ py - qy * r₂) (hpy1 : 0 ≤ py - qy * r₁)
    (hy_e1 : (py - qy * r₁) ^ 2 ≤ 1 - 1 / (4 * (1 - r₁) ^ 2))
    (hy_e2 : (py - qy * r₂) ^ 2 ≤ 1 - 1 / (4 * (1 - r₂) ^ 2))
    (hconc : ∀ {u₁ u₂ lam : ℝ}, |u₁| ≤ 1 → |u₂| ≤ 1 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * Real.sqrt (1 - u₁ ^ 2) + lam * Real.sqrt (1 - u₂ ^ 2) ≤
        Real.sqrt (1 - ((1 - lam) * u₁ + lam * u₂) ^ 2)) :
    py - qy * r ≤ (1 - r) * Real.sqrt (1 - (1 - 1 / (2 * (1 - r) ^ 2)) ^ 2) := by
  have heq : (1 - r) * Real.sqrt (1 - (1 - 1 / (2 * (1 - r) ^ 2)) ^ 2) =
      Real.sqrt (1 - (1 / (2 * (1 - r))) ^ 2) := by
    have hne : 1 - r ≠ 0 := by linarith
    have hid : (1 - r) ^ 2 * (1 - (1 - 1 / (2 * (1 - r) ^ 2)) ^ 2) =
        1 - (1 / (2 * (1 - r))) ^ 2 := by field_simp [hne]; ring
    rw [← hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [heq]
  have hz_conv : 1 / (2 * (1 - r)) ≤
      (1 - μ) * (1 / (2 * (1 - r₁))) + μ * (1 / (2 * (1 - r₂))) := by
    have hden : 0 < 2 * (1 - r) * (1 - r₁) * (1 - r₂) := by positivity
    have hid : ((1 - μ) * (1 / (2 * (1 - r₁))) + μ * (1 / (2 * (1 - r₂))) -
        1 / (2 * (1 - r))) * (2 * (1 - r) * (1 - r₁) * (1 - r₂)) =
        μ * (1 - μ) * (r₂ - r₁) ^ 2 := by
      have h0 : 1 - r ≠ 0 := by linarith
      have h1 : 1 - r₁ ≠ 0 := by linarith
      have h2 : 1 - r₂ ≠ 0 := by linarith
      field_simp [h0, h1, h2]; rw [hr_comb]; ring
    have hnn : 0 ≤ μ * (1 - μ) * (r₂ - r₁) ^ 2 :=
      mul_nonneg (mul_nonneg hμ0 (by linarith)) (sq_nonneg _)
    have h0 := nonneg_of_mul_nonneg_left (hid.symm ▸ hnn) hden; linarith only [h0]
  have hz1 : |1 / (2 * (1 - r₁))| ≤ 1 := abs_le.mpr
    ⟨by linarith [show (0 : ℝ) < 1 / (2 * (1 - r₁)) by positivity],
      (div_le_one (by linarith)).mpr (by linarith)⟩
  have hz2 : |1 / (2 * (1 - r₂))| ≤ 1 := abs_le.mpr
    ⟨by linarith [show (0 : ℝ) < 1 / (2 * (1 - r₂)) by positivity],
      (div_le_one (by linarith)).mpr (by linarith)⟩
  have h1 := hconc hz1 hz2 hμ0 hμ1
  have h2 : Real.sqrt (1 - ((1 - μ) * (1 / (2 * (1 - r₁))) + μ * (1 / (2 * (1 - r₂)))) ^ 2) ≤
      Real.sqrt (1 - (1 / (2 * (1 - r))) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) < 1 / (2 * (1 - r)) by positivity])
  have he1 : py - qy * r₁ ≤ Real.sqrt (1 - (1 / (2 * (1 - r₁))) ^ 2) := by
    rw [← Real.sqrt_sq hpy1, div_pow, mul_pow, one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_le_sqrt hy_e1
  have he2 : py - qy * r₂ ≤ Real.sqrt (1 - (1 / (2 * (1 - r₂))) ^ 2) := by
    rw [← Real.sqrt_sq hpy2, div_pow, mul_pow, one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_le_sqrt hy_e2
  have hlin : py - qy * r = (1 - μ) * (py - qy * r₁) + μ * (py - qy * r₂) := by rw [hr_comb]; ring
  nlinarith

private lemma antipodal_hlb {r r₁ r₂ μ ph qh : ℝ} (h1r : 1 / 2 < 1 - r)
    (h1r1 : 1 / 2 < 1 - r₁) (h1r2 : 1 / 2 < 1 - r₂) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hr_comb : r = (1 - μ) * r₁ + μ * r₂) (hph2 : 0 ≤ ph - qh * r₂) (hph1 : 0 ≤ ph - qh * r₁)
    (hh_e1 : (ph - qh * r₁) ^ 2 ≤ (1 - r₁) ^ 2 - 1 / 4)
    (hh_e2 : (ph - qh * r₂) ^ 2 ≤ (1 - r₂) ^ 2 - 1 / 4) :
    ph - qh * r ≤ (1 - r) * Real.sqrt ((1 + (1 - 1 / (2 * (1 - r) ^ 2))) / 2) := by
  have heq : (1 - r) * Real.sqrt ((1 + (1 - 1 / (2 * (1 - r) ^ 2))) / 2) =
      Real.sqrt ((1 - r) ^ 2 - 1 / 4) := by
    have hne : 1 - r ≠ 0 := by linarith
    have hid : (1 - r) ^ 2 * ((1 + (1 - 1 / (2 * (1 - r) ^ 2))) / 2) = (1 - r) ^ 2 - 1 / 4 := by
      field_simp [hne]; ring
    rw [← hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [heq]
  let s₁ : ℝ := Real.sqrt ((1 - r₁) ^ 2 - 1 / 4)
  let s₂ : ℝ := Real.sqrt ((1 - r₂) ^ 2 - 1 / 4)
  have hs1 : s₁ ^ 2 = (1 - r₁) ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
  have hs2 : s₂ ^ 2 = (1 - r₂) ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
  have hcs : s₁ * s₂ + 1 / 4 ≤ (1 - r₁) * (1 - r₂) := le_of_sq_le_sq (by
    have : ((1 - r₁) * (1 - r₂)) ^ 2 - (s₁ * s₂ + 1 / 4) ^ 2 = (s₁ - s₂) ^ 2 / 4 := by
      linear_combination -((1 - r₁) ^ 2) * hs2 - (s₂ ^ 2 + 1 / 4) * hs1
    linarith [sq_nonneg (s₁ - s₂)]) (by positivity)
  have hconc : (1 - μ) * s₁ + μ * s₂ ≤ Real.sqrt ((1 - r) ^ 2 - 1 / 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - μ) * s₁ + μ * s₂)]
    refine Real.sqrt_le_sqrt ?_
    have hid : (1 - r) ^ 2 - 1 / 4 - ((1 - μ) * s₁ + μ * s₂) ^ 2 =
        2 * μ * (1 - μ) * ((1 - r₁) * (1 - r₂) - s₁ * s₂ - 1 / 4) := by
      rw [hr_comb]; linear_combination -(1 - μ) ^ 2 * hs1 - μ ^ 2 * hs2
    have hnn : 0 ≤ 2 * μ * (1 - μ) * ((1 - r₁) * (1 - r₂) - s₁ * s₂ - 1 / 4) :=
      mul_nonneg (by nlinarith) (by linarith only [hcs])
    linarith only [hid, hnn]
  have he1 : ph - qh * r₁ ≤ s₁ := by rw [← Real.sqrt_sq hph1]; exact Real.sqrt_le_sqrt hh_e1
  have he2 : ph - qh * r₂ ≤ s₂ := by rw [← Real.sqrt_sq hph2]; exact Real.sqrt_le_sqrt hh_e2
  have hlin : ph - qh * r = (1 - μ) * (ph - qh * r₁) + μ * (ph - qh * r₂) := by rw [hr_comb]; ring
  nlinarith

private lemma sqrt_sub_conc {u₁ u₂ lam : ℝ}
    (hu1 : |u₁| ≤ 1) (hu2 : |u₂| ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * Real.sqrt (1 - u₁ ^ 2) + lam * Real.sqrt (1 - u₂ ^ 2) ≤
      Real.sqrt (1 - ((1 - lam) * u₁ + lam * u₂) ^ 2) := by
  have hs1 : 0 ≤ 1 - u₁ ^ 2 := by rcases abs_le.mp hu1 with ⟨h1, h2⟩; nlinarith
  have hs2 : 0 ≤ 1 - u₂ ^ 2 := by rcases abs_le.mp hu2 with ⟨h1, h2⟩; nlinarith
  rw [← Real.sqrt_sq (by positivity :
    0 ≤ (1 - lam) * Real.sqrt (1 - u₁ ^ 2) + lam * Real.sqrt (1 - u₂ ^ 2))]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.sq_sqrt hs1; have h2 := Real.sq_sqrt hs2
  have hdiff : 1 - ((1 - lam) * u₁ + lam * u₂) ^ 2 -
      ((1 - lam) * Real.sqrt (1 - u₁ ^ 2) + lam * Real.sqrt (1 - u₂ ^ 2)) ^ 2 =
      lam * (1 - lam) * ((u₁ - u₂) ^ 2 +
        (Real.sqrt (1 - u₁ ^ 2) - Real.sqrt (1 - u₂ ^ 2)) ^ 2) := by
    linear_combination -(1 - lam) * h1 - lam * h2
  have hnn : 0 ≤ lam * (1 - lam) * ((u₁ - u₂) ^ 2 +
      (Real.sqrt (1 - u₁ ^ 2) - Real.sqrt (1 - u₂ ^ 2)) ^ 2) :=
    mul_nonneg (mul_nonneg hl0 (by linarith)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith only [hdiff, hnn]

private lemma apex_mem_antip {G : Set (Space 2)} (hG : Convex ℝ G)
    {r r₁ r₂ c : ℝ} (hball : Metric.closedBall 0 r ⊆ G)
    (hr1 : r₁ ≤ r) (hr2 : r ≤ r₂) (hr1p : 0 < r₁) (hr2_lt : r₂ < 1 / 2)
    (hc_lo : 1 - 1 / (2 * (1 - r) ^ 2) ≤ c)
    (hc_hi : c ≤ -Real.sqrt ((1 + (1 - 1 / (2 * (1 - r) ^ 2))) / 2))
    {ax ay t rm py qy ph qh : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hax : ax < 0) (hay : 0 < ay) (hrm : rm < 1)
    (hpy2 : 0 ≤ py - qy * r₂) (hpy1 : 0 ≤ py - qy * r₁)
    (hy_e1 : (py - qy * r₁) ^ 2 ≤ 1 - 1 / (4 * (1 - r₁) ^ 2))
    (hy_e2 : (py - qy * r₂) ^ 2 ≤ 1 - 1 / (4 * (1 - r₂) ^ 2))
    (hph2 : 0 ≤ ph - qh * r₂) (hph1 : 0 ≤ ph - qh * r₁)
    (hh_e1 : (ph - qh * r₁) ^ 2 ≤ (1 - r₁) ^ 2 - 1 / 4)
    (hh_e2 : (ph - qh * r₂) ^ 2 ≤ (1 - r₂) ^ 2 - 1 / 4)
    (hq_lo : ∀ s, r₁ ≤ s → s ≤ r₂ →
      let qx := 1 + 1 / (2 * (1 - rm) ^ 2)
      let px := 1 - rm - 1 / (2 * (1 - rm)) + qx * rm
      ax ^ 2 + ay ^ 2 + t ^ 2 * (1 - s) ^ 2 -
        2 * t * (ax * (px - qx * s) + ay * (py - qy * s)) ≤ ((1 - t) * s) ^ 2)
    (hq_hi : ∀ s, r₁ ≤ s → s ≤ r₂ →
      ax ^ 2 + ay ^ 2 + t ^ 2 * (1 - s) ^ 2 -
        2 * t * (-ax * (ph - qh * s) + ay * (1 / 2)) ≤ ((1 - t) * s) ^ 2)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hP : planePoint ((1 - r) * c) (sgn * ((1 - r) * Real.sqrt (1 - c ^ 2))) ∈ G) :
    planePoint ax (sgn * ay) ∈ G := by
  have h1r : 1 / 2 < 1 - r := by linarith
  have h1r1 : 1 / 2 < 1 - r₁ := by linarith
  have h1r2 : 1 / 2 < 1 - r₂ := by linarith
  let clo : ℝ := 1 - 1 / (2 * (1 - r) ^ 2)
  let chi : ℝ := -Real.sqrt ((1 + clo) / 2)
  have hclo_gt : -1 < clo := by
    dsimp only [clo]
    have : 1 / (2 * (1 - r) ^ 2) < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hchi_neg : chi ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hconc_ip : min ((1 - r) * (ax * clo + ay * Real.sqrt (1 - clo ^ 2)))
      ((1 - r) * (ax * chi + ay * Real.sqrt (1 - chi ^ 2))) ≤
      (1 - r) * (ax * c + ay * Real.sqrt (1 - c ^ 2)) := by
    by_cases hcc : clo = chi
    · have hceq : c = clo := le_antisymm (hcc ▸ hc_hi) hc_lo
      rw [hceq, hcc, min_self]
    · have hlt : clo < chi := lt_of_le_of_ne (le_trans hc_lo hc_hi) hcc
      let lam : ℝ := (c - clo) / (chi - clo)
      have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hl1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hc_comb : (1 - lam) * clo + lam * chi = c := by
        dsimp only [lam]; field_simp [show chi - clo ≠ 0 by linarith]; ring
      have hclo_le1 : clo ≤ 1 := by
        have : 0 ≤ 1 / (2 * (1 - r) ^ 2) := by positivity
        dsimp only [clo]; linarith
      have hchi_abs : |chi| ≤ 1 := by
        have h1 : Real.sqrt ((1 + clo) / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        exact abs_le.mpr ⟨neg_le_neg h1, hchi_neg.trans zero_le_one⟩
      have hsc := sqrt_sub_conc (abs_le.mpr ⟨by linarith, hclo_le1⟩) hchi_abs hl0 hl1
      rw [hc_comb] at hsc
      have hcomb : (1 - lam) * (ax * clo + ay * Real.sqrt (1 - clo ^ 2)) +
          lam * (ax * chi + ay * Real.sqrt (1 - chi ^ 2)) ≤
          ax * c + ay * Real.sqrt (1 - c ^ 2) := by
        have hay_sc : ay * ((1 - lam) * Real.sqrt (1 - clo ^ 2) +
            lam * Real.sqrt (1 - chi ^ 2)) ≤ ay * Real.sqrt (1 - c ^ 2) :=
          mul_le_mul_of_nonneg_left hsc hay.le
        have hax_eq : (1 - lam) * (ax * clo) + lam * (ax * chi) = ax * c := by
          rw [← hc_comb]; ring
        linarith
      have hmin : min (ax * clo + ay * Real.sqrt (1 - clo ^ 2))
          (ax * chi + ay * Real.sqrt (1 - chi ^ 2)) ≤
          ax * c + ay * Real.sqrt (1 - c ^ 2) := by
        let m₀ : ℝ := min (ax * clo + ay * Real.sqrt (1 - clo ^ 2))
          (ax * chi + ay * Real.sqrt (1 - chi ^ 2))
        have hm1 : (1 - lam) * m₀ ≤ (1 - lam) * (ax * clo + ay * Real.sqrt (1 - clo ^ 2)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hl1)
        have hm2 : lam * m₀ ≤ lam * (ax * chi + ay * Real.sqrt (1 - chi ^ 2)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hl0
        have hms : (1 - lam) * m₀ + lam * m₀ = m₀ := by ring
        exact le_trans (by linarith) hcomb
      rw [← mul_min_of_nonneg _ _ (by linarith)]
      exact mul_le_mul_of_nonneg_left hmin (by linarith)
  obtain ⟨μ, hμ0, hμ1, hr_comb⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ r = (1 - μ) * r₁ + μ * r₂ := by
    by_cases h12 : r₁ = r₂
    · exact ⟨0, le_rfl, zero_le_one, by simp; linarith⟩
    · have hlt : r₁ < r₂ := lt_of_le_of_ne (le_trans hr1 hr2) h12
      refine ⟨(r - r₁) / (r₂ - r₁), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      field_simp [show r₂ - r₁ ≠ 0 by linarith]; ring
  let qx : ℝ := 1 + 1 / (2 * (1 - rm) ^ 2)
  let px : ℝ := 1 - rm - 1 / (2 * (1 - rm)) + qx * rm
  have hx_ub : (1 - r) * clo ≤ px - qx * r := by
    have hdiff : px - qx * r - (1 - r) * clo =
        (r - rm) ^ 2 / (2 * (1 - r) * (1 - rm) ^ 2) := by
      dsimp only [px, qx, clo]
      field_simp [show 1 - r ≠ 0 by linarith, show 1 - rm ≠ 0 by linarith]; ring
    have hnn : 0 ≤ (r - rm) ^ 2 / (2 * (1 - r) * (1 - rm) ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hy_lb : py - qy * r ≤ (1 - r) * Real.sqrt (1 - clo ^ 2) :=
    antipodal_ylb h1r h1r1 h1r2 hμ0 hμ1 hr_comb hpy2 hpy1 hy_e1 hy_e2 sqrt_sub_conc
  have hh_lb : ph - qh * r ≤ -((1 - r) * chi) := by
    dsimp only [chi, clo]; rw [mul_neg, neg_neg]
    exact antipodal_hlb h1r h1r1 h1r2 hμ0 hμ1 hr_comb hph2 hph1 hh_e1 hh_e2
  have hhi_y : (1 - r) * Real.sqrt (1 - chi ^ 2) = 1 / 2 := by
    have hne : 1 - r ≠ 0 := by linarith
    have hc2 : chi ^ 2 = (1 + clo) / 2 := by
      dsimp only [chi]; rw [neg_sq, Real.sq_sqrt (by linarith)]
    have hid : (1 - r) ^ 2 * (1 - chi ^ 2) = (1 / 2 : ℝ) ^ 2 := by
      rw [hc2]; dsimp only [clo]; field_simp [hne]; ring
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - r), ← Real.sqrt_mul (sq_nonneg _), hid,
      Real.sqrt_sq (by norm_num)]
  have hdist_sq : ax ^ 2 + ay ^ 2 + t ^ 2 * (1 - r) ^ 2 -
      2 * t * ((1 - r) * (ax * c + ay * Real.sqrt (1 - c ^ 2))) ≤ ((1 - t) * r) ^ 2 := by
    rcases min_cases ((1 - r) * (ax * clo + ay * Real.sqrt (1 - clo ^ 2)))
      ((1 - r) * (ax * chi + ay * Real.sqrt (1 - chi ^ 2))) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hconc_ip
      have h1a := mul_le_mul_of_nonpos_left hx_ub hax.le
      have h1b := mul_le_mul_of_nonneg_left hy_lb hay.le
      have h1e : (1 - r) * (ax * clo + ay * Real.sqrt (1 - clo ^ 2)) =
          ax * ((1 - r) * clo) + ay * ((1 - r) * Real.sqrt (1 - clo ^ 2)) := by ring
      have h1m := mul_le_mul_of_nonneg_left (show ax * (px - qx * r) + ay * (py - qy * r) ≤
        (1 - r) * (ax * c + ay * Real.sqrt (1 - c ^ 2)) by linarith only [h1a, h1b, h1e, hconc_ip])
        (show 0 ≤ 2 * t by linarith only [ht0])
      linarith only [h1m, hq_lo r hr1 hr2]
    · rw [hm] at hconc_ip
      have h1a := mul_le_mul_of_nonneg_left hh_lb (show 0 ≤ -ax by linarith only [hax])
      have h1e : (1 - r) * (ax * chi + ay * Real.sqrt (1 - chi ^ 2)) =
          -ax * -((1 - r) * chi) + ay * ((1 - r) * Real.sqrt (1 - chi ^ 2)) := by ring
      rw [hhi_y] at h1e
      have h1m := mul_le_mul_of_nonneg_left (show -ax * (ph - qh * r) + ay * (1 / 2) ≤
        (1 - r) * (ax * c + ay * Real.sqrt (1 - c ^ 2)) by linarith only [h1a, h1e, hconc_ip])
        (show 0 ≤ 2 * t by linarith only [ht0])
      linarith only [h1m, hq_hi r hr1 hr2]
  let P : Space 2 := planePoint ((1 - r) * c) (sgn * ((1 - r) * Real.sqrt (1 - c ^ 2)))
  let z : Space 2 := (1 - t)⁻¹ • (planePoint ax (sgn * ay) - t • P)
  have hz_ball : z ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hcs1 : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
      have hc1 : 0 ≤ 1 + c := by linarith only [hclo_gt, hc_lo]
      have hc2 : 0 ≤ 1 - c := by linarith only [hc_hi, hchi_neg]
      have h1c : 0 ≤ 1 - c ^ 2 := by
        linarith only [mul_nonneg hc1 hc2, show (1 + c) * (1 - c) = 1 - c ^ 2 by ring]
      rw [Real.sq_sqrt h1c]; ring
    have hnum : ‖planePoint ax (sgn * ay) - t • P‖ ^ 2 ≤ ((1 - t) * r) ^ 2 := by
      dsimp only [P]; rw [pPt_smul, pPt_sub, pPt_norm_sq]
      have hexp : (ax - t * ((1 - r) * c)) ^ 2 +
          (sgn * ay - t * (sgn * ((1 - r) * Real.sqrt (1 - c ^ 2)))) ^ 2 =
          ax ^ 2 + ay ^ 2 + t ^ 2 * (1 - r) ^ 2 -
            2 * t * ((1 - r) * (ax * c + ay * Real.sqrt (1 - c ^ 2))) := by
        linear_combination (ay ^ 2 - 2 * t * (1 - r) * ay * Real.sqrt (1 - c ^ 2) +
          t ^ 2 * (1 - r) ^ 2 * Real.sqrt (1 - c ^ 2) ^ 2) * hsgn2 +
          t ^ 2 * (1 - r) ^ 2 * hcs1
      linarith
    have ht1p : 0 < 1 - t := by linarith only [ht1]
    have hrp : 0 < r := lt_of_lt_of_le hr1p hr1
    have hnorm : ‖planePoint ax (sgn * ay) - t • P‖ ≤ (1 - t) * r :=
      le_of_sq_le_sq hnum (mul_nonneg ht1p.le hrp.le)
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht1p.le), inv_mul_le_iff₀ ht1p]
  have hcomb : (1 - t) • z + t • P = planePoint ax (sgn * ay) := by
    dsimp only [z]; rw [smul_inv_smul₀ (by linarith only [ht1])]; abel
  rw [← hcomb]; exact hG (hball hz_ball) hP (by linarith only [ht1]) ht0.le (by ring)

private lemma concave_quad_le {A B C r₁ r₂ s : ℝ} (hA : A < 0) (h1 : r₁ ≤ s) (h2 : s ≤ r₂)
    (he : (2 * A * r₁ + B ≤ 0 ∧ A * r₁ ^ 2 + B * r₁ + C ≤ 0) ∨
      (0 ≤ 2 * A * r₂ + B ∧ A * r₂ ^ 2 + B * r₂ + C ≤ 0)) :
    A * s ^ 2 + B * s + C ≤ 0 := by
  rcases he with ⟨hd, hv⟩ | ⟨hd, hv⟩
  · have hid : A * s ^ 2 + B * s + C - (A * r₁ ^ 2 + B * r₁ + C) =
        (s - r₁) * (A * (s + r₁) + B) := by ring
    have hnp : (s - r₁) * (A * (s + r₁) + B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    linarith
  · have hid : A * r₂ ^ 2 + B * r₂ + C - (A * s ^ 2 + B * s + C) =
        (r₂ - s) * (A * (s + r₂) + B) := by ring
    have hnn : 0 ≤ (r₂ - s) * (A * (s + r₂) + B) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

private def quadEndOk (A B C r₁ r₂ : ℝ) : Prop :=
  (2 * A * r₁ + B ≤ 0 ∧ A * r₁ ^ 2 + B * r₁ + C ≤ 0) ∨
    (0 ≤ 2 * A * r₂ + B ∧ A * r₂ ^ 2 + B * r₂ + C ≤ 0)

private lemma apex_antip_cert {G : Set (Space 2)} (hG : Convex ℝ G)
    {r r₁ r₂ : ℝ} (hball : Metric.closedBall 0 r ⊆ G) (hr1 : r₁ ≤ r) (hr2 : r ≤ r₂)
    (hcsgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∃ c : ℝ,
      1 - 1 / (2 * (1 - r) ^ 2) ≤ c ∧
      c ≤ -Real.sqrt ((1 + (1 - 1 / (2 * (1 - r) ^ 2))) / 2) ∧
      planePoint ((1 - r) * c) (sgn * ((1 - r) * Real.sqrt (1 - c ^ 2))) ∈ G)
    (ax ay t rm py qy ph qh sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1)
    (hok : 0 < r₁ ∧ r₂ < 1 / 2 ∧ 0 < t ∧ t < 1 / 2 ∧ ax < 0 ∧ 0 < ay ∧ rm < 1 ∧
      0 ≤ py - qy * r₂ ∧ 0 ≤ py - qy * r₁ ∧
      (py - qy * r₁) ^ 2 ≤ 1 - 1 / (4 * (1 - r₁) ^ 2) ∧
      (py - qy * r₂) ^ 2 ≤ 1 - 1 / (4 * (1 - r₂) ^ 2) ∧
      0 ≤ ph - qh * r₂ ∧ 0 ≤ ph - qh * r₁ ∧
      (ph - qh * r₁) ^ 2 ≤ (1 - r₁) ^ 2 - 1 / 4 ∧
      (ph - qh * r₂) ^ 2 ≤ (1 - r₂) ^ 2 - 1 / 4 ∧
      quadEndOk (2 * t - 1) (-2 * t ^ 2 + 2 * t * (ax * (1 + 1 / (2 * (1 - rm) ^ 2)) + ay * qy))
        (ax ^ 2 + ay ^ 2 + t ^ 2 - 2 * t * (ax * (1 - rm - 1 / (2 * (1 - rm)) +
          (1 + 1 / (2 * (1 - rm) ^ 2)) * rm) + ay * py)) r₁ r₂ ∧
      quadEndOk (2 * t - 1) (-2 * t ^ 2 + 2 * t * (-ax * qh))
        (ax ^ 2 + ay ^ 2 + t ^ 2 - 2 * t * (-ax * ph + ay * (1 / 2))) r₁ r₂ := by
          norm_num [quadEndOk]) :
    planePoint ax (sgn * ay) ∈ G := by
  rcases hcsgn sgn hs with ⟨c, hc1, hc2, hP⟩
  rcases hok with ⟨hr1p, hr2l, ht0, ht1, hax, hay, hrm, h1, h2, h3, h4, h5, h6, h7, h8, hql, hqh⟩
  have hA : 2 * t - 1 < 0 := by linarith
  exact apex_mem_antip hG hball hr1 hr2 hr1p hr2l hc1 hc2 ht0 ht1 hax hay hrm
    h1 h2 h3 h4 h5 h6 h7 h8
    (fun s hs1 hs2 => by linarith [concave_quad_le hA hs1 hs2 hql])
    (fun s hs1 hs2 => by linarith [concave_quad_le hA hs1 hs2 hqh]) hs hP

private lemma tBdy_zero_mem {sx : ℚ} {ap : ℕ → ℚ × ℚ} {qs : ℕ → ℚ}
    (hsx : |(sx : ℝ)| ≤ 1 / 10) : (0 : Space 2) ∈ tBdy sx ap qs 0 := by
  have hs3_hi : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17321 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsx1 := (abs_le.mp hsx).1; have hsx2 := (abs_le.mp hsx).2
  have hpt : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      (0 : Space 2) ∈ Metric.closedBall (planePoint x y) 1 := fun x y h => by
    rw [Metric.mem_closedBall, dist_zero_left]
    exact le_of_sq_le_sq (by rw [pPt_norm_sq]; linarith) zero_le_one
  dsimp only [tBdy, tVert, evQ3]; norm_num
  exact ⟨⟨hpt _ _ (by nlinarith [Real.sqrt_nonneg 3, hs3_hi]),
    hpt _ _ (by nlinarith [Real.sqrt_nonneg 3, hs3_hi])⟩,
    hpt _ _ (by nlinarith [Real.sqrt_nonneg 3, hs3_hi])⟩

private lemma tBdy_apex_mem (s : ℚ) (a : ℕ → ℚ × ℚ) (qv : ℕ → ℚ) (i : Fin 8) (hi : i.1 ≠ 0) :
    evQ3 (tVert s a qv i.1 0) ∈ tBdy s a qv i := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let q : ℚ := if i.1 ≤ 4 then qv (i.1 - 1) else -qv (8 - i.1)
  let ux : ℝ := ((1 - q ^ 2) / (1 + q ^ 2) : ℚ)
  let uy : ℝ := (2 * q / (1 + q ^ 2) : ℚ)
  have hpos : (0 : ℝ) < 1 + (q : ℝ) ^ 2 := by positivity
  have hunit : ux ^ 2 + uy ^ 2 = 1 := by dsimp [ux, uy]; push_cast; field_simp [ne_of_gt hpos]; ring
  refine ⟨⟨by simp [Metric.mem_closedBall], ?_⟩, ?_⟩ <;>
    rw [Metric.mem_closedBall, dist_eq_norm]
  · have hsub : evQ3 (tVert s a qv i.1 0) - evQ3 (tVert s a qv i.1 1) =
        planePoint (-(uy / 2 + ux / 2 * Real.sqrt 3)) (-(-ux / 2 + uy / 2 * Real.sqrt 3)) := by
      simp only [tVert, hi, ↓reduceIte, evQ3, pPt_sub, q, ux, uy]
      ext k; fin_cases k
      · simp [planePoint]; ring
      · simp [planePoint]; ring
    have hsq : ‖evQ3 (tVert s a qv i.1 0) - evQ3 (tVert s a qv i.1 1)‖ ^ 2 = 1 := by
      rw [hsub, pPt_norm_sq]; linear_combination (ux ^ 2 + uy ^ 2) / 4 * hs3 + hunit
    nlinarith [norm_nonneg (evQ3 (tVert s a qv i.1 0) - evQ3 (tVert s a qv i.1 1))]
  · have hsub : evQ3 (tVert s a qv i.1 0) - evQ3 (tVert s a qv i.1 2) =
        planePoint (-(-uy / 2 + ux / 2 * Real.sqrt 3)) (-(ux / 2 + uy / 2 * Real.sqrt 3)) := by
      simp only [tVert, hi, ↓reduceIte, evQ3, pPt_sub, q, ux, uy]
      ext k; fin_cases k
      · simp [planePoint]; ring
      · simp [planePoint]; ring
    have hsq : ‖evQ3 (tVert s a qv i.1 0) - evQ3 (tVert s a qv i.1 2)‖ ^ 2 = 1 := by
      rw [hsub, pPt_norm_sq]; linear_combination (ux ^ 2 + uy ^ 2) / 4 * hs3 + hunit
    nlinarith [norm_nonneg (evQ3 (tVert s a qv i.1 0) - evQ3 (tVert s a qv i.1 2))]

private lemma tpl_meet_all {G : Set (Space 2)} (hG : Convex ℝ G)
    {r r₁ r₂ : ℝ} (hball : Metric.closedBall 0 r ⊆ G)
    (hr1 : r₁ ≤ r) (hr2 : r ≤ r₂) (hr1p : 0 < r₁) (hr2_lt : r₂ < 1 / 2)
    (hP0 : planePoint (1 - r) 0 ∈ G)
    {sx : ℚ} {ap : ℕ → ℚ × ℚ} {qs : ℕ → ℚ}
    (hsx : |(sx : ℝ)| ≤ 1 / 10)
    (hk0 : (ap 0).2 = 0 ∧ 0 ≤ ((ap 0).1 : ℝ) ∧ ((ap 0).1 : ℝ) ≤ 1 - r₂)
    {t₁ : ℝ} (ht1 : 0 < t₁ ∧ t₁ < 1 / 2 ∧
      (2 * t₁ - 1) * (2 * r₁) - 2 * t₁ ^ 2 + 2 * t₁ * ((ap 1).1 : ℝ) ≤ 0 ∧
      (((ap 1).1 : ℝ) - t₁ * (1 - r₁)) ^ 2 + ((ap 1).2 : ℝ) ^ 2 ≤ ((1 - t₁) * r₁) ^ 2)
    (hk2 : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      planePoint ((ap 2).1 : ℝ) (sgn * ((ap 2).2 : ℝ)) ∈ G)
    (hk3 : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      planePoint ((ap 3).1 : ℝ) (sgn * ((ap 3).2 : ℝ)) ∈ G) :
    ∀ i : Fin 8, (tBdy sx ap qs i ∩ G).Nonempty := by
  have h0_in := tBdy_zero_mem (ap := ap) (qs := qs) hsx
  have hap_in_self := tBdy_apex_mem
  have hk1_mem : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      planePoint ((ap 1).1 : ℝ) (sgn * ((ap 1).2 : ℝ)) ∈ G := by
    intro sgn hsgn
    rcases ht1 with ⟨ht1_0, ht1_1, hslope, hend⟩
    have hq : (((ap 1).1 : ℝ) - t₁ * (1 - r)) ^ 2 + ((ap 1).2 : ℝ) ^ 2 ≤ ((1 - t₁) * r) ^ 2 := by
      have := concave_quad_le (A := 2 * t₁ - 1)
        (B := -2 * t₁ ^ 2 + 2 * t₁ * ((ap 1).1 : ℝ))
        (C := (((ap 1).1 : ℝ) - t₁) ^ 2 + ((ap 1).2 : ℝ) ^ 2)
        (by linarith) hr1 hr2 (Or.inl ⟨by linarith, by linarith⟩)
      linarith
    let z : Space 2 := (1 - t₁)⁻¹ •
      (planePoint ((ap 1).1 : ℝ) (sgn * ((ap 1).2 : ℝ)) - t₁ • planePoint (1 - r) 0)
    have hz : z ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_le_iff₀ (by linarith)]
      have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hsq : ‖planePoint ((ap 1).1 : ℝ) (sgn * ((ap 1).2 : ℝ)) -
          t₁ • planePoint (1 - r) 0‖ ≤ (1 - t₁) * r :=
        le_of_sq_le_sq (by
          rw [pPt_smul, pPt_sub, pPt_norm_sq, mul_zero, sub_zero, mul_pow,
            hsgn2, one_mul]
          exact hq) (mul_nonneg (by linarith) (by linarith))
      exact hsq
    have hcomb : (1 - t₁) • z + t₁ • planePoint (1 - r) 0 =
        planePoint ((ap 1).1 : ℝ) (sgn * ((ap 1).2 : ℝ)) := by
      dsimp [z]; rw [smul_inv_smul₀ (by linarith)]; abel
    rw [← hcomb]; exact hG (hball hz) hP0 (by linarith) ht1_0.le (by ring)
  have h0G : (0 : Space 2) ∈ G := hball (by simp [Metric.mem_closedBall]; linarith)
  intro i
  fin_cases i
  · exact ⟨0, h0_in, h0G⟩
  · refine ⟨evQ3 (tVert sx ap qs 1 0), hap_in_self sx ap qs 1 (by norm_num), ?_⟩
    simp only [tVert, evQ3, hk0.1]; norm_num
    let μ : ℝ := ((ap 0).1 : ℝ) / (1 - r)
    have hμ0 : 0 ≤ μ := div_nonneg hk0.2.1 (by linarith)
    have hμ1 : μ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hk0.2.2])
    have : planePoint ((ap 0).1 : ℝ) 0 = (1 - μ) • (0 : Space 2) + μ • planePoint (1 - r) 0 := by
      rw [smul_zero, zero_add, pPt_smul, mul_zero]; congr 1
      dsimp [μ]; exact (div_mul_cancel₀ _ (by linarith)).symm
    rw [this]; exact hG h0G hP0 (by linarith) hμ0 (by ring)
  · refine ⟨evQ3 (tVert sx ap qs 2 0), hap_in_self sx ap qs 2 (by norm_num), ?_⟩
    simpa [tVert, evQ3] using hk1_mem 1 (Or.inl rfl)
  · refine ⟨evQ3 (tVert sx ap qs 3 0), hap_in_self sx ap qs 3 (by norm_num), ?_⟩
    simpa [tVert, evQ3] using hk2 1 (Or.inl rfl)
  · refine ⟨evQ3 (tVert sx ap qs 4 0), hap_in_self sx ap qs 4 (by norm_num), ?_⟩
    simpa [tVert, evQ3] using hk3 1 (Or.inl rfl)
  · refine ⟨evQ3 (tVert sx ap qs 5 0), hap_in_self sx ap qs 5 (by norm_num), ?_⟩
    have : evQ3 (tVert sx ap qs 5 0) = planePoint ((ap 3).1 : ℝ) (-1 * ((ap 3).2 : ℝ)) := by
      simp [tVert, evQ3]
    rw [this]; exact hk3 (-1) (Or.inr rfl)
  · refine ⟨evQ3 (tVert sx ap qs 6 0), hap_in_self sx ap qs 6 (by norm_num), ?_⟩
    have : evQ3 (tVert sx ap qs 6 0) = planePoint ((ap 2).1 : ℝ) (-1 * ((ap 2).2 : ℝ)) := by
      simp [tVert, evQ3]
    rw [this]; exact hk2 (-1) (Or.inr rfl)
  · refine ⟨evQ3 (tVert sx ap qs 7 0), hap_in_self sx ap qs 7 (by norm_num), ?_⟩
    have : evQ3 (tVert sx ap qs 7 0) = planePoint ((ap 1).1 : ℝ) (-1 * ((ap 1).2 : ℝ)) := by
      simp [tVert, evQ3]
    rw [this]; exact hk1_mem (-1) (Or.inr rfl)

/-- Universal planar lower bound and central-body invariance: for EVERY planar body `F` of constant
width `1`, there exist `8` strictly pairwise disjoint congruent Reuleaux triangles of constant
width `1` that all intersect `F`. -/
theorem universal_eight_congruent_reuleaux_touching (F : Set (Space 2))
    (hF : IsConstantWidthOne 2 F) :
    ∃ Fs : Fin 8 → Set (Space 2),
      IsDisjointTouching 2 8 F Fs ∧ ∀ i, AreCongruent 2 (Fs i) reuleauxTriangle := by
  obtain ⟨e, r, hr_lo, hr_hi, hball, h3c⟩ := p3Antp hF
  have hs3_hi : Real.sqrt 3 < (17320509 : ℝ) / 10000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320509 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_min : (422649 : ℝ) / 1000000 ≤ r := by
    have : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 := by
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    linarith
  let G : Set (Space 2) := e '' F
  have hGcv : Convex ℝ G := (isConstantWidthOne_isometry hF e).2.2.1
  suffices hG : ∃ Gs : Fin 8 → Set (Space 2),
      IsDisjointTouching 2 8 G Gs ∧ ∀ i, AreCongruent 2 (Gs i) reuleauxTriangle by
    rcases hG with ⟨Gs, ⟨hcw, hdisj, hmeet⟩, hcongr⟩
    refine ⟨fun i => e.symm '' Gs i, ⟨fun i => isConstantWidthOne_isometry (hcw i) e.symm,
      fun i j hij => Set.disjoint_image_of_injective e.symm.injective (hdisj hij),
      fun i => ?_⟩, fun i => ?_⟩
    · rcases hmeet i with ⟨y, hyG, ⟨x, hxF, rfl⟩⟩
      exact ⟨x, ⟨e x, hyG, e.symm_apply_apply x⟩, hxF⟩
    · rcases hcongr i with ⟨f, hf⟩
      refine ⟨e.trans f, ?_⟩
      rw [← hf]; ext y; simp [Set.mem_image]
  have hpull : ∀ (sx : ℚ) (ap : ℕ → ℚ × ℚ) (qs : ℕ → ℚ),
      (∀ i j, i < j → j < 8 → tpOk sx ap qs i j) →
      (∀ i : Fin 8, (tBdy sx ap qs i ∩ G).Nonempty) →
      ∃ Gs : Fin 8 → Set (Space 2),
        IsDisjointTouching 2 8 G Gs ∧ ∀ i, AreCongruent 2 (Gs i) reuleauxTriangle :=
    fun sx ap qs hp hm => ⟨tBdy sx ap qs,
      ⟨fun i => (tBdy_cw_congr sx ap qs i).1, tBdy_disjoint_of_ok hp, hm⟩,
      fun i => (tBdy_cw_congr sx ap qs i).2⟩
  by_cases h461 : (461 : ℝ) / 1000 ≤ r
  · refine hpull (-21 / 500) ap4 qs4 (fun i j => tpl4_pairs) fun i => ?_
    have h0_in : (0 : Space 2) ∈ tBdy (-21 / 500) ap4 qs4 0 :=
      tBdy_zero_mem (by norm_num [abs_le])
    have hap_self := tBdy_apex_mem (-21 / 500) ap4 qs4
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨0, h0_in, hball (by simp [Metric.mem_closedBall]; linarith)⟩
    · refine ⟨evQ3 (tVert (-21 / 500) ap4 qs4 i.1 0),
        hap_self i (Fin.val_ne_of_ne hi0), hball ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖evQ3 (tVert (-21 / 500) ap4 qs4 i.1 0)‖ ^ 2 ≤ (461 / 1000 : ℝ) ^ 2 := by
        fin_cases i <;> [exact absurd rfl hi0; skip; skip; skip; skip; skip; skip; skip] <;>
          norm_num [tVert, evQ3, pPt_norm_sq, ap4]
      nlinarith [norm_nonneg (evQ3 (tVert (-21 / 500) ap4 qs4 i.1 0))]
  · push Not at h461
    obtain ⟨c₁, c₂, hc1_lo, hc1_hi, hc2_lo, hc2_hi, hP0, hP1, hP2⟩ := h3c (by linarith)
    have hcsgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∃ c : ℝ,
        1 - 1 / (2 * (1 - r) ^ 2) ≤ c ∧
        c ≤ -Real.sqrt ((1 + (1 - 1 / (2 * (1 - r) ^ 2))) / 2) ∧
        planePoint ((1 - r) * c) (sgn * ((1 - r) * Real.sqrt (1 - c ^ 2))) ∈ G := by
      rintro _ (rfl | rfl)
      · exact ⟨c₁, hc1_lo, hc1_hi, by rw [one_mul]; exact hP1⟩
      · exact ⟨c₂, hc2_lo, hc2_hi, by rw [neg_one_mul]; exact hP2⟩
    by_cases h438 : r ≤ 219 / 500
    · exact hpull (-251 / 5000) ap1 qs1 (fun _ _ => tpl1_pairs)
        (tpl_meet_all (ap := ap1) hGcv hball hr_min h438 (by norm_num) (by norm_num) hP0
          (by norm_num [abs_le]) (by norm_num [ap1]) (t₁ := 6 / 25) (by norm_num [ap1])
          (fun sgn hs => by
            simpa only [ap1, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using apex_antip_cert
              hGcv hball hr_min h438 hcsgn (-681 / 5000) (2227 / 5000) (9 / 20) (4303 / 10000)
              (1061 / 625) (28337 / 10000) (731 / 625) (10423 / 5000) sgn hs)
          (fun sgn hs => by
            simpa only [ap1, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using apex_antip_cert
              hGcv hball hr_min h438 hcsgn (-167 / 500) (1621 / 5000) (9 / 20) (4303 / 10000)
              (1061 / 625) (28337 / 10000) (731 / 625) (10423 / 5000) sgn hs))
    · push Not at h438
      by_cases h450 : r ≤ 9 / 20
      · exact hpull (-207 / 5000) ap2 qs2 (fun _ _ => tpl2_pairs)
          (tpl_meet_all (ap := ap2) hGcv hball h438.le h450 (by norm_num) (by norm_num) hP0
            (by norm_num [abs_le]) (by norm_num [ap2]) (t₁ := 19 / 100) (by norm_num [ap2])
            (fun sgn hs => by
              simpa only [ap2, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using apex_antip_cert
                hGcv hball h438.le h450 hcsgn (-67 / 500) (4381 / 10000) (7 / 25) (111 / 250)
                (3833 / 2000) (16667 / 5000) (12603 / 10000) (22917 / 10000) sgn hs)
            (fun sgn hs => by
              simpa only [ap2, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using apex_antip_cert
                hGcv hball h438.le h450 hcsgn (-167 / 500) (319 / 1000) (17 / 50) (111 / 250)
                (3833 / 2000) (16667 / 5000) (12603 / 10000) (22917 / 10000) sgn hs))
      · push Not at h450
        exact hpull (-377 / 10000) ap3 qs3 (fun _ _ => tpl3_pairs)
          (tpl_meet_all (ap := ap3) hGcv hball h450.le h461.le (by norm_num) (by norm_num) hP0
            (by norm_num [abs_le]) (by norm_num [ap3]) (t₁ := 3 / 25) (by norm_num [ap3])
            (fun sgn hs => by
              simpa only [ap3, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using apex_antip_cert
                hGcv hball h450.le h461.le hcsgn (-669 / 5000) (2189 / 5000) (23 / 100)
                (911 / 2000) (5449 / 2500) (19591 / 5000) (1713 / 1250) (6341 / 2500) sgn hs)
            (fun sgn hs => by
              simpa only [ap3, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using apex_antip_cert
                hGcv hball h450.le h461.le hcsgn (-3361 / 10000) (1577 / 5000) (31 / 100)
                (911 / 2000) (5449 / 2500) (19591 / 5000) (1713 / 1250) (6341 / 2500) sgn hs))

/-! ### Section 7: Sharp planar upper bound `N^{int}(2) <= 8` and main theorems -/

private lemma pi_gt6 : (392699 / 125000 : ℝ) < Real.pi := by
  have := Real.pi_gt_d6; norm_num at this ⊢; exact this

private lemma pi_lt6 : Real.pi < (3141593 / 1000000 : ℝ) := by
  have := Real.pi_lt_d6; norm_num at this ⊢; exact this

private lemma vecAngle_nonneg (u v : Space 2) : 0 ≤ vAng u v :=
  Real.arccos_nonneg _

private lemma vecAngle_le_pi (u v : Space 2) : vAng u v ≤ Real.pi :=
  Real.arccos_le_pi _

private lemma vA_comm (u v : Space 2) : vAng u v = vAng v u := by
  simp only [vAng, real_inner_comm u v, mul_comm ‖u‖ ‖v‖]

private lemma inner_div_norm_bounds {u v : Space 2} :
    -1 ≤ inner ℝ u v / (‖u‖ * ‖v‖) ∧ inner ℝ u v / (‖u‖ * ‖v‖) ≤ 1 := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · rw [h, div_zero]; norm_num
  · have hpos : 0 < ‖u‖ * ‖v‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
    have habs := abs_le.mp (abs_real_inner_le_norm u v)
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith [habs.1]),
      (div_le_iff₀ hpos).mpr (by linarith [habs.2])⟩

private lemma cos_vecAngle {u v : Space 2} :
    Real.cos (vAng u v) = inner ℝ u v / (‖u‖ * ‖v‖) :=
  Real.cos_arccos inner_div_norm_bounds.1 inner_div_norm_bounds.2

private lemma vecAngle_ge_of_quad {u v : Space 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : 1 ≤ ‖u - v‖) {θ c : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hc : c ≤ Real.cos θ) (hq : ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * c * ‖u‖ * ‖v‖ ≤ 1) :
    θ ≤ vAng u v := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hsq : 1 ≤ ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    have : (1 : ℝ) ^ 2 ≤ ‖u - v‖ ^ 2 := sq_le_sq' (by linarith) huv
    linarith
  have hdiv : inner ℝ u v / (‖u‖ * ‖v‖) ≤ Real.cos θ :=
    le_trans ((div_le_iff₀ hpos).mpr (by linarith)) hc
  have harc := arccos_anti_le inner_div_norm_bounds.1 hdiv (Real.cos_le_one θ)
  rwa [Real.arccos_cos hθ0 hθpi] at harc

private lemma quad_seg_le {c x₁ x₂ x y : ℝ} (h1 : x₁ ≤ x) (h2 : x ≤ x₂)
    (hq1 : x₁ ^ 2 + y ^ 2 - 2 * c * x₁ * y ≤ 1)
    (hq2 : x₂ ^ 2 + y ^ 2 - 2 * c * x₂ * y ≤ 1) :
    x ^ 2 + y ^ 2 - 2 * c * x * y ≤ 1 := by
  by_cases h12 : x₁ = x₂
  · have hx : x = x₁ := le_antisymm (h12 ▸ h2) h1
    simpa only [hx] using hq1
  · have hlt : x₁ < x₂ := lt_of_le_of_ne (le_trans h1 h2) h12
    have hid : (x₂ - x₁) * (x ^ 2 + y ^ 2 - 2 * c * x * y - 1) =
        (x₂ - x) * (x₁ ^ 2 + y ^ 2 - 2 * c * x₁ * y - 1) +
        (x - x₁) * (x₂ ^ 2 + y ^ 2 - 2 * c * x₂ * y - 1) -
        (x₂ - x₁) * (x - x₁) * (x₂ - x) := by ring
    have ht1 : (x₂ - x) * (x₁ ^ 2 + y ^ 2 - 2 * c * x₁ * y - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have ht2 : (x - x₁) * (x₂ ^ 2 + y ^ 2 - 2 * c * x₂ * y - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have ht3 : 0 ≤ (x₂ - x₁) * (x - x₁) * (x₂ - x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hle : x ^ 2 + y ^ 2 - 2 * c * x * y - 1 ≤ 0 :=
      nonpos_of_mul_nonpos_right
        (show (x₂ - x₁) * (x ^ 2 + y ^ 2 - 2 * c * x * y - 1) ≤ 0 by linarith) (sub_pos.mpr hlt)
    linarith

private lemma quad_seg_lt {c x₁ x₂ x y : ℝ} (h1 : x₁ ≤ x) (h2 : x ≤ x₂)
    (hq1 : x₁ ^ 2 + y ^ 2 - 2 * c * x₁ * y < 1)
    (hq2 : x₂ ^ 2 + y ^ 2 - 2 * c * x₂ * y < 1) :
    x ^ 2 + y ^ 2 - 2 * c * x * y < 1 := by
  by_cases h12 : x₁ = x₂
  · have hx : x = x₁ := le_antisymm (h12 ▸ h2) h1
    simpa only [hx] using hq1
  · have hlt : x₁ < x₂ := lt_of_le_of_ne (le_trans h1 h2) h12
    have hid : (x₂ - x₁) * (x ^ 2 + y ^ 2 - 2 * c * x * y - 1) =
        (x₂ - x) * (x₁ ^ 2 + y ^ 2 - 2 * c * x₁ * y - 1) +
        (x - x₁) * (x₂ ^ 2 + y ^ 2 - 2 * c * x₂ * y - 1) -
        (x₂ - x₁) * (x - x₁) * (x₂ - x) := by ring
    have hsum : (x₂ - x) * (x₁ ^ 2 + y ^ 2 - 2 * c * x₁ * y - 1) +
        (x - x₁) * (x₂ ^ 2 + y ^ 2 - 2 * c * x₂ * y - 1) < 0 := by
      by_cases hx : x = x₁
      · rw [hx, sub_self, zero_mul, add_zero]
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      · have hxgt : x₁ < x := lt_of_le_of_ne h1 (Ne.symm hx)
        exact add_lt_of_le_of_neg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    have ht3 : 0 ≤ (x₂ - x₁) * (x - x₁) * (x₂ - x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hneg : x ^ 2 + y ^ 2 - 2 * c * x * y - 1 < 0 :=
      neg_of_mul_neg_right
        (show (x₂ - x₁) * (x ^ 2 + y ^ 2 - 2 * c * x * y - 1) < 0 by linarith)
        (sub_pos.mpr hlt).le
    linarith

private noncomputable def cL6s (s : ℝ) : ℝ :=
  1 - s * (1 / 2 - s * (1 / 24 - s / 720))

private noncomputable def cL6 (x : ℝ) : ℝ := cL6s (x * x)

private noncomputable def cL8s (s : ℝ) : ℝ :=
  -(1 - s * (1 / 2 - s * (1 / 24 - s * (1 / 720 - s / 40320))))

private noncomputable def cLb (x : ℝ) : ℝ :=
  if x ≤ 3 / 2 then cL6 x else cL8s ((392699 / 125000 - x) ^ 2)

private lemma cosLb6_le {x : ℝ} (h0 : 0 ≤ x) : cL6 x ≤ Real.cos x := by
  have heq : cL6 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    dsimp only [cL6, cL6s]; ring
  rw [heq]; exact (cos_sin_taylor h0).2.2.1

private lemma cosLb_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 392699 / 125000) :
    cLb x ≤ Real.cos x := by
  by_cases h : x ≤ 3 / 2
  · simp only [cLb, h, ↓reduceIte]; exact cosLb6_le h0
  · simp only [cLb, h, ↓reduceIte]
    let y : ℝ := 392699 / 125000 - x
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hcos : Real.cos (Real.pi - x) ≤ Real.cos y :=
      Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [pi_gt6])
        (by dsimp only [y]; linarith [pi_gt6])
    rw [Real.cos_pi_sub] at hcos
    have hub := (cos_sin_taylor hy0).2.2.2
    have heq : cL8s (y ^ 2) = -(1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) := by
      dsimp only [cL8s]; ring
    dsimp only [y] at hcos hub heq; linarith only [hcos, hub, heq]

private def pbC (a₁ a₂ b₁ b₂ c : ℝ) : Prop :=
  a₁ ^ 2 + b₁ ^ 2 - 2 * c * a₁ * b₁ ≤ 1 ∧ a₁ ^ 2 + b₂ ^ 2 - 2 * c * a₁ * b₂ ≤ 1 ∧
    a₂ ^ 2 + b₁ ^ 2 - 2 * c * a₂ * b₁ ≤ 1 ∧ a₂ ^ 2 + b₂ ^ 2 - 2 * c * a₂ * b₂ ≤ 1

private def pbQ (a₁ a₂ b₁ b₂ th : ℝ) : Prop :=
  0 < a₁ ∧ a₁ ≤ a₂ ∧ 0 < b₁ ∧ b₁ ≤ b₂ ∧ 0 ≤ th ∧ th ≤ 392699 / 125000 ∧
    (th = 0 ∨ pbC a₁ a₂ b₁ b₂ (cLb th))

private lemma vApb {u v : Space 2} {a₁ a₂ b₁ b₂ th : ℝ}
    (ha1 : a₁ ≤ ‖u‖) (ha2 : ‖u‖ ≤ a₂) (hb1 : b₁ ≤ ‖v‖) (hb2 : ‖v‖ ≤ b₂)
    (huv : 1 ≤ ‖u - v‖) (hp : pbQ a₁ a₂ b₁ b₂ th) :
    th ≤ vAng u v := by
  rcases hp with ⟨ha0, _, hb0, _, ht0, ht1, rfl | ⟨hq11, hq12, hq21, hq22⟩⟩
  · exact vecAngle_nonneg u v
  · have hu : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ha0 ha1)
    have hv : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hb0 hb1)
    have ht1' : th ≤ Real.pi := le_trans ht1 (le_of_lt pi_gt6)
    refine vecAngle_ge_of_quad hu hv huv ht0 ht1' (cosLb_le ht0 ht1) ?_
    have hm1 := quad_seg_le ha1 ha2 hq11 hq21
    have hm2 := quad_seg_le ha1 ha2 hq12 hq22
    have hsw : ∀ y : ℝ, ‖u‖ ^ 2 + y ^ 2 - 2 * cLb th * ‖u‖ * y =
        y ^ 2 + ‖u‖ ^ 2 - 2 * cLb th * y * ‖u‖ := fun _ => by ring
    rw [hsw]; exact quad_seg_le hb1 hb2 (hsw _ ▸ hm1) (hsw _ ▸ hm2)

private def rdC (a₁ a₂ r c : ℝ) : Prop :=
  a₁ ^ 2 + r ^ 2 - 2 * c * a₁ * r < 1 ∧ a₂ ^ 2 + r ^ 2 - 2 * c * a₂ * r < 1

private def rdQ (a₁ a₂ phi r : ℝ) : Prop :=
  0 < a₁ ∧ a₁ ≤ a₂ ∧ a₂ < 1 ∧ 0 ≤ phi ∧ phi < 392699 / 125000 ∧ 0 ≤ r ∧
    rdC a₁ a₂ r (cLb phi)

private lemma nRdk {u v : Space 2} {a₁ a₂ phi r : ℝ}
    (ha1 : a₁ ≤ ‖u‖) (ha2 : ‖u‖ ≤ a₂) (hv : v ≠ 0)
    (huv : 1 ≤ ‖u - v‖) (hphi : vAng u v ≤ phi) (hr : rdQ a₁ a₂ phi r) :
    r ≤ ‖v‖ := by
  rcases hr with ⟨ha0, _, ha2_1, hp0, hp1, _, hq1, hq2⟩
  by_contra hlt; push Not at hlt
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le ha0 ha1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpi : phi ≤ Real.pi := le_trans hp1.le (le_of_lt pi_gt6)
  have hc : cLb phi ≤ inner ℝ u v / (‖u‖ * ‖v‖) := by
    rw [← cos_vecAngle]
    exact le_trans (cosLb_le hp0 hp1.le)
      (Real.cos_le_cos_of_nonneg_of_le_pi (vecAngle_nonneg u v) hpi hphi)
  have hip : cLb phi * (‖u‖ * ‖v‖) ≤ inner ℝ u v :=
    (le_div_iff₀ (mul_pos hu_pos hv_pos)).mp hc
  have hm0 : ‖u‖ ^ 2 + (0 : ℝ) ^ 2 - 2 * cLb phi * ‖u‖ * 0 < 1 := by
    have : ‖u‖ < 1 := lt_of_le_of_lt ha2 ha2_1
    nlinarith
  have hmr : ‖u‖ ^ 2 + r ^ 2 - 2 * cLb phi * ‖u‖ * r < 1 := quad_seg_lt ha1 ha2 hq1 hq2
  have hsw : ∀ y : ℝ, ‖u‖ ^ 2 + y ^ 2 - 2 * cLb phi * ‖u‖ * y =
      y ^ 2 + ‖u‖ ^ 2 - 2 * cLb phi * y * ‖u‖ := fun _ => by ring
  have hq : ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * cLb phi * ‖u‖ * ‖v‖ < 1 := by
    rw [hsw]; exact quad_seg_lt hv_pos.le hlt.le (hsw _ ▸ hm0) (hsw _ ▸ hmr)
  have hsq : 1 ≤ ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    have : (1 : ℝ) ^ 2 ≤ ‖u - v‖ ^ 2 := sq_le_sq' (by linarith) huv
    linarith
  linarith

private lemma opp_quad_le {u v : Space 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ‖u - v‖ ≤ 31863 / 12500) {psi : ℝ}
    (hpsi0 : 0 ≤ psi) (hpsi1 : psi + 1 / 1000000 ≤ 3 / 2)
    (hang : 392699 / 125000 - psi ≤ vAng u v) :
    let c : ℝ := cL6 (psi + 1 / 1000000)
    c ≤ 1 ∧ ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * c * ‖u‖ * ‖v‖ ≤ (31863 / 12500 : ℝ) ^ 2 := by
  let p : ℝ := psi + 1 / 1000000
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hc_cos : cL6 p ≤ Real.cos p := cosLb6_le hp0
  have hdiff_le : Real.pi - vAng u v ≤ p := by
    dsimp only [p]; linarith [pi_lt6]
  have hcos_le : Real.cos p ≤ -Real.cos (vAng u v) := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (vecAngle_le_pi u v))
      (le_trans hpsi1 (by linarith [pi_gt6])) hdiff_le
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hip : inner ℝ u v ≤ -cL6 p * (‖u‖ * ‖v‖) :=
    (div_le_iff₀ hpos).mp (by rw [← cos_vecAngle]; linarith)
  have hsq : ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 ≤ (31863 / 12500 : ℝ) ^ 2 := by
    rw [← norm_sub_sq_real]
    exact sq_le_sq' (by linarith [norm_nonneg (u - v)]) huv
  exact ⟨le_trans hc_cos (Real.cos_le_one _), by linarith⟩

private def roC (b₁ ahi c : ℝ) : Prop :=
  0 ≤ c ∧ (31863 / 12500 : ℝ) ^ 2 < ahi ^ 2 + b₁ ^ 2 + 2 * c * ahi * b₁

private def roQ (b₁ psi ahi : ℝ) : Prop :=
  0 ≤ b₁ ∧ 0 ≤ ahi ∧ 0 ≤ psi ∧ psi + 1 / 1000000 ≤ 3 / 2 ∧
    roC b₁ ahi (cL6 (psi + 1 / 1000000))

private lemma nRop {u v : Space 2} (hu : u ≠ 0) (hv : v ≠ 0)
    {b₁ psi ahi : ℝ} (hb1 : b₁ ≤ ‖v‖) (huv : ‖u - v‖ ≤ 31863 / 12500)
    (hang : 392699 / 125000 - psi ≤ vAng u v) (ho : roQ b₁ psi ahi) :
    ‖u‖ ≤ ahi := by
  rcases ho with ⟨hb0, ha0, hp0, hp1, hc0, hgt⟩
  rcases opp_quad_le hu hv huv hp0 hp1 hang with ⟨_, hq⟩
  by_contra hlt; push Not at hlt
  have h1 : ahi ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq' (by linarith) hlt.le
  have h2 : b₁ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith) hb1
  have h3 : ahi * b₁ ≤ ‖u‖ * ‖v‖ := mul_le_mul hlt.le hb1 hb0 (by linarith)
  have h4 : 2 * cL6 (psi + 1 / 1000000) * (ahi * b₁) ≤
      2 * cL6 (psi + 1 / 1000000) * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

private def rsQ (psi s : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ psi ∧ psi + 1 / 1000000 ≤ 3 / 2 ∧
    let c : ℝ := cL6 (psi + 1 / 1000000)
    0 ≤ c ∧ 2 * (31863 / 12500 : ℝ) ^ 2 < (1 + c) * s ^ 2

private lemma nRsm {u v : Space 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ‖u - v‖ ≤ 31863 / 12500) {psi s : ℝ}
    (hang : 392699 / 125000 - psi ≤ vAng u v) (hs : rsQ psi s) :
    ‖u‖ + ‖v‖ ≤ s := by
  rcases hs with ⟨hs0, hp0, hp1, hc0, hgt⟩
  rcases opp_quad_le hu hv huv hp0 hp1 hang with ⟨hc1, hq⟩
  by_contra hlt; push Not at hlt
  let c : ℝ := cL6 (psi + 1 / 1000000)
  have hid : (1 + c) * (‖u‖ + ‖v‖) ^ 2 + (1 - c) * (‖u‖ - ‖v‖) ^ 2 =
      2 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * c * ‖u‖ * ‖v‖) := by ring
  have hnn : 0 ≤ (1 - c) * (‖u‖ - ‖v‖) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hsq : (1 + c) * s ^ 2 ≤ (1 + c) * (‖u‖ + ‖v‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hlt.le) (by linarith)
  linarith

private lemma cq_le_taylor {x : ℝ} (h1 : (18 / 25 : ℝ) ≤ x) (h2 : x ≤ (43 / 50 : ℝ)) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - ((2801 / 4000 : ℝ) - (713903 / 1000000 :
      ℝ) * (x - 159 / 200) - (359 / 1000 : ℝ) * (x - 159 / 200) ^ 2) := by
  let u : ℝ := x - (18 / 25 : ℝ)
  let v : ℝ := (43 / 50 : ℝ) - x
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (9561949 / 2352980 : ℝ) * v ^ 6 + 21436643 / 588245 * u * v
    ^ 5 + 36237293 / 470596 * u ^ 2 * v ^ 4 + 7626428 / 117649 * u ^ 3 * v ^ 3 + 52925351 / 1411788
    * u ^ 4 * v ^ 2 + 108174013 / 3529470 * u ^ 5 * v + 1131499451 / 84707280 * u ^ 6 by positivity)
    ?_
  dsimp only [u, v]; ring

private lemma lin72_lo_nonneg {b : ℝ} (h1 : (11829 / 10000 : ℝ) ≤ b) (h2 : b ≤ (136603 / 100000 :
    ℝ)) :
    0 ≤ 1 - ((18 / 25 : ℝ) ^ 2 + b ^ 2 - 2 * ((2801 / 4000 : ℝ) - (713903 / 1000000 : ℝ) *
      (((3363 / 2000 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) - (359 / 1000
      : ℝ) * (((3363 / 2000 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) ^ 2) *
      (18 / 25 : ℝ) * b) := by
  let u : ℝ := b - (11829 / 10000 : ℝ)
  let v : ℝ := (136603 / 100000 : ℝ) - b
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (126214917493541809 / 3838473118935625 : ℝ) * v ^ 3 +
    1338871343646505008 / 19192365594678125 * u * v ^ 2 + 11388676033370649877 / 307077849514850000
    * u ^ 2 * v + 2224071564348892707 / 15353892475742500000 * u ^ 3 by positivity) ?_
  dsimp only [u, v]; ring

private lemma lin72_cap_nonneg {b : ℝ} (h1 : (11829 / 10000 : ℝ) ≤ b) (h2 : b ≤ (136603 / 100000 :
    ℝ)) :
    0 ≤ 1 - ((11829 / 10000 : ℝ) ^ 2 + b ^ 2 - 2 * ((2801 / 4000 : ℝ) - (713903 / 1000000 : ℝ)
      * (((3363 / 2000 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) - (359 /
      1000 : ℝ) * (((3363 / 2000 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) ^
      2) * (11829 / 10000 : ℝ) * b) := by
  let u : ℝ := b - (11829 / 10000 : ℝ)
  let v : ℝ := (136603 / 100000 : ℝ) - b
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (20449282523595117629 / 3070778495148500000 : ℝ) * v ^ 3 +
    17155800551524359303 / 959618279733906250 * u * v ^ 2 + 3208998115705157488337 /
    245662279611880000000 * u ^ 2 * v + 21374829449992561314567 / 12283113980594000000000 * u ^ 3 by
    positivity) ?_
  dsimp only [u, v]; ring

private lemma lin72_rs_nonneg {b : ℝ} (h1 : (11829 / 10000 : ℝ) ≤ b) (h2 : b ≤ (136603 / 100000 :
    ℝ)) :
    0 ≤ 1 - ((136603 / 100000 : ℝ) ^ 2 + b ^ 2 - 2 * ((2801 / 4000 : ℝ) - (713903 / 1000000 :
      ℝ) * (((3363 / 2000 : ℝ) - (7 / 20 : ℝ) * ((136603 / 100000 : ℝ) + b)) - 159 / 200) - (359
      / 1000 : ℝ) * (((3363 / 2000 : ℝ) - (7 / 20 : ℝ) * ((136603 / 100000 : ℝ) + b)) - 795 /
      1000) ^ 2) * (136603 / 100000 : ℝ) * b) := by
  let u : ℝ := b - (11829 / 10000 : ℝ)
  let v : ℝ := (136603 / 100000 : ℝ) - b
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (21374829449992561314567 / 12283113980594000000000 : ℝ) * v
    ^ 3 + 1964186825133029204301649 / 122831139805940000000000 * u * v ^ 2 +
    744088344685761399592269 / 30707784951485000000000 * u ^ 2 * v + 302789197194481598470329 /
    30707784951485000000000 * u ^ 3 by positivity) ?_
  dsimp only [u, v]; ring

private lemma lin80_lo_nonneg {b : ℝ} (h1 : (11829 / 10000 : ℝ) ≤ b) (h2 : b ≤ (136603 / 100000 :
    ℝ)) :
    0 ≤ 1 - ((4 / 5 : ℝ) ^ 2 + b ^ 2 - 2 * ((2801 / 4000 : ℝ) - (713903 / 1000000 : ℝ) *
      (((843 / 500 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) - (359 / 1000 :
      ℝ) * (((843 / 500 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) ^ 2) * (4
      / 5 : ℝ) * b) := by
  let u : ℝ := b - (11829 / 10000 : ℝ)
  let v : ℝ := (136603 / 100000 : ℝ) - b
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (24786489771704802 / 767694623787125 : ℝ) * v ^ 3 +
    278315378537157074 / 3838473118935625 * u * v ^ 2 + 1368310262833941173 / 30707784951485000 * u
    ^ 2 * v + 6554305141227518523 / 1535389247574250000 * u ^ 3 by positivity) ?_
  dsimp only [u, v]; ring

private lemma lin80_cap_nonneg {b : ℝ} (h1 : (11829 / 10000 : ℝ) ≤ b) (h2 : b ≤ (136603 / 100000 :
    ℝ)) :
    0 ≤ 1 - ((11829 / 10000 : ℝ) ^ 2 + b ^ 2 - 2 * ((2801 / 4000 : ℝ) - (713903 / 1000000 : ℝ)
      * (((843 / 500 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) - (359 / 1000
      : ℝ) * (((843 / 500 : ℝ) - (7 / 20 : ℝ) * ((11829 / 10000 : ℝ) + b)) - 159 / 200) ^ 2) *
      (11829 / 10000 : ℝ) * b) := by
  let u : ℝ := b - (11829 / 10000 : ℝ)
  let v : ℝ := (136603 / 100000 : ℝ) - b
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (15679581122873051429 / 3070778495148500000 : ℝ) * v ^ 3 +
    200704068400515514173 / 15353892475742500000 * u * v ^ 2 + 1996075663723190135417 /
    245662279611880000000 * u ^ 2 * v + 680893587105316608567 / 12283113980594000000000 * u ^ 3 by
    positivity) ?_
  dsimp only [u, v]; ring

private lemma lin80_rs_nonneg {b : ℝ} (h1 : (11829 / 10000 : ℝ) ≤ b) (h2 : b ≤ (136603 / 100000 :
    ℝ)) :
    0 ≤ 1 - ((136603 / 100000 : ℝ) ^ 2 + b ^ 2 - 2 * ((2801 / 4000 : ℝ) - (713903 / 1000000 :
      ℝ) * (((843 / 500 : ℝ) - (7 / 20 : ℝ) * ((136603 / 100000 : ℝ) + b)) - 159 / 200) - (359 /
      1000 : ℝ) * (((843 / 500 : ℝ) - (7 / 20 : ℝ) * ((136603 / 100000 : ℝ) + b)) - 159 / 200) ^
      2) * (136603 / 100000 : ℝ) * b) := by
  let u : ℝ := b - (11829 / 10000 : ℝ)
  let v : ℝ := (136603 / 100000 : ℝ) - b
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (680893587105316608567 / 12283113980594000000000 : ℝ) * v ^
    3 + 1324716991793825790579649 / 122831139805940000000000 * u * v ^ 2 + 580076011961127835235769
    / 30707784951485000000000 * u ^ 2 * v + 246909483147430775779329 / 30707784951485000000000 * u ^
    3 by positivity) ?_
  dsimp only [u, v]; ring

private lemma c2ca_seg1 {s : ℝ} (h1 : (1 : ℝ) ≤ s) (h2 : s ≤ (221 / 200 : ℝ)) :
    0 ≤ 1 - ((91 / 200 : ℝ) ^ 2 + (s - 91 / 200) ^ 2 + 2 * (1 - (((392699 / 125000 : ℝ) -
      ((1109 / 200 : ℝ) - 3 * s))) ^ 2 / 2 + (((392699 / 125000 : ℝ) - ((1109 / 200 : ℝ) - 3 *
      s))) ^ 4 / 24) * (91 / 200 : ℝ) * (s - 91 / 200)) := by
  let u : ℝ := s - (1 : ℝ)
  let v : ℝ := (221 / 200 : ℝ) - s
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (163893256328210888596 / 2564544677734375 : ℝ) * v ^ 6 +
    7589749932847714027484 / 24927374267578125 * u * v ^ 5 + 72692343561004331298866 /
    124636871337890625 * u ^ 2 * v ^ 4 + 10115028649338973487368 / 17805267333984375 * u ^ 3 * v ^ 3
    + 144897248212900017913867 / 498547485351562500 * u ^ 4 * v ^ 2 + 176925526199514040887637 /
    2492737426757812500 * u ^ 5 * v + 1436717295613403260559 / 249273742675781250 * u ^ 6 by
    positivity) ?_
  dsimp only [u, v]; ring

private lemma c2ca_seg2 {s : ℝ} (h1 : (221 / 200 : ℝ) ≤ s) (h2 : s ≤ (6 / 5 : ℝ)) :
    0 ≤ 1 - ((s - 13 / 20) ^ 2 + (13 / 20 : ℝ) ^ 2 + 2 * (1 - (((392699 / 125000 : ℝ) - ((5545
      / 1000 : ℝ) - 3 * s))) ^ 2 / 2 + (((392699 / 125000 : ℝ) - ((1109 / 200 : ℝ) - 3 * s))) ^
      4 / 24) * (s - 13 / 20) * (13 / 20 : ℝ)) := by
  let u : ℝ := s - (221 / 200 : ℝ)
  let v : ℝ := (6 / 5 : ℝ) - s
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (61790337449741247430121472 / 478989551390703125 : ℝ) * v ^
    10 + 379509795781024991595194368 / 478989551390703125 * u * v ^ 9 + 896286279834697899533443072
    / 478989551390703125 * u ^ 2 * v ^ 8 + 929588351805797105655123968 / 478989551390703125 * u ^ 3
    * v ^ 7 + 309178913477727386320279552 / 478989551390703125 * u ^ 4 * v ^ 6 +
    278408935504290384433006592 / 478989551390703125 * u ^ 5 * v ^ 5 + 1392177104093073838618144768
    / 478989551390703125 * u ^ 6 * v ^ 4 + 2160654336786973310109827072 / 478989551390703125 * u ^ 7
    * v ^ 3 + 1582433054108211543039213568 / 478989551390703125 * u ^ 8 * v ^ 2 +
    580127306077901912604311552 / 478989551390703125 * u ^ 9 * v + 17284607398507157891252224 /
    95797910278140625 * u ^ 10 by positivity) ?_
  dsimp only [u, v]; ring

private lemma c2ca_seg3 {s : ℝ} (h1 : (6 / 5 : ℝ) ≤ s) (h2 : s ≤ (13 / 10 : ℝ)) :
    0 ≤ 1 - ((s - 13 / 20) ^ 2 + (13 / 20 : ℝ) ^ 2 + 2 * (1 - (((392699 / 125000 : ℝ) - ((5545
      / 1000 : ℝ) - 3 * s))) ^ 2 / 2 + (((392699 / 125000 : ℝ) - ((1109 / 200 : ℝ) - 3 * s))) ^
      4 / 24) * (s - 13 / 20) * (13 / 20 : ℝ)) := by
  let u : ℝ := s - (6 / 5 : ℝ)
  let v : ℝ := (13 / 10 : ℝ) - s
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (263742178321947599659 / 24414062500000000 : ℝ) * v ^ 6 +
    623774779233358268223 / 6103515625000000 * u * v ^ 5 + 374632826111424701783 / 976562500000000 *
    u ^ 2 * v ^ 4 + 221671418873746846157 / 305175781250000 * u ^ 3 * v ^ 3 + 3595618738197349658853
    / 4882812500000000 * u ^ 4 * v ^ 2 + 2331053945422264105661 / 6103515625000000 * u ^ 5 * v +
    1945371886427923749597 / 24414062500000000 * u ^ 6 by positivity) ?_
  dsimp only [u, v]; ring

private lemma cq2c_le_taylor {x : ℝ} (h1 : (529 / 1000 : ℝ) ≤ x) (h2 : x ≤ (383 / 500 : ℝ)) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - ((79607 / 100000 : ℝ) - (302593 / 500000 :
      ℝ) * (x - 13 / 20) - (399 / 1000 : ℝ) * (x - 13 / 20) ^ 2 + (1 / 10 : ℝ) * (x - 65 /
      100) ^ 3) := by
  let u : ℝ := x - (529 / 1000 : ℝ)
  let v : ℝ := (383 / 500 : ℝ) - x
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (24069485997979679 / 127591743653862480 : ℝ) * v ^ 6 +
    5822412350172433 / 10632645304488540 * u * v ^ 5 + 2250934204615391 / 2126529060897708 * u ^ 2 *
    v ^ 4 + 2126156543514914 / 1594896795673281 * u ^ 3 * v ^ 3 + 495807719492639 / 531632265224427
    * u ^ 4 * v ^ 2 + 1263192516345412 / 2658161326122135 * u ^ 5 * v + 1393631922476924 /
    7974483978366405 * u ^ 6 by positivity) ?_
  dsimp only [u, v]; ring

private lemma c2cb_lo_seg {t : ℝ} (h1 : (0 : ℝ) ≤ t) (h2 : t ≤ (1 : ℝ)) :
    0 ≤ 1 - (((91 / 200 : ℝ) + (39 / 200 : ℝ) * t) ^ 2 + (13 / 20 : ℝ) ^ 2 - 2 * ((796070 /
      1000000 : ℝ) - (302593 / 500000 : ℝ) * (((529 / 1000 : ℝ) + (2297 / 10000 : ℝ) * t + (75 /
      1000 : ℝ) * t * (1 - t)) - 13 / 20) - (399 / 1000 : ℝ) * (((529 / 1000 : ℝ) + (2297 /
      10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) ^ 2 + (1 / 10 : ℝ) * (((5290
      / 10000 : ℝ) + (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) ^ 3) *
      ((91 / 200 : ℝ) + (39 / 200 : ℝ) * t) * (13 / 20 : ℝ)) := by
  let u : ℝ := t - (0 : ℝ)
  let v : ℝ := (1 : ℝ) - t
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (17622085730347 / 20000000000000 : ℝ) * v ^ 7 +
    1223648540598363 / 200000000000000 * u * v ^ 6 + 36255514968053859 / 2000000000000000 * u ^ 2 *
    v ^ 5 + 594331602183349669 / 20000000000000000 * u ^ 3 * v ^ 4 + 582360525949773287 /
    20000000000000000 * u ^ 4 * v ^ 3 + 341217528585245997 / 20000000000000000 * u ^ 5 * v ^ 2 +
    110740771719279159 / 20000000000000000 * u ^ 6 * v + 1536433436088107 / 2000000000000000 * u ^ 7
    by positivity) ?_
  dsimp only [u, v]; ring

private lemma c2cb_rs_seg1 {t : ℝ} (h1 : (0 : ℝ) ≤ t) (h2 : t ≤ (1 / 2 : ℝ)) :
    0 ≤ 1 - (((91 / 200 : ℝ) + (39 / 200 : ℝ) * t) ^ 2 + (136603 / 100000 : ℝ) ^ 2 - 2 *
      ((79607 / 100000 : ℝ) - (302593 / 500000 : ℝ) * (((529 / 1000 : ℝ) + (2297 / 10000 : ℝ)
      * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) - (399 / 1000 : ℝ) * (((529 / 1000 : ℝ) +
      (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) ^ 2 + (1 / 10 : ℝ) *
      (((529 / 1000 : ℝ) + (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) ^
      3) * ((91 / 200 : ℝ) + (39 / 200 : ℝ) * t) * (136603 / 100000 : ℝ)) := by
  let u : ℝ := t - (0 : ℝ)
  let v : ℝ := (1 / 2 : ℝ) - t
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (6769180968557 / 781250000000000 : ℝ) * v ^ 7 +
    92422121472274443 / 15625000000000000 * u * v ^ 6 + 9802743887076443109 / 312500000000000000 * u
    ^ 2 * v ^ 5 + 430323529410241896289 / 6250000000000000000 * u ^ 3 * v ^ 4 +
    997100470764501920953 / 12500000000000000000 * u ^ 4 * v ^ 3 + 160409172913187561529 /
    3125000000000000000 * u ^ 5 * v ^ 2 + 2711062511022745527 / 156250000000000000 * u ^ 6 * v +
    468465709852239211 / 195312500000000000 * u ^ 7 by positivity) ?_
  dsimp only [u, v]; ring

private lemma c2cb_rs_seg2 {t : ℝ} (h1 : (1 / 2 : ℝ) ≤ t) (h2 : t ≤ (1 : ℝ)) :
    0 ≤ 1 - (((91 / 200 : ℝ) + (39 / 200 : ℝ) * t) ^ 2 + (136603 / 100000 : ℝ) ^ 2 - 2 *
      ((79607 / 100000 : ℝ) - (302593 / 500000 : ℝ) * (((529 / 1000 : ℝ) + (2297 / 10000 : ℝ)
      * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) - (399 / 1000 : ℝ) * (((529 / 1000 : ℝ) +
      (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) ^ 2 + (1 / 10 : ℝ) *
      (((529 / 1000 : ℝ) + (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)) - 13 / 20) ^
      3) * ((91 / 200 : ℝ) + (39 / 200 : ℝ) * t) * (136603 / 100000 : ℝ)) := by
  let u : ℝ := t - (1 / 2 : ℝ)
  let v : ℝ := (1 : ℝ) - t
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hv : 0 ≤ v := sub_nonneg.mpr h2
  refine le_of_le_of_eq (show (0 : ℝ) ≤ (468465709852239211 / 195312500000000000 : ℝ) * v ^ 7 +
    12678767196611668181 / 781250000000000000 * u * v ^ 6 + 139372084309138134633 /
    3125000000000000000 * u ^ 2 * v ^ 5 + 801071913405948671727 / 12500000000000000000 * u ^ 3 * v ^
    4 + 318760929413794423117 / 6250000000000000000 * u ^ 4 * v ^ 3 + 66917417250052121451 /
    3125000000000000000 * u ^ 5 * v ^ 2 + 5864039052672968719 / 1562500000000000000 * u ^ 6 * v +
    1888596380283117 / 78125000000000000 * u ^ 7 by positivity) ?_
  dsimp only [u, v]; ring

private lemma vA_lin {u v : Space 2} {lo A : ℝ}
    (hcase : (lo = 18 / 25 ∧ A = 3363 / 2000) ∨ (lo = 4 / 5 ∧ A = 843 / 500))
    (hu1 : lo ≤ ‖u‖) (hu2 : ‖u‖ ≤ 136603 / 100000)
    (hv1 : lo ≤ ‖v‖) (hv2 : ‖v‖ ≤ 136603 / 100000) (huv : 1 ≤ ‖u - v‖) :
    A - (7 / 20) * (max ‖u‖ (11829 / 10000) + max ‖v‖ (11829 / 10000)) ≤ vAng u v := by
  let cap : ℝ := 11829 / 10000
  let rs : ℝ := 136603 / 100000
  let cq : ℝ → ℝ := fun x =>
    (2801 / 4000 : ℝ) - (713903 / 1000000 : ℝ) * (x - 159 / 200) -
      (359 / 1000 : ℝ) * (x - 159 / 200) ^ 2
  have hlo_pos : 0 < lo := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hlo_pos hu1)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hlo_pos hv1)
  let cu : ℝ := max ‖u‖ cap
  let cv : ℝ := max ‖v‖ cap
  let th : ℝ := A - (7 / 20) * (cu + cv)
  have hcu : cap ≤ cu ∧ cu ≤ rs := ⟨le_max_right _ _, max_le hu2 (by norm_num [cap, rs])⟩
  have hcv : cap ≤ cv ∧ cv ≤ rs := ⟨le_max_right _ _, max_le hv2 (by norm_num [cap, rs])⟩
  have hth_rg : (18 / 25 : ℝ) ≤ th ∧ th ≤ 86 / 100 := by
    rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨by dsimp only [th, cap, rs] at *; linarith,
        by dsimp only [th, cap, rs] at *; linarith⟩
  have hth0 : 0 ≤ th := le_trans (by norm_num) hth_rg.1
  have hth_pi : th ≤ Real.pi := le_trans hth_rg.2 (le_trans (by norm_num) pi_gt6.le)
  have hcq_cos : cq th ≤ Real.cos th :=
    (sub_nonneg.mp (cq_le_taylor (by linarith [hth_rg.1]) (by linarith [hth_rg.2]))).trans
      (cos_sin_taylor hth0).2.2.1
  refine vecAngle_ge_of_quad hu0 hv0 huv hth0 hth_pi hcq_cos ?_
  have hlo_seg : ∀ b, cap ≤ b → b ≤ rs →
      lo ^ 2 + b ^ 2 - 2 * cq (A - (7 / 20) * (cap + b)) * lo * b ≤ 1 := by
    intro b hb1 hb2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := lin72_lo_nonneg hb1 hb2; dsimp only [cq, cap] at *; linarith
    · have := lin80_lo_nonneg hb1 hb2; dsimp only [cq, cap] at *; linarith
  have hcap_seg : ∀ b, cap ≤ b → b ≤ rs →
      cap ^ 2 + b ^ 2 - 2 * cq (A - (7 / 20) * (cap + b)) * cap * b ≤ 1 := by
    intro b hb1 hb2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := lin72_cap_nonneg hb1 hb2; dsimp only [cq, cap] at *; linarith
    · have := lin80_cap_nonneg hb1 hb2; dsimp only [cq, cap] at *; linarith
  have hrs_seg : ∀ b, cap ≤ b → b ≤ rs →
      rs ^ 2 + b ^ 2 - 2 * cq (A - (7 / 20) * (rs + b)) * rs * b ≤ 1 := by
    intro b hb1 hb2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := lin72_rs_nonneg hb1 hb2; dsimp only [cq, rs] at *; linarith
    · have := lin80_rs_nonneg hb1 hb2; dsimp only [cq, rs] at *; linarith
  have hll : lo ^ 2 + lo ^ 2 - 2 * cq (A - (7 / 20) * (cap + cap)) * lo * lo ≤ 1 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [cq, cap]
  have hcr : cap ≤ rs := by norm_num [cap, rs]
  by_cases huc : ‖u‖ ≤ cap
  · have hcu_eq : cu = cap := max_eq_right huc
    by_cases hvc : ‖v‖ ≤ cap
    · have hcv_eq : cv = cap := max_eq_right hvc
      have hth_eq : th = A - (7 / 20) * (cap + cap) := by dsimp only [th]; rw [hcu_eq, hcv_eq]
      rw [hth_eq]
      have hlc := hlo_seg cap le_rfl hcr
      have hcl : cap ^ 2 + lo ^ 2 - 2 * cq (A - (7 / 20) * (cap + cap)) * cap * lo ≤ 1 := by
        linarith
      have hcc := hcap_seg cap le_rfl hcr
      have hm1 := quad_seg_le hu1 huc hll hcl
      have hm2 := quad_seg_le hu1 huc hlc hcc
      have hsw : ∀ y : ℝ, ‖u‖ ^ 2 + y ^ 2 -
          2 * cq (A - (7 / 20) * (cap + cap)) * ‖u‖ * y =
          y ^ 2 + ‖u‖ ^ 2 - 2 * cq (A - (7 / 20) * (cap + cap)) * y * ‖u‖ := fun _ => by ring
      rw [hsw]; exact quad_seg_le hv1 hvc (hsw _ ▸ hm1) (hsw _ ▸ hm2)
    · push Not at hvc
      have hcv_eq : cv = ‖v‖ := max_eq_left hvc.le
      have hth_eq : th = A - (7 / 20) * (cap + ‖v‖) := by dsimp only [th]; rw [hcu_eq, hcv_eq]
      rw [hth_eq]
      exact quad_seg_le hu1 huc (hlo_seg ‖v‖ hvc.le hv2) (hcap_seg ‖v‖ hvc.le hv2)
  · push Not at huc
    have hcu_eq : cu = ‖u‖ := max_eq_left huc.le
    by_cases hvc : ‖v‖ ≤ cap
    · have hcv_eq : cv = cap := max_eq_right hvc
      have hth_eq : th = A - (7 / 20) * (cap + ‖u‖) := by
        dsimp only [th]; rw [hcu_eq, hcv_eq, add_comm]
      rw [hth_eq]
      have hsw : ∀ y : ℝ, ‖u‖ ^ 2 + y ^ 2 -
          2 * cq (A - (7 / 20) * (cap + ‖u‖)) * ‖u‖ * y =
          y ^ 2 + ‖u‖ ^ 2 - 2 * cq (A - (7 / 20) * (cap + ‖u‖)) * y * ‖u‖ := fun _ => by ring
      rw [hsw]
      exact quad_seg_le hv1 hvc (hlo_seg ‖u‖ huc.le hu2) (hcap_seg ‖u‖ huc.le hu2)
    · push Not at hvc
      have hcv_eq : cv = ‖v‖ := max_eq_left hvc.le
      have hcq_pos : 0 ≤ 1 + cq th := by
        have h1 : |th - 159 / 200| ≤ 1 / 10 :=
          abs_le.mpr ⟨by linarith [hth_rg.1], by linarith [hth_rg.2]⟩
        have h2 : (th - 159 / 200) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)])
        dsimp only [cq]; linarith [abs_le.mp h1]
      by_cases hs : ‖u‖ + ‖v‖ ≤ cap + rs
      · let b : ℝ := ‖u‖ + ‖v‖ - cap
        have hth_eq : th = A - (7 / 20) * (cap + b) := by
          dsimp only [th, b]; rw [hcu_eq, hcv_eq]; ring
        have hseg := hcap_seg b (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
        rw [← hth_eq] at hseg
        have hdiff : (cap ^ 2 + b ^ 2 - 2 * cq th * cap * b) -
            (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * cq th * ‖u‖ * ‖v‖) =
            2 * (1 + cq th) * ((‖u‖ - cap) * (‖v‖ - cap)) := by dsimp only [b]; ring
        have hnn : 0 ≤ 2 * (1 + cq th) * ((‖u‖ - cap) * (‖v‖ - cap)) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        linarith
      · push Not at hs
        let b : ℝ := ‖u‖ + ‖v‖ - rs
        have hth_eq : th = A - (7 / 20) * (rs + b) := by
          dsimp only [th, b]; rw [hcu_eq, hcv_eq]; ring
        have hseg := hrs_seg b (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
        rw [← hth_eq] at hseg
        have hdiff : (rs ^ 2 + b ^ 2 - 2 * cq th * rs * b) -
            (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * cq th * ‖u‖ * ‖v‖) =
            2 * (1 + cq th) * ((rs - ‖u‖) * (rs - ‖v‖)) := by dsimp only [b]; ring
        have hnn : 0 ≤ 2 * (1 + cq th) * ((rs - ‖u‖) * (rs - ‖v‖)) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        linarith

private lemma max_cap_add_le {a b s : ℝ} (ha : a ≤ 136603 / 100000)
    (hb : b ≤ 136603 / 100000) (hs : a + b ≤ s) :
    max a (11829 / 10000) + max b (11829 / 10000) ≤ max s (254893 / 100000) := by
  by_cases h1 : a ≤ 11829 / 10000
  · rw [max_eq_right h1]
    have h2 : max b (11829 / 10000) ≤ 136603 / 100000 := max_le hb (by norm_num)
    exact le_trans (by linarith) (le_max_right _ _)
  · by_cases h2 : b ≤ 11829 / 10000
    · rw [max_eq_right h2]
      have h1' : max a (11829 / 10000) ≤ 136603 / 100000 := max_le ha (by norm_num)
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left (le_of_not_ge h1), max_eq_left (le_of_not_ge h2)]
      exact le_trans hs (le_max_left _ _)

private lemma vA_2ca {u v : Space 2}
    (hu1 : 91 / 200 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 13 / 20)
    (hv1 : 91 / 200 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 13 / 20) (huv : 1 ≤ ‖u - v‖) :
    (1109 / 200 : ℝ) ≤ vAng u v + 3 * (‖u‖ + ‖v‖) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
  let s : ℝ := ‖u‖ + ‖v‖
  have hs_lo : 1 ≤ s := le_trans huv (le_trans (norm_sub_le u v) (by dsimp only [s]; linarith))
  have hs_hi : s ≤ 130 / 100 := by dsimp only [s]; linarith
  let th : ℝ := (1109 / 200 : ℝ) - 3 * s
  let y : ℝ := (392699 / 125000 : ℝ) - th
  let c : ℝ := -(1 - y ^ 2 / 2 + y ^ 4 / 24)
  have hy0 : 0 ≤ y := by dsimp only [y, th, s]; linarith
  have hc_cos : c ≤ Real.cos th := by
    have hpi : (392699 / 125000 : ℝ) < Real.pi := pi_gt6
    have h1 : Real.cos (Real.pi - th) ≤ Real.cos y :=
      Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by dsimp only [th]; linarith)
        (by dsimp only [y]; linarith)
    rw [Real.cos_pi_sub] at h1
    have h2 := (cos_sin_taylor hy0).2.1
    dsimp only [c]; linarith
  have h1c : 0 ≤ 1 + c := by
    have : 1 + c = y ^ 2 / 24 * (12 - y ^ 2) := by dsimp only [c]; ring
    have hy_hi : y ≤ 3 / 2 := by dsimp only [y, th]; linarith
    rw [this]; exact mul_nonneg (by positivity) (by nlinarith)
  suffices h : th ≤ vAng u v by dsimp only [th, s] at h; linarith
  refine vecAngle_ge_of_quad hu0 hv0 huv (by dsimp only [th]; linarith)
    (by dsimp only [th, s]; linarith [pi_gt6]) hc_cos ?_
  by_cases hsm : s ≤ 221 / 200
  · have hseg : 0 ≤ 1 - ((91 / 200 : ℝ) ^ 2 + (s - 91 / 200) ^ 2 -
        2 * c * (91 / 200) * (s - 91 / 200)) := by
      exact le_of_le_of_eq (c2ca_seg1 hs_lo hsm) (by dsimp only [c, y, th]; ring)
    have hdiff : ((91 / 200 : ℝ) ^ 2 + (s - 91 / 200) ^ 2 -
        2 * c * (91 / 200) * (s - 91 / 200)) -
        (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * c * ‖u‖ * ‖v‖) =
        2 * (1 + c) * ((‖u‖ - 91 / 200) * (‖v‖ - 91 / 200)) := by dsimp only [s]; ring
    have hnn : 0 ≤ 2 * (1 + c) * ((‖u‖ - 91 / 200) * (‖v‖ - 91 / 200)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith only [hseg, hdiff, hnn]
  · push Not at hsm
    have hseg : 0 ≤ 1 - ((s - 13 / 20) ^ 2 + (13 / 20 : ℝ) ^ 2 -
        2 * c * (s - 13 / 20) * (13 / 20)) := by
      by_cases hs2 : s ≤ 6 / 5
      · exact le_of_le_of_eq (c2ca_seg2 hsm.le hs2) (by dsimp only [c, y, th]; ring)
      · push Not at hs2
        exact le_of_le_of_eq (c2ca_seg3 hs2.le (by dsimp only [s]; linarith))
          (by dsimp only [c, y, th]; ring)
    have hdiff : ((s - 13 / 20) ^ 2 + (13 / 20 : ℝ) ^ 2 -
        2 * c * (s - 13 / 20) * (13 / 20)) -
        (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * c * ‖u‖ * ‖v‖) =
        2 * (1 + c) * ((13 / 20 - ‖u‖) * (13 / 20 - ‖v‖)) := by dsimp only [s]; ring
    have hnn : 0 ≤ 2 * (1 + c) * ((13 / 20 - ‖u‖) * (13 / 20 - ‖v‖)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith only [hseg, hdiff, hnn]

private lemma vA_2cb {u v : Space 2} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : ‖u‖ = (91 / 200 : ℝ) + (39 / 200 : ℝ) * t)
    (hv1 : 13 / 20 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 136603 / 100000) (huv : 1 ≤ ‖u - v‖) :
    (529 / 1000 : ℝ) + (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t) ≤
      vAng u v := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
  let phi : ℝ := (529 / 1000 : ℝ) + (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)
  let c : ℝ := (79607 / 100000 : ℝ) - (302593 / 500000 : ℝ) * (phi - 13 / 20) -
    (399 / 1000 : ℝ) * (phi - 13 / 20) ^ 2 + (1 / 10 : ℝ) * (phi - 13 / 20) ^ 3
  have hp_lo : (529 / 1000 : ℝ) ≤ phi := by
    have : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    dsimp only [phi]; linarith
  have hp_hi : phi ≤ 766 / 1000 := by
    have : 766 / 1000 - phi = (3 / 40) * (1 - t) ^ 2 + (1547 / 10000) * (1 - t) +
        (73 / 10000) := by dsimp only [phi]; ring
    linarith [sq_nonneg (1 - t)]
  have hp0 : 0 ≤ phi := le_trans (by norm_num) hp_lo
  have hp_pi : phi ≤ Real.pi := le_trans hp_hi (le_trans (by norm_num) pi_gt6.le)
  have hc_cos : c ≤ Real.cos phi := by
    have h1 := cq2c_le_taylor hp_lo (show phi ≤ 383 / 500 by linarith only [hp_hi])
    have h2 := (cos_sin_taylor hp0).2.2.1
    dsimp only [c]; linarith only [h1, h2]
  refine vecAngle_ge_of_quad hu0 hv0 huv hp0 hp_pi hc_cos ?_
  have hlo : ‖u‖ ^ 2 + (13 / 20 : ℝ) ^ 2 - 2 * c * ‖u‖ * (13 / 20) ≤ 1 := by
    have := c2cb_lo_seg ht0 ht1; rw [hu]; dsimp only [c, phi]; linarith
  have hhi : ‖u‖ ^ 2 + (136603 / 100000 : ℝ) ^ 2 - 2 * c * ‖u‖ * (136603 / 100000) ≤ 1 := by
    by_cases htm : t ≤ 1 / 2
    · have := c2cb_rs_seg1 ht0 htm; rw [hu]; dsimp only [c, phi]; linarith
    · have := c2cb_rs_seg2 (le_of_not_ge htm) ht1; rw [hu]; dsimp only [c, phi]; linarith
  have hsw : ∀ y : ℝ, ‖u‖ ^ 2 + y ^ 2 - 2 * c * ‖u‖ * y =
      y ^ 2 + ‖u‖ ^ 2 - 2 * c * y * ‖u‖ := fun _ => by ring
  rw [hsw]; exact quad_seg_le hv1 hv2 (hsw _ ▸ hlo) (hsw _ ▸ hhi)

private def NCf (w : Fin 9 → Space 2) (e : Fin 9 → ℝ) : Prop :=
  (∀ i : Fin 9, w i ≠ 0 ∧ ‖w i‖ ≤ 136603 / 100000) ∧
    (∀ i j : Fin 9, i ≠ j → 1 ≤ ‖w i - w j‖ ∧ ‖w i - w j‖ ≤ 31863 / 12500) ∧
    (∀ k : Fin 9, 0 ≤ e k) ∧
    e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 = 2 * Real.pi ∧
    (∀ a b : Fin 9, a ≠ b → vAng (w a) (w b) = min (cArc e a b) (cArc e b a))

@[reducible] private def f9c : ℕ → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | _ => 0

private lemma f9c_eq (i : ℕ) : f9c (i % 9) = Fin.ofNat 9 i := by
  have := Nat.mod_lt i (by omega : 0 < 9)
  rw [show Fin.ofNat 9 i = Fin.ofNat 9 (i % 9) from Fin.ext (Nat.mod_mod i 9).symm]
  interval_cases (i % 9) <;> rfl

@[reducible] private def nArc (e : Fin 9 → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | i, m + 1 => e (f9c (i % 9)) + nArc e (i + 1) m

private lemma nArc_eq_cycArc (e : Fin 9 → ℝ) {a m : ℕ} (ha : a < 9) (hm1 : 1 ≤ m)
    (hm8 : m ≤ 8) :
    nArc e a m = cArc e (Fin.ofNat 9 a) (Fin.ofNat 9 (a + m)) := by
  have heq : ∀ s : Finset (Fin 9),
      (∑ k : Fin 9, if k ∈ s then e k else 0) = ∑ k ∈ s, e k :=
    fun s => (Finset.sum_filter (· ∈ s) e).symm.trans
      (congrArg (Finset.sum · e) (Finset.ext fun k => by simp))
  have hfin : ∀ i : ℕ, i < 9 → (Fin.ofNat 9 i : Fin 9).1 = i := fun i hi => Nat.mod_eq_of_lt hi
  have hstep : ∀ (i r : ℕ), r ≤ 8 →
      nArc e i r = ∑ k : Fin 9,
        if (i % 9 + r ≤ 9 ∧ i % 9 ≤ k.1 ∧ k.1 < i % 9 + r) ∨
          (9 < i % 9 + r ∧ (i % 9 ≤ k.1 ∨ k.1 < (i % 9 + r) % 9))
        then e k else 0 := by
    intro i r
    induction r generalizing i with
    | zero =>
      intro _; simp only [nArc, add_zero]
      refine (Finset.sum_eq_zero fun k _ => if_neg ?_).symm
      have := Nat.mod_lt i (by omega : 0 < 9); omega
    | succ r ih =>
      intro hr
      rw [nArc, f9c_eq, ih (i + 1) (by omega)]
      have hsum : e (Fin.ofNat 9 i) =
          ∑ k : Fin 9, if k = Fin.ofNat 9 i then e k else 0 := by simp
      conv_lhs => rw [hsum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.2
      have hkeq : k = Fin.ofNat 9 i ↔ k.1 = i % 9 := by
        rw [Fin.ext_iff]; exact Iff.rfl
      have him0 := Nat.mod_lt i (by omega : 0 < 9)
      have him1 : (i + 1) % 9 = if i % 9 + 1 = 9 then 0 else i % 9 + 1 := by
        split_ifs <;> omega
      have him2 : ((i + 1) % 9 + r) % 9 = (i % 9 + (r + 1)) % 9 := by omega
      by_cases h0 : k.1 = i % 9
      · rw [if_pos (hkeq.mpr h0)]
        have hn1 : ¬ (((i + 1) % 9 + r ≤ 9 ∧ (i + 1) % 9 ≤ k.1 ∧ k.1 < (i + 1) % 9 + r) ∨
            (9 < (i + 1) % 9 + r ∧ ((i + 1) % 9 ≤ k.1 ∨ k.1 < ((i + 1) % 9 + r) % 9))) := by
          omega
        have hp1 : (i % 9 + (r + 1) ≤ 9 ∧ i % 9 ≤ k.1 ∧ k.1 < i % 9 + (r + 1)) ∨
            (9 < i % 9 + (r + 1) ∧ (i % 9 ≤ k.1 ∨ k.1 < (i % 9 + (r + 1)) % 9)) := by omega
        rw [if_neg hn1, if_pos hp1, add_zero]
      · rw [if_neg (mt hkeq.mp h0), zero_add]
        by_cases hp : (i % 9 + (r + 1) ≤ 9 ∧ i % 9 ≤ k.1 ∧ k.1 < i % 9 + (r + 1)) ∨
            (9 < i % 9 + (r + 1) ∧ (i % 9 ≤ k.1 ∨ k.1 < (i % 9 + (r + 1)) % 9))
        · have hp' : ((i + 1) % 9 + r ≤ 9 ∧ (i + 1) % 9 ≤ k.1 ∧ k.1 < (i + 1) % 9 + r) ∨
              (9 < (i + 1) % 9 + r ∧ ((i + 1) % 9 ≤ k.1 ∨ k.1 < ((i + 1) % 9 + r) % 9)) := by
            omega
          rw [if_pos hp', if_pos hp]
        · have hn' : ¬ (((i + 1) % 9 + r ≤ 9 ∧ (i + 1) % 9 ≤ k.1 ∧ k.1 < (i + 1) % 9 + r) ∨
              (9 < (i + 1) % 9 + r ∧ ((i + 1) % 9 ≤ k.1 ∨ k.1 < ((i + 1) % 9 + r) % 9))) := by
            omega
          rw [if_neg hn', if_neg hp]
  let _ := heq; let _ := hfin
  rw [hstep a m hm8, cArc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.2
  have ha' : (Fin.ofNat 9 a : Fin 9).1 = a := Nat.mod_eq_of_lt ha
  have hb' : (Fin.ofNat 9 (a + m) : Fin 9).1 = (a + m) % 9 := rfl
  have ham : a % 9 = a := Nat.mod_eq_of_lt ha
  rw [ha', hb', ham]
  by_cases h1 : (a + m ≤ 9 ∧ a ≤ k.1 ∧ k.1 < a + m) ∨
      (9 < a + m ∧ (a ≤ k.1 ∨ k.1 < (a + m) % 9))
  · have h2 : (a < (a + m) % 9 ∧ a ≤ k.1 ∧ k.1 < (a + m) % 9) ∨
        ((a + m) % 9 < a ∧ (a ≤ k.1 ∨ k.1 < (a + m) % 9)) := by omega
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ ((a < (a + m) % 9 ∧ a ≤ k.1 ∧ k.1 < (a + m) % 9) ∨
        ((a + m) % 9 < a ∧ (a ≤ k.1 ∨ k.1 < (a + m) % 9))) := by omega
    rw [if_neg h1, if_neg h2]

private lemma nSum9 (e : Fin 9 → ℝ) :
    ∑ k : Fin 9, e k = e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

private lemma nAS {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (a m : ℕ) {th : ℝ}
    (h : th ≤ vAng (w (Fin.ofNat 9 a)) (w (Fin.ofNat 9 (a + m))))
    (ha : a < 9 := by omega) (hm1 : 1 ≤ m := by omega) (hm8 : m ≤ 8 := by omega) :
    th ≤ nArc e a m := by
  have hne : (Fin.ofNat 9 a : Fin 9) ≠ Fin.ofNat 9 (a + m) := by
    intro heq; have : a % 9 = (a + m) % 9 := congrArg Fin.val heq; omega
  rw [nArc_eq_cycArc e ha hm1 hm8]
  exact le_trans h (by rw [hc.2.2.2.2 _ _ hne]; exact min_le_left _ _)

private lemma nAS' {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (a m : ℕ) {th : ℝ}
    (h : th ≤ vAng (w (Fin.ofNat 9 (a + m))) (w (Fin.ofNat 9 a)))
    (ha : a < 9 := by omega) (hm1 : 1 ≤ m := by omega) (hm8 : m ≤ 8 := by omega) :
    th ≤ nArc e a m :=
  nAS hc a m (vA_comm (w (Fin.ofNat 9 (a + m))) (w (Fin.ofNat 9 a)) ▸ h)
    ha hm1 hm8

private lemma nEGe {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (k : Fin 9) : vAng (w k) (w (k + 1)) ≤ e k := by
  have hk := k.2
  have h1 : Fin.ofNat 9 k.1 = k := Fin.ext (Nat.mod_eq_of_lt hk)
  have h2 : Fin.ofNat 9 (k.1 + 1) = k + 1 := Fin.ext rfl
  have h := nAS hc k.1 1 (le_refl _) hk (by omega) (by omega)
  dsimp only [nArc] at h
  rw [f9c_eq, h1, h2, add_zero] at h
  exact h

private lemma nE80 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) :
    vAng (w 1) (w 8) ≤ e 8 + e 0 := by
  have h := nAS' hc 8 2 (le_refl _) (by omega) (by omega) (by omega)
  norm_num [nArc, f9c] at h; exact h

private noncomputable abbrev rs9 : ℝ := 136603 / 100000

private lemma nPE {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (k : Fin 9) (th : ℝ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha1 : a₁ ≤ ‖w k‖) (ha2 : ‖w k‖ ≤ a₂)
    (hb1 : b₁ ≤ ‖w (k + 1)‖) (hb2 : ‖w (k + 1)‖ ≤ b₂)
    (hp : pbQ a₁ a₂ b₁ b₂ th := by
      norm_num [pbQ, cLb, cL6, cL6s, cL8s, rs9]; norm_num [pbC]) :
    th ≤ e k := by
  have hne : k ≠ k + 1 := by
    intro heq; have : k.1 = (k.1 + 1) % 9 := congrArg Fin.val heq; omega
  exact le_trans (vApb ha1 ha2 hb1 hb2 (hc.2.1 k (k + 1) hne).1 hp) (nEGe hc k)

private lemma nPA {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (i j : Fin 9) (th : ℝ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha1 : a₁ ≤ ‖w i‖) (ha2 : ‖w i‖ ≤ a₂)
    (hb1 : b₁ ≤ ‖w j‖) (hb2 : ‖w j‖ ≤ b₂)
    (hij : i ≠ j := by exact Fin.ne_of_val_ne (by norm_num))
    (hp : pbQ a₁ a₂ b₁ b₂ th := by
      norm_num [pbQ, cLb, cL6, cL6s, cL8s, rs9]; norm_num [pbC]) :
    th ≤ vAng (w i) (w j) :=
  vApb ha1 ha2 hb1 hb2 (hc.2.1 i j hij).1 hp

private lemma ncfg_rd0 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (phi r : ℝ) {a₁ a₂ : ℝ} (ha1 : a₁ ≤ ‖w 0‖) (ha2 : ‖w 0‖ ≤ a₂) (he0 : e 0 ≤ phi)
    (hr : rdQ a₁ a₂ phi r := by
      norm_num [rdQ, cLb, cL6, cL6s, cL8s, rs9]; norm_num [rdC]) :
    r ≤ ‖w 1‖ :=
  nRdk ha1 ha2 (hc.1 1).1 (hc.2.1 0 1 (by intro h; norm_num [Fin.ext_iff] at h)).1
    (le_trans (nEGe hc 0) he0) hr

private lemma nDL {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (i j : ℕ) (phi r : ℝ) {a₁ a₂ : ℝ}
    (ha1 : a₁ ≤ ‖w (Fin.ofNat 9 i)‖) (ha2 : ‖w (Fin.ofNat 9 i)‖ ≤ a₂)
    (harc : 3141593 / 500000 - phi ≤ nArc e i ((j + 9 - i) % 9))
    (hi : i < 9 := by omega) (hj : j < 9 := by omega) (hij : i ≠ j := by omega)
    (hr : rdQ a₁ a₂ phi r := by
      norm_num [rdQ, cLb, cL6, cL6s, cL8s, rs9]; norm_num [rdC]) :
    r ≤ ‖w (Fin.ofNat 9 j)‖ := by
  let fi : Fin 9 := Fin.ofNat 9 i
  let fj : Fin 9 := Fin.ofNat 9 j
  have hne : fi ≠ fj := by intro h; have : i % 9 = j % 9 := congrArg Fin.val h; omega
  let m : ℕ := (j + 9 - i) % 9
  have hm : 1 ≤ m ∧ m ≤ 8 ∧ Fin.ofNat 9 (i + m) = fj := by
    refine ⟨by dsimp only [m]; omega, by dsimp only [m]; omega, Fin.ext ?_⟩
    change (i + (j + 9 - i) % 9) % 9 = j % 9; omega
  have hca : 3141593 / 500000 - phi ≤ cArc e fi fj := by
    rw [← hm.2.2, ← nArc_eq_cycArc e hi hm.1 hm.2.1]; exact harc
  have hsym := cA_sym e hne
  rw [nSum9, hc.2.2.2.1] at hsym
  have hang : vAng (w fi) (w fj) ≤ phi := by
    rw [hc.2.2.2.2 fi fj hne]
    exact le_trans (min_le_right _ _) (by linarith [pi_lt6])
  exact nRdk ha1 ha2 (hc.1 fj).1 (hc.2.1 fi fj hne).1 hang hr

private lemma nDR {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (i j : ℕ) (phi r : ℝ) {a₁ a₂ : ℝ}
    (ha1 : a₁ ≤ ‖w (Fin.ofNat 9 i)‖) (ha2 : ‖w (Fin.ofNat 9 i)‖ ≤ a₂)
    (harc : 3141593 / 500000 - phi ≤ nArc e j ((i + 9 - j) % 9))
    (hi : i < 9 := by omega) (hj : j < 9 := by omega) (hij : i ≠ j := by omega)
    (hr : rdQ a₁ a₂ phi r := by
      norm_num [rdQ, cLb, cL6, cL6s, cL8s, rs9]; norm_num [rdC]) :
    r ≤ ‖w (Fin.ofNat 9 j)‖ := by
  let fi : Fin 9 := Fin.ofNat 9 i
  let fj : Fin 9 := Fin.ofNat 9 j
  have hne : fi ≠ fj := by intro h; have : i % 9 = j % 9 := congrArg Fin.val h; omega
  let m : ℕ := (i + 9 - j) % 9
  have hm : 1 ≤ m ∧ m ≤ 8 ∧ Fin.ofNat 9 (j + m) = fi := by
    refine ⟨by dsimp only [m]; omega, by dsimp only [m]; omega, Fin.ext ?_⟩
    change (j + (i + 9 - j) % 9) % 9 = i % 9; omega
  have hca : 3141593 / 500000 - phi ≤ cArc e fj fi := by
    rw [← hm.2.2, ← nArc_eq_cycArc e hj hm.1 hm.2.1]; exact harc
  have hsym := cA_sym e hne
  rw [nSum9, hc.2.2.2.1] at hsym
  have hang : vAng (w fi) (w fj) ≤ phi := by
    rw [hc.2.2.2.2 fi fj hne]
    exact le_trans (min_le_left _ _) (by linarith [pi_lt6])
  exact nRdk ha1 ha2 (hc.1 fj).1 (hc.2.1 fi fj hne).1 hang hr

private lemma ncfg_ang_ge {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    {u v : ℕ} (hu : u < 9) (hv : v < 9) (huv : u ≠ v) {t : ℝ}
    (h1 : t ≤ nArc e u ((v + 9 - u) % 9)) (h2 : t ≤ nArc e v ((u + 9 - v) % 9)) :
    t ≤ vAng (w (Fin.ofNat 9 u)) (w (Fin.ofNat 9 v)) := by
  let fu : Fin 9 := Fin.ofNat 9 u
  let fv : Fin 9 := Fin.ofNat 9 v
  have hne : fu ≠ fv := by intro h; have : u % 9 = v % 9 := congrArg Fin.val h; omega
  have he1 : Fin.ofNat 9 (u + (v + 9 - u) % 9) = fv := by
    apply Fin.ext; change (u + (v + 9 - u) % 9) % 9 = v % 9; omega
  have he2 : Fin.ofNat 9 (v + (u + 9 - v) % 9) = fu := by
    apply Fin.ext; change (v + (u + 9 - v) % 9) % 9 = u % 9; omega
  rw [nArc_eq_cycArc e hu (by omega) (by omega), he1] at h1
  rw [nArc_eq_cycArc e hv (by omega) (by omega), he2] at h2
  rw [hc.2.2.2.2 fu fv hne]
  exact le_min h1 h2

private lemma nRO {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (u v : ℕ) (psi ahi : ℝ) {b₁ : ℝ} (hb1 : b₁ ≤ ‖w (Fin.ofNat 9 v)‖)
    (h1 : 392699 / 125000 - psi ≤ nArc e u ((v + 9 - u) % 9))
    (h2 : 392699 / 125000 - psi ≤ nArc e v ((u + 9 - v) % 9))
    (hu : u < 9 := by omega) (hv : v < 9 := by omega) (huv : u ≠ v := by omega)
    (ho : roQ b₁ psi ahi := by norm_num [roQ, cL6, cL6s, rs9]; norm_num [roC]) :
    ‖w (Fin.ofNat 9 u)‖ ≤ ahi := by
  have hne : (Fin.ofNat 9 u : Fin 9) ≠ Fin.ofNat 9 v := by
    intro h; have : u % 9 = v % 9 := congrArg Fin.val h; omega
  exact nRop (hc.1 _).1 (hc.1 _).1 hb1 (hc.2.1 _ _ hne).2
    (ncfg_ang_ge hc hu hv huv h1 h2) ho

private lemma nLinA {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    {lo A : ℝ}
    (hcase : (lo = 18 / 25 ∧ A = 3363 / 2000) ∨ (lo = 4 / 5 ∧ A = 843 / 500))
    (nl : ℝ) {s15 s26 s37 l1 l2 l3 l5 l6 l7 : ℝ}
    (hs15 : ‖w 1‖ + ‖w 5‖ ≤ s15) (hs26 : ‖w 2‖ + ‖w 6‖ ≤ s26) (hs37 : ‖w 3‖ + ‖w 7‖ ≤ s37)
    (hl1 : l1 ≤ ‖w 1‖) (hl2 : l2 ≤ ‖w 2‖) (hl3 : l3 ≤ ‖w 3‖)
    (hl5 : l5 ≤ ‖w 5‖) (hl6 : l6 ≤ ‖w 6‖) (hl7 : l7 ≤ ‖w 7‖)
    (hok : lo ≤ l1 ∧ lo ≤ l2 ∧ lo ≤ l3 ∧ lo ≤ l5 ∧ lo ≤ l6 ∧ lo ≤ l7 ∧
      nl ≤ 4 * A - (7 / 20) * (max s15 (254893 / 100000) +
        2 * max s26 (254893 / 100000) + max s37 (254893 / 100000))) :
    nl ≤ e 1 + e 2 + e 5 + e 6 := by
  rcases hok with ⟨h1, h2, h3, h5, h6, h7, hnl⟩
  have he1 := le_trans (vA_lin hcase (le_trans h1 hl1) (hc.1 1).2
    (le_trans h2 hl2) (hc.1 2).2 (hc.2.1 1 2 (by intro h; norm_num [Fin.ext_iff] at h)).1)
      (nEGe hc 1)
  have he2 := le_trans (vA_lin hcase (le_trans h2 hl2) (hc.1 2).2
    (le_trans h3 hl3) (hc.1 3).2 (hc.2.1 2 3 (by intro h; norm_num [Fin.ext_iff] at h)).1)
      (nEGe hc 2)
  have he5 := le_trans (vA_lin hcase (le_trans h5 hl5) (hc.1 5).2
    (le_trans h6 hl6) (hc.1 6).2 (hc.2.1 5 6 (by intro h; norm_num [Fin.ext_iff] at h)).1)
      (nEGe hc 5)
  have he6 := le_trans (vA_lin hcase (le_trans h6 hl6) (hc.1 6).2
    (le_trans h7 hl7) (hc.1 7).2 (hc.2.1 6 7 (by intro h; norm_num [Fin.ext_iff] at h)).1)
      (nEGe hc 6)
  have hc15 := max_cap_add_le (hc.1 1).2 (hc.1 5).2 hs15
  have hc26 := max_cap_add_le (hc.1 2).2 (hc.1 6).2 hs26
  have hc37 := max_cap_add_le (hc.1 3).2 (hc.1 7).2 hs37
  linarith only [hnl, he1, he2, he5, he6, hc15, hc26, hc37]

private def pmQ (x y p₁ p₂ c₁ c₂ q₁ q₂ s fl : ℝ) (t : ℝ × ℝ) (th : ℝ) : Prop :=
  if s < x + c₁ then True
  else th ≤ t.1 + t.2 ∧ (if t.1 ≤ fl then True else pbQ x y p₁ p₂ t.1) ∧
    pbQ c₁ (min c₂ (s - x)) q₁ q₂ t.2

private lemma ncfg_pm {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (i₁ w₁ i₂ w₂ : Fin 9) (fl m₁ m₂ m₃ : ℝ) (t₀ t₁ t₂ t₃ : ℝ × ℝ) (th : ℝ)
    {ea eb a₁ a₂ p₁ p₂ c₁ c₂ q₁ q₂ s : ℝ}
    (hea : vAng (w i₁) (w w₁) ≤ ea) (heb : vAng (w i₂) (w w₂) ≤ eb)
    (hfl : fl ≤ ea)
    (ha1 : a₁ ≤ ‖w i₁‖) (ha2 : ‖w i₁‖ ≤ a₂)
    (hp1 : p₁ ≤ ‖w w₁‖) (hp2 : ‖w w₁‖ ≤ p₂)
    (hc1 : c₁ ≤ ‖w i₂‖) (hc2 : ‖w i₂‖ ≤ c₂)
    (hq1 : q₁ ≤ ‖w w₂‖) (hq2 : ‖w w₂‖ ≤ q₂)
    (hs : ‖w i₁‖ + ‖w i₂‖ ≤ s)
    (hn1 : i₁ ≠ w₁ := by exact Fin.ne_of_val_ne (by norm_num))
    (hn2 : i₂ ≠ w₂ := by exact Fin.ne_of_val_ne (by norm_num))
    (hpm : pmQ a₁ m₁ p₁ p₂ c₁ c₂ q₁ q₂ s fl t₀ th ∧
      pmQ m₁ m₂ p₁ p₂ c₁ c₂ q₁ q₂ s fl t₁ th ∧
      pmQ m₂ m₃ p₁ p₂ c₁ c₂ q₁ q₂ s fl t₂ th ∧
      pmQ m₃ a₂ p₁ p₂ c₁ c₂ q₁ q₂ s fl t₃ th := by
        norm_num [pmQ, pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s]; norm_num [pbC]) :
    th ≤ ea + eb := by
  have hsub : ∀ {x y : ℝ} {t : ℝ × ℝ}, x ≤ ‖w i₁‖ → ‖w i₁‖ ≤ y →
      pmQ x y p₁ p₂ c₁ c₂ q₁ q₂ s fl t th → th ≤ ea + eb := by
    intro x y t hx hy h
    dsimp only [pmQ] at h
    by_cases hlt : s < x + c₁
    · linarith only [hx, hc1, hs, hlt]
    · rw [if_neg hlt] at h; rcases h with ⟨hth, ht1, ht2⟩
      have h1 : t.1 ≤ ea := by
        by_cases hf : t.1 ≤ fl
        · exact le_trans hf hfl
        · rw [if_neg hf] at ht1
          exact le_trans (vApb hx hy hp1 hp2 (hc.2.1 i₁ w₁ hn1).1 ht1) hea
      have h2 : t.2 ≤ eb :=
        le_trans (vApb hc1 (le_min hc2 (by linarith only [hs, hx])) hq1 hq2
          (hc.2.1 i₂ w₂ hn2).1 ht2) heb
      linarith only [hth, h1, h2]
  by_cases h1 : ‖w i₁‖ ≤ m₁
  · exact hsub ha1 h1 hpm.1
  · by_cases h2 : ‖w i₁‖ ≤ m₂
    · exact hsub (le_of_not_ge h1) h2 hpm.2.1
    · by_cases h3 : ‖w i₁‖ ≤ m₃
      · exact hsub (le_of_not_ge h2) h3 hpm.2.2.1
      · exact hsub (le_of_not_ge h3) ha2 hpm.2.2.2

private def NBx (w : Fin 9 → Space 2) (e l u el : Fin 9 → ℝ) : Prop :=
  ∀ i : Fin 9, l i ≤ ‖w i‖ ∧ ‖w i‖ ≤ u i ∧ el i ≤ e i

private lemma nbI3 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (base a₁ a₂ b₁ b₂ el₀ : ℝ) (hl0 : a₁ ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ a₂)
    (hlm : b₁ ≤ ‖w 3‖) (hum : ‖w 3‖ ≤ b₂)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → base ≤ ‖w k‖) (he0 : el₀ ≤ e 0) :
    NBx w e ![a₁, base, base, b₁, base, base, base, base, base]
      ![a₂, rs9, rs9, b₂, rs9, rs9, rs9, rs9, rs9] ![el₀, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have hn (k : Fin 9) (h0 : k.1 ≠ 0 := by norm_num) (h3 : k.1 ≠ 3 := by norm_num) :
      base ≤ ‖w k‖ := hl k (Fin.ne_of_val_ne h0) (Fin.ne_of_val_ne h3)
  intro k; fin_cases k
  · exact ⟨hl0, hu0, he0⟩
  · exact ⟨hn 1, (hc.1 1).2, hc.2.2.1 1⟩
  · exact ⟨hn 2, (hc.1 2).2, hc.2.2.1 2⟩
  · exact ⟨hlm, hum, hc.2.2.1 3⟩
  · exact ⟨hn 4, (hc.1 4).2, hc.2.2.1 4⟩
  · exact ⟨hn 5, (hc.1 5).2, hc.2.2.1 5⟩
  · exact ⟨hn 6, (hc.1 6).2, hc.2.2.1 6⟩
  · exact ⟨hn 7, (hc.1 7).2, hc.2.2.1 7⟩
  · exact ⟨hn 8, (hc.1 8).2, hc.2.2.1 8⟩

private lemma nbI4 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (base a₁ a₂ b₁ b₂ el₀ : ℝ) (hl0 : a₁ ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ a₂)
    (hlm : b₁ ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ b₂)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → base ≤ ‖w k‖) (he0 : el₀ ≤ e 0) :
    NBx w e ![a₁, base, base, base, b₁, base, base, base, base]
      ![a₂, rs9, rs9, rs9, b₂, rs9, rs9, rs9, rs9] ![el₀, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have hn (k : Fin 9) (h0 : k.1 ≠ 0 := by norm_num) (h4 : k.1 ≠ 4 := by norm_num) :
      base ≤ ‖w k‖ := hl k (Fin.ne_of_val_ne h0) (Fin.ne_of_val_ne h4)
  intro k; fin_cases k
  · exact ⟨hl0, hu0, he0⟩
  · exact ⟨hn 1, (hc.1 1).2, hc.2.2.1 1⟩
  · exact ⟨hn 2, (hc.1 2).2, hc.2.2.1 2⟩
  · exact ⟨hn 3, (hc.1 3).2, hc.2.2.1 3⟩
  · exact ⟨hlm, hum, hc.2.2.1 4⟩
  · exact ⟨hn 5, (hc.1 5).2, hc.2.2.1 5⟩
  · exact ⟨hn 6, (hc.1 6).2, hc.2.2.1 6⟩
  · exact ⟨hn 7, (hc.1 7).2, hc.2.2.1 7⟩
  · exact ⟨hn 8, (hc.1 8).2, hc.2.2.1 8⟩

private lemma nbX {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hb : NBx w e l u el) (j : Fin 9) (h : u j < l j := by norm_num [mv9, rs9]) : False :=
  not_lt_of_ge ((hb j).1.trans (hb j).2.1) h

private lemma nbL0 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) :
    (0 : ℝ) ≤ e 1 + e 2 + e 5 + e 6 := by
  linarith only [hc.2.2.1 1, hc.2.2.1 2, hc.2.2.1 5, hc.2.2.1 6]

private lemma f9s :
    (0 : Fin 9) + 1 = 1 ∧ (1 : Fin 9) + 1 = 2 ∧ (2 : Fin 9) + 1 = 3 ∧
      (3 : Fin 9) + 1 = 4 ∧ (4 : Fin 9) + 1 = 5 ∧ (5 : Fin 9) + 1 = 6 ∧
      (6 : Fin 9) + 1 = 7 ∧ (7 : Fin 9) + 1 = 8 ∧ (8 : Fin 9) + 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma mv9 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ) :
    ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 0 = a₀ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 1 = a₁ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 2 = a₂ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 3 = a₃ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 4 = a₄ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 5 = a₅ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 6 = a₆ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 7 = a₇ ∧
      ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] 8 = a₈ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma f9v :
    (0 : Fin 9).1 = 0 ∧ (1 : Fin 9).1 = 1 ∧ (2 : Fin 9).1 = 2 ∧ (3 : Fin 9).1 = 3 ∧
      (4 : Fin 9).1 = 4 ∧ (5 : Fin 9).1 = 5 ∧ (6 : Fin 9).1 = 6 ∧ (7 : Fin 9).1 = 7 ∧
      (8 : Fin 9).1 = 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def bEAt (l u el el' : Fin 9 → ℝ) (k : Fin 9) : Prop :=
  if el' k ≤ el k then True else pbQ (l k) (u k) (l (k + 1)) (u (k + 1)) (el' k)

private lemma nbE {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) (el' : Fin 9 → ℝ)
    (hok : bEAt l u el el' 0 ∧ bEAt l u el el' 1 ∧ bEAt l u el el' 2 ∧ bEAt l u el el' 3 ∧
      bEAt l u el el' 4 ∧ bEAt l u el el' 5 ∧ bEAt l u el el' 6 ∧ bEAt l u el el' 7 ∧
      bEAt l u el el' 8 := by
        norm_num [bEAt, f9s, mv9, rs9] <;>
          norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;> norm_num [pbC]) :
    NBx w e l u el' := fun k =>
  ⟨(hb k).1, (hb k).2.1, by
    have hk : bEAt l u el el' k := by
      fin_cases k
      exacts [hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1,
        hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2]
    dsimp only [bEAt] at hk
    by_cases h : el' k ≤ el k
    · exact h.trans (hb k).2.2
    · rw [if_neg h] at hk
      exact nPE hc k (el' k) (hb k).1 (hb k).2.1 (hb (k + 1)).1 (hb (k + 1)).2.1 hk⟩

private noncomputable def pre9 (el : Fin 9 → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => el 0
  | 2 => el 0 + el 1
  | 3 => el 0 + el 1 + el 2
  | 4 => el 0 + el 1 + el 2 + el 3
  | 5 => el 0 + el 1 + el 2 + el 3 + el 4
  | 6 => el 0 + el 1 + el 2 + el 3 + el 4 + el 5
  | 7 => el 0 + el 1 + el 2 + el 3 + el 4 + el 5 + el 6
  | 8 => el 0 + el 1 + el 2 + el 3 + el 4 + el 5 + el 6 + el 7
  | _ => el 0 + el 1 + el 2 + el 3 + el 4 + el 5 + el 6 + el 7 + el 8

private noncomputable def rA9 (el : Fin 9 → ℝ) (a b : ℕ) : ℝ :=
  if a < b then pre9 el b - pre9 el a
  else if b < a then pre9 el 9 - pre9 el a + pre9 el b
  else 0

private noncomputable def bA9 (el : Fin 9 → ℝ) (c81 lin : ℝ) (m : ℕ) (cm : ℝ) (a b : ℕ) : ℝ :=
  rA9 el a b + max
    ((if 0 < b ∧ b < a then max 0 (c81 - el 8 - el 0) else 0) +
      (if (a < b ∧ a ≤ 1 ∧ 7 ≤ b) ∨ (b < a ∧ (a ≤ 1 ∨ 7 ≤ b ∨ (3 ≤ b ∧ a ≤ 5))) then
        max 0 (lin - el 1 - el 2 - el 5 - el 6) else 0))
    (max
      (if m ≤ b ∧ (a = 0 ∨ b < a) then cm - pre9 el m else 0)
      (if b < a ∧ a ≤ m then cm - (pre9 el 9 - pre9 el m) else 0))

private lemma bA9_le {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {c81 lin cm : ℝ} {m : ℕ}
    (hlin : lin ≤ e 1 + e 2 + e 5 + e 6) (hm : m = 3 ∨ m = 4)
    (hc81 : c81 ≤ el 8 + el 0 ∨ pbQ (l 8) (u 8) (l 1) (u 1) c81)
    (hcm : pbQ (l 0) (u 0) (l (if m = 3 then 3 else 4)) (u (if m = 3 then 3 else 4)) cm)
    (a b : Fin 9) :
    bA9 el c81 lin m cm a.1 b.1 ≤ cArc e a b := by
  have he81 : c81 ≤ e 8 + e 0 := by
    rcases hc81 with h | hp
    · linarith only [h, (hb 8).2.2, (hb 0).2.2]
    · have ha := nPA hc 8 1 c81 (hb 8).1 (hb 8).2.1 (hb 1).1 (hb 1).2.1
        (Fin.ne_of_val_ne (by norm_num)) hp
      linarith only [ha, nE80 hc, vA_comm (w 8) (w 1)]
  let ia : ℕ → Prop := fun x =>
    (a.1 < b.1 ∧ a.1 ≤ x ∧ x < b.1) ∨ (b.1 < a.1 ∧ (a.1 ≤ x ∨ x < b.1))
  have hrw : ∀ f : Fin 9 → ℝ, rA9 f a.1 b.1 =
      (if ia 0 then f 0 else 0) + (if ia 1 then f 1 else 0) + (if ia 2 then f 2 else 0) +
        (if ia 3 then f 3 else 0) + (if ia 4 then f 4 else 0) + (if ia 5 then f 5 else 0) +
        (if ia 6 then f 6 else 0) + (if ia 7 then f 7 else 0) + (if ia 8 then f 8 else 0) := by
    intro f; dsimp only [rA9, ia]
    have ha9 := a.2; have hb9 := b.2
    interval_cases h1 : a.1 <;> interval_cases h2 : b.1 <;> norm_num [pre9] <;> ring
  have hcyc : cArc e a b = rA9 e a.1 b.1 := by
    rw [hrw e]; simp only [cArc, nSum9, f9v, ia]
  rw [hcyc]; dsimp only [bA9]
  have gi : ∀ (k : Fin 9) (n : ℕ),
      (if ia n then el k else 0) ≤ if ia n then e k else 0 := fun k n => by
    by_cases h : ia n
    · rw [if_pos h, if_pos h]; exact (hb k).2.2
    · rw [if_neg h, if_neg h]
  have h0 : rA9 el a.1 b.1 + 0 ≤ rA9 e a.1 b.1 := by
    rw [hrw el, hrw e]
    linarith only [gi 0 0, gi 1 1, gi 2 2, gi 3 3, gi 4 4, gi 5 5, gi 6 6, gi 7 7, gi 8 8]
  have ha9 := a.2; have hb9 := b.2
  have hbase : rA9 el a.1 b.1 +
      ((if 0 < b.1 ∧ b.1 < a.1 then max 0 (c81 - el 8 - el 0) else 0) +
        (if (a.1 < b.1 ∧ a.1 ≤ 1 ∧ 7 ≤ b.1) ∨
          (b.1 < a.1 ∧ (a.1 ≤ 1 ∨ 7 ≤ b.1 ∨ (3 ≤ b.1 ∧ a.1 ≤ 5))) then
          max 0 (lin - el 1 - el 2 - el 5 - el 6) else 0)) ≤ rA9 e a.1 b.1 := by
    have h80 : (if ia 8 then el 8 else 0) + (if ia 0 then el 0 else 0) +
        (if 0 < b.1 ∧ b.1 < a.1 then max 0 (c81 - el 8 - el 0) else 0) ≤
        (if ia 8 then e 8 else 0) + (if ia 0 then e 0 else 0) := by
      by_cases h : 0 < b.1 ∧ b.1 < a.1
      · have h8 : ia 8 := Or.inr ⟨h.2, Or.inl (by omega)⟩
        have h0' : ia 0 := Or.inr ⟨h.2, Or.inr h.1⟩
        rw [if_pos h, if_pos h8, if_pos h0', if_pos h8, if_pos h0']
        rcases max_cases (0 : ℝ) (c81 - el 8 - el 0) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
          rw [hx] <;> linarith only [(hb 8).2.2, (hb 0).2.2, he81]
      · rw [if_neg h]; linarith only [gi 8 8, gi 0 0]
    have h14 : (if ia 1 then el 1 else 0) + (if ia 2 then el 2 else 0) +
        (if ia 5 then el 5 else 0) + (if ia 6 then el 6 else 0) +
        (if (a.1 < b.1 ∧ a.1 ≤ 1 ∧ 7 ≤ b.1) ∨
          (b.1 < a.1 ∧ (a.1 ≤ 1 ∨ 7 ≤ b.1 ∨ (3 ≤ b.1 ∧ a.1 ≤ 5))) then
          max 0 (lin - el 1 - el 2 - el 5 - el 6) else 0) ≤
        (if ia 1 then e 1 else 0) + (if ia 2 then e 2 else 0) +
          (if ia 5 then e 5 else 0) + (if ia 6 then e 6 else 0) := by
      by_cases h : (a.1 < b.1 ∧ a.1 ≤ 1 ∧ 7 ≤ b.1) ∨
          (b.1 < a.1 ∧ (a.1 ≤ 1 ∨ 7 ≤ b.1 ∨ (3 ≤ b.1 ∧ a.1 ≤ 5)))
      · have i1 : ia 1 := by dsimp only [ia]; omega
        have i2 : ia 2 := by dsimp only [ia]; omega
        have i5 : ia 5 := by dsimp only [ia]; omega
        have i6 : ia 6 := by dsimp only [ia]; omega
        rw [if_pos h, if_pos i1, if_pos i2, if_pos i5, if_pos i6,
          if_pos i1, if_pos i2, if_pos i5, if_pos i6]
        rcases max_cases (0 : ℝ) (lin - el 1 - el 2 - el 5 - el 6) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
          rw [hx] <;> linarith only [(hb 1).2.2, (hb 2).2.2, (hb 5).2.2, (hb 6).2.2, hlin]
      · rw [if_neg h]; linarith only [gi 1 1, gi 2 2, gi 5 5, gi 6 6]
    rw [hrw el, hrw e]; linarith only [h80, h14, gi 3 3, gi 4 4, gi 7 7]
  rw [← max_add_add_left, ← max_add_add_left]; refine max_le hbase (max_le ?_ ?_)
  · by_cases h : m ≤ b.1 ∧ (a.1 = 0 ∨ b.1 < a.1); swap; · rw [if_neg h]; exact h0
    rw [if_pos h, hrw el, hrw e]
    have i0 : ia 0 := by dsimp only [ia]; omega
    have i1 : ia 1 := by dsimp only [ia]; omega
    have i2 : ia 2 := by dsimp only [ia]; omega
    rcases hm with rfl | rfl <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at hcm
    · have hc1 : cm ≤ e 0 + (e 1 + (e 2 + 0)) := nAS hc 0 3
        (nPA hc 0 3 cm (hb 0).1 (hb 0).2.1 (hb 3).1 (hb 3).2.1
          (Fin.ne_of_val_ne (by norm_num)) hcm)
      have hp : pre9 el 3 = el 0 + el 1 + el 2 := rfl
      simp only [hp, if_pos i0, if_pos i1, if_pos i2]
      linarith only [hc1, gi 3 3, gi 4 4, gi 5 5, gi 6 6, gi 7 7, gi 8 8]
    · have i3 : ia 3 := by dsimp only [ia]; omega
      have hc1 : cm ≤ e 0 + (e 1 + (e 2 + (e 3 + 0))) := nAS hc 0 4
        (nPA hc 0 4 cm (hb 0).1 (hb 0).2.1 (hb 4).1 (hb 4).2.1
          (Fin.ne_of_val_ne (by norm_num)) hcm)
      have hp : pre9 el 4 = el 0 + el 1 + el 2 + el 3 := rfl
      simp only [hp, if_pos i0, if_pos i1, if_pos i2, if_pos i3]
      linarith only [hc1, gi 4 4, gi 5 5, gi 6 6, gi 7 7, gi 8 8]
  · by_cases h : b.1 < a.1 ∧ a.1 ≤ m; swap; · rw [if_neg h]; exact h0
    rw [if_pos h, hrw el, hrw e]
    have i4 : ia 4 := by dsimp only [ia]; omega
    have i5 : ia 5 := by dsimp only [ia]; omega
    have i6 : ia 6 := by dsimp only [ia]; omega
    have i7 : ia 7 := by dsimp only [ia]; omega
    have i8 : ia 8 := by dsimp only [ia]; omega
    rcases hm with rfl | rfl <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at hcm
    · have i3 : ia 3 := by dsimp only [ia]; omega
      have hc2 : cm ≤ e 3 + (e 4 + (e 5 + (e 6 + (e 7 + (e 8 + 0))))) := nAS' hc 3 6
        (nPA hc 0 3 cm (hb 0).1 (hb 0).2.1 (hb 3).1 (hb 3).2.1
          (Fin.ne_of_val_ne (by norm_num)) hcm)
      have hp : pre9 el 9 - pre9 el 3 = el 3 + el 4 + el 5 + el 6 + el 7 + el 8 := by
        change (el 0 + el 1 + el 2 + el 3 + el 4 + el 5 + el 6 + el 7 + el 8) -
          (el 0 + el 1 + el 2) = _; ring
      simp only [hp, if_pos i3, if_pos i4, if_pos i5, if_pos i6, if_pos i7, if_pos i8]
      linarith only [hc2, gi 0 0, gi 1 1, gi 2 2]
    · have hc2 : cm ≤ e 4 + (e 5 + (e 6 + (e 7 + (e 8 + 0)))) := nAS' hc 4 5
        (nPA hc 0 4 cm (hb 0).1 (hb 0).2.1 (hb 4).1 (hb 4).2.1
          (Fin.ne_of_val_ne (by norm_num)) hcm)
      have hp : pre9 el 9 - pre9 el 4 = el 4 + el 5 + el 6 + el 7 + el 8 := by
        change (el 0 + el 1 + el 2 + el 3 + el 4 + el 5 + el 6 + el 7 + el 8) -
          (el 0 + el 1 + el 2 + el 3) = _; ring
      simp only [hp, if_pos i4, if_pos i5, if_pos i6, if_pos i7, if_pos i8]
      linarith only [hc2, gi 0 0, gi 1 1, gi 2 2, gi 3 3]

private def bEQ (l u el : Fin 9 → ℝ) (m : ℕ) (c81 cm : ℝ) : Prop :=
  (m = 3 ∨ m = 4) ∧ (if c81 ≤ el 8 + el 0 then True else pbQ (l 8) (u 8) (l 1) (u 1) c81) ∧
    pbQ (l 0) (u 0) (l (if m = 3 then 3 else 4)) (u (if m = 3 then 3 else 4)) cm

private lemma bEQ_81 {l u el : Fin 9 → ℝ} {m : ℕ} {c81 cm : ℝ} (h : bEQ l u el m c81 cm) :
    c81 ≤ el 8 + el 0 ∨ pbQ (l 8) (u 8) (l 1) (u 1) c81 := by
  by_cases hc : c81 ≤ el 8 + el 0
  · exact Or.inl hc
  · have h2 := h.2.1; rw [if_neg hc] at h2; exact Or.inr h2

private def bSQ (u el : Fin 9 → ℝ) (c81 lin : ℝ) (m : ℕ) (cm : ℝ) (i j : Fin 9) (s : ℝ) :
    Prop :=
  if u i + u j ≤ s then True
  else rsQ (max 0 (392699 / 125000 -
    min (bA9 el c81 lin m cm i.1 j.1) (bA9 el c81 lin m cm j.1 i.1))) s

private lemma bSQ_le {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {c81 lin cm : ℝ} {m : ℕ}
    (hlin : lin ≤ e 1 + e 2 + e 5 + e 6) (hext : bEQ l u el m c81 cm)
    {i j : Fin 9} (hij : i ≠ j) {s : ℝ} (hs : bSQ u el c81 lin m cm i j s) :
    ‖w i‖ + ‖w j‖ ≤ s := by
  dsimp only [bSQ] at hs
  by_cases h : u i + u j ≤ s
  · linarith only [(hb i).2.1, (hb j).2.1, h]
  · rw [if_neg h] at hs; have hrs := hs
    have h1 := bA9_le hc hb hlin hext.1 (bEQ_81 hext) hext.2.2 i j
    have h2 := bA9_le hc hb hlin hext.1 (bEQ_81 hext) hext.2.2 j i
    have hang : 392699 / 125000 - max 0 (392699 / 125000 -
        min (bA9 el c81 lin m cm i.1 j.1) (bA9 el c81 lin m cm j.1 i.1)) ≤
        vAng (w i) (w j) := by
      rw [hc.2.2.2.2 i j hij]
      linarith only [min_le_min h1 h2, le_max_right (0 : ℝ) (392699 / 125000 -
        min (bA9 el c81 lin m cm i.1 j.1) (bA9 el c81 lin m cm j.1 i.1))]
    exact nRsm (hc.1 i).1 (hc.1 j).1 (hc.2.1 i j hij).2 hang hrs

private lemma nbC {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (cut : Fin 9) (c81 cm : ℝ)
    (hok : bEQ l u el m c81 cm ∧
      (3141593 / 500000 : ℝ) < el cut + bA9 el c81 lin m cm (cut + 1).1 cut.1 := by
        norm_num [mv9, f9s, f9v, rs9, bEQ, bA9, rA9, pre9, pbQ, cLb] <;>
          norm_num [cL6, cL6s, cL8s]
        norm_num [pbC]) : False := by
  have hne : cut + 1 ≠ cut := fun h => by
    have : (cut.1 + 1) % 9 = cut.1 := congrArg Fin.val h; omega
  have harc := bA9_le hc hb hlin hok.1.1 (bEQ_81 hok.1) hok.1.2.2 (cut + 1) cut
  have hsym := cA_sym e hne
  have h1 : cArc e cut (cut + 1) = e cut := by fin_cases cut <;> simp [cArc, nSum9]
  rw [h1, nSum9, hc.2.2.2.1] at hsym
  linarith only [hok.2, (hb cut).2.2, harc, hsym, pi_lt6]

private lemma nbL7 {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm s15 s26 s37 nl : ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hok : bSQ u el c81 lin m cm 1 5 s15 ∧ bSQ u el c81 lin m cm 2 6 s26 ∧
      bSQ u el c81 lin m cm 3 7 s37 ∧
      (18 / 25 : ℝ) ≤ l 1 ∧ (18 / 25 : ℝ) ≤ l 2 ∧ (18 / 25 : ℝ) ≤ l 3 ∧
      (18 / 25 : ℝ) ≤ l 5 ∧ (18 / 25 : ℝ) ≤ l 6 ∧ (18 / 25 : ℝ) ≤ l 7 ∧
      nl ≤ 4 * (3363 / 2000) - (7 / 20) * (max s15 (254893 / 100000) +
        2 * max s26 (254893 / 100000) + max s37 (254893 / 100000)) := by
          norm_num [mv9, rs9, bSQ] <;> norm_num [mv9, rs9, f9v, bA9, rA9, pre9, rsQ, cL6, cL6s]) :
    nl ≤ e 1 + e 2 + e 5 + e 6 :=
  nLinA hc (Or.inl ⟨rfl, rfl⟩) nl
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hok.1)
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hok.2.1)
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hok.2.2.1)
    (hb 1).1 (hb 2).1 (hb 3).1 (hb 5).1 (hb 6).1 (hb 7).1 hok.2.2.2

private lemma nbL8 {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm s15 s26 s37 nl : ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hok : bSQ u el c81 lin m cm 1 5 s15 ∧ bSQ u el c81 lin m cm 2 6 s26 ∧
      bSQ u el c81 lin m cm 3 7 s37 ∧
      (4 / 5 : ℝ) ≤ l 1 ∧ (4 / 5 : ℝ) ≤ l 2 ∧ (4 / 5 : ℝ) ≤ l 3 ∧
      (4 / 5 : ℝ) ≤ l 5 ∧ (4 / 5 : ℝ) ≤ l 6 ∧ (4 / 5 : ℝ) ≤ l 7 ∧
      nl ≤ 4 * (843 / 500) - (7 / 20) * (max s15 (254893 / 100000) +
        2 * max s26 (254893 / 100000) + max s37 (254893 / 100000)) := by
          norm_num [mv9, rs9, bSQ] <;> norm_num [mv9, rs9, f9v, bA9, rA9, pre9, rsQ, cL6, cL6s]) :
    nl ≤ e 1 + e 2 + e 5 + e 6 :=
  nLinA hc (Or.inr ⟨rfl, rfl⟩) nl
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hok.1)
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hok.2.1)
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hok.2.2.1)
    (hb 1).1 (hb 2).1 (hb 3).1 (hb 5).1 (hb 6).1 (hb 7).1 hok.2.2.2

private def bR1 (l u el : Fin 9 → ℝ) (c81 lin : ℝ) (m : ℕ) (cm : ℝ) (i j : Fin 9) (r : ℝ) :
    Prop :=
  i.1 ≠ j.1 ∧
    rdQ (l i) (u i) (3141593 / 500000 -
      if (j.1 + 9 - i.1) % 9 ≤ 4 then bA9 el c81 lin m cm j.1 i.1
      else bA9 el c81 lin m cm i.1 j.1) r

private lemma bR1_le {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {c81 lin cm : ℝ} {m : ℕ}
    (hlin : lin ≤ e 1 + e 2 + e 5 + e 6) (hext : bEQ l u el m c81 cm)
    {i j : Fin 9} {r : ℝ} (h : bR1 l u el c81 lin m cm i j r) :
    r ≤ ‖w j‖ := by
  have hij : i ≠ j := Fin.ne_of_val_ne h.1
  have hsym := cA_sym e hij
  rw [nSum9, hc.2.2.2.1] at hsym
  have hang : vAng (w i) (w j) ≤ 3141593 / 500000 -
      if (j.1 + 9 - i.1) % 9 ≤ 4 then bA9 el c81 lin m cm j.1 i.1
      else bA9 el c81 lin m cm i.1 j.1 := by
    rw [hc.2.2.2.2 i j hij]
    by_cases hd : (j.1 + 9 - i.1) % 9 ≤ 4
    · rw [if_pos hd]
      have h2 := bA9_le hc hb hlin hext.1 (bEQ_81 hext) hext.2.2 j i
      exact (min_le_left _ _).trans (by linarith only [h2, hsym, pi_lt6])
    · rw [if_neg hd]
      have h1 := bA9_le hc hb hlin hext.1 (bEQ_81 hext) hext.2.2 i j
      exact (min_le_right _ _).trans (by linarith only [h1, hsym, pi_lt6])
  exact nRdk (hb i).1 (hb i).2.1 (hc.1 j).1 (hc.2.1 i j hij).1 hang h.2

private def bRA (l l' u el : Fin 9 → ℝ) (c81 lin : ℝ) (m : ℕ) (cm : ℝ) (j : Fin 9) : Prop :=
  if l' j ≤ l j then True
  else bR1 l u el c81 lin m cm 0 j (l' j) ∨
    bR1 l u el c81 lin m cm (if m = 3 then 3 else 4) j (l' j)

private lemma bRA_le {w : Fin 9 → Space 2} {e l l' u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {c81 lin cm : ℝ} {m : ℕ}
    (hlin : lin ≤ e 1 + e 2 + e 5 + e 6) (hext : bEQ l u el m c81 cm)
    {j : Fin 9} (hj : bRA l l' u el c81 lin m cm j) : l' j ≤ ‖w j‖ := by
  dsimp only [bRA] at hj
  by_cases h : l' j ≤ l j
  · exact h.trans (hb j).1
  · rw [if_neg h] at hj; exact hj.elim (bR1_le hc hb hlin hext) (bR1_le hc hb hlin hext)

private lemma nbD {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm : ℝ) (l' : Fin 9 → ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hok : bRA l l' u el c81 lin m cm 0 ∧ bRA l l' u el c81 lin m cm 1 ∧
      bRA l l' u el c81 lin m cm 2 ∧ bRA l l' u el c81 lin m cm 3 ∧
      bRA l l' u el c81 lin m cm 4 ∧ bRA l l' u el c81 lin m cm 5 ∧
      bRA l l' u el c81 lin m cm 6 ∧ bRA l l' u el c81 lin m cm 7 ∧
      bRA l l' u el c81 lin m cm 8 := by
        norm_num [bRA, mv9, rs9] <;> norm_num [mv9, rs9, f9v, bR1, bA9, rA9, pre9] <;>
          norm_num [rdQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;> norm_num [rdC]) :
    NBx w e l' u el := fun j =>
  ⟨(show bRA l l' u el c81 lin m cm j by
      fin_cases j
      exacts [hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1,
        hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2]) |>
      bRA_le hc hb hlin hext, (hb j).2.1, (hb j).2.2⟩

private lemma nbD0 {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm : ℝ) {eh0 : ℝ} (heh0 : e 0 ≤ eh0) (l' : Fin 9 → ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hok : bRA l l' u el c81 lin m cm 0 ∧
      (if l' 1 ≤ l 1 then True else rdQ (l 0) (u 0) eh0 (l' 1) ∨
        bRA l l' u el c81 lin m cm 1) ∧
      bRA l l' u el c81 lin m cm 2 ∧ bRA l l' u el c81 lin m cm 3 ∧
      bRA l l' u el c81 lin m cm 4 ∧ bRA l l' u el c81 lin m cm 5 ∧
      bRA l l' u el c81 lin m cm 6 ∧ bRA l l' u el c81 lin m cm 7 ∧
      bRA l l' u el c81 lin m cm 8 := by
        norm_num [bRA, mv9, rs9] <;> norm_num [mv9, rs9, f9v, bR1, bA9, rA9, pre9] <;>
          norm_num [rdQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;> norm_num [rdC]) :
    NBx w e l' u el := fun j =>
  ⟨(show (j = 1 ∧ rdQ (l 0) (u 0) eh0 (l' 1)) ∨ bRA l l' u el c81 lin m cm j by
      have h1' : (1 = (1 : Fin 9) ∧ rdQ (l 0) (u 0) eh0 (l' 1)) ∨
          bRA l l' u el c81 lin m cm 1 := by
        by_cases hle : l' 1 ≤ l 1
        · exact Or.inr (by simp only [bRA, if_pos hle])
        · have h2 := hok.2.1; rw [if_neg hle] at h2; exact h2.imp_left fun h => ⟨rfl, h⟩
      fin_cases j
      exacts [Or.inr hok.1, h1', Or.inr hok.2.2.1,
        Or.inr hok.2.2.2.1, Or.inr hok.2.2.2.2.1, Or.inr hok.2.2.2.2.2.1,
        Or.inr hok.2.2.2.2.2.2.1, Or.inr hok.2.2.2.2.2.2.2.1,
        Or.inr hok.2.2.2.2.2.2.2.2]).elim
      (fun ⟨hj, hrd⟩ => hj ▸ ncfg_rd0 hc eh0 (l' 1) (hb 0).1 (hb 0).2.1 heh0 hrd)
      (bRA_le hc hb hlin hext),
    (hb j).2.1, (hb j).2.2⟩

private def bO1 (l el : Fin 9 → ℝ) (c81 lin : ℝ) (m : ℕ) (cm : ℝ) (j v : Fin 9) (ahi : ℝ) :
    Prop :=
  roQ (l v)
    (max 0 (392699 / 125000 -
      min (bA9 el c81 lin m cm j.1 v.1) (bA9 el c81 lin m cm v.1 j.1))) ahi

private lemma f9o :
    (0 : Fin 9) + 4 = 4 ∧ (1 : Fin 9) + 4 = 5 ∧ (2 : Fin 9) + 4 = 6 ∧ (3 : Fin 9) + 4 = 7 ∧
      (4 : Fin 9) + 4 = 8 ∧ (5 : Fin 9) + 4 = 0 ∧ (6 : Fin 9) + 4 = 1 ∧ (7 : Fin 9) + 4 = 2 ∧
      (8 : Fin 9) + 4 = 3 ∧ (0 : Fin 9) + 5 = 5 ∧ (1 : Fin 9) + 5 = 6 ∧ (2 : Fin 9) + 5 = 7 ∧
      (3 : Fin 9) + 5 = 8 ∧ (4 : Fin 9) + 5 = 0 ∧ (5 : Fin 9) + 5 = 1 ∧ (6 : Fin 9) + 5 = 2 ∧
      (7 : Fin 9) + 5 = 3 ∧ (8 : Fin 9) + 5 = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def bOA (l u u' el : Fin 9 → ℝ) (c81 lin : ℝ) (m : ℕ) (cm : ℝ) (j : Fin 9) : Prop :=
  if u j ≤ u' j then True
  else bO1 l el c81 lin m cm j (j + 4) (u' j) ∨ bO1 l el c81 lin m cm j (j + 5) (u' j)

private lemma nbO {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm : ℝ) (u' : Fin 9 → ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hok' : bOA l u u' el c81 lin m cm 0 ∧ bOA l u u' el c81 lin m cm 1 ∧
      bOA l u u' el c81 lin m cm 2 ∧ bOA l u u' el c81 lin m cm 3 ∧
      bOA l u u' el c81 lin m cm 4 ∧ bOA l u u' el c81 lin m cm 5 ∧
      bOA l u u' el c81 lin m cm 6 ∧ bOA l u u' el c81 lin m cm 7 ∧
      bOA l u u' el c81 lin m cm 8 := by
        norm_num [bOA, mv9, rs9] <;>
          norm_num [f9o, mv9, rs9, f9v, bO1, bA9, rA9, pre9] <;>
          norm_num [roQ, cL6, cL6s] <;> norm_num [roC]) :
    NBx w e l u' el := by
  have hstep : ∀ (j v : Fin 9), j ≠ v → bO1 l el c81 lin m cm j v (u' j) → ‖w j‖ ≤ u' j := by
    intro j v hjv hro
    have h1 := bA9_le hc hb hlin hext.1 (bEQ_81 hext) hext.2.2 j v
    have h2 := bA9_le hc hb hlin hext.1 (bEQ_81 hext) hext.2.2 v j
    have hang : 392699 / 125000 - max 0 (392699 / 125000 -
        min (bA9 el c81 lin m cm j.1 v.1) (bA9 el c81 lin m cm v.1 j.1)) ≤
        vAng (w j) (w v) := by
      rw [hc.2.2.2.2 j v hjv]
      linarith only [min_le_min h1 h2, le_max_right (0 : ℝ) (392699 / 125000 -
        min (bA9 el c81 lin m cm j.1 v.1) (bA9 el c81 lin m cm v.1 j.1))]
    exact nRop (hc.1 j).1 (hc.1 v).1 (hb v).1 (hc.2.1 j v hjv).2 hang hro
  have hok : ∀ j : Fin 9, bOA l u u' el c81 lin m cm j := fun j => by
    fin_cases j
    exacts [hok'.1, hok'.2.1, hok'.2.2.1, hok'.2.2.2.1, hok'.2.2.2.2.1, hok'.2.2.2.2.2.1,
      hok'.2.2.2.2.2.2.1, hok'.2.2.2.2.2.2.2.1, hok'.2.2.2.2.2.2.2.2]
  refine fun j => ⟨(hb j).1, ?_, (hb j).2.2⟩
  have hj := hok j; dsimp only [bOA] at hj
  by_cases h : u j ≤ u' j
  · exact (hb j).2.1.trans h
  · rw [if_neg h] at hj
    rcases hj with h4 | h5
    · exact hstep j (j + 4) (fun h => by have : j.1 = (j.1 + 4) % 9 := congrArg Fin.val h; omega) h4
    · exact hstep j (j + 5) (fun h => by have : j.1 = (j.1 + 5) % 9 := congrArg Fin.val h; omega) h5

private lemma nbP3 {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm s m₁ m₂ m₃ : ℝ) (t₀ t₁ t₂ t₃ : ℝ × ℝ) (th : ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hs : bSQ u el c81 lin m cm 3 7 s := by
      norm_num [mv9, rs9, bSQ] <;> norm_num [mv9, rs9, f9v, bA9, rA9, pre9, rsQ, cL6, cL6s])
    (hpm : pmQ (l 3) m₁ (l 4) (u 4) (l 7) (u 7) (l 8) (u 8) s 0 t₀ th ∧
      pmQ m₁ m₂ (l 4) (u 4) (l 7) (u 7) (l 8) (u 8) s 0 t₁ th ∧
      pmQ m₂ m₃ (l 4) (u 4) (l 7) (u 7) (l 8) (u 8) s 0 t₂ th ∧
      pmQ m₃ (u 3) (l 4) (u 4) (l 7) (u 7) (l 8) (u 8) s 0 t₃ th := by
        norm_num [mv9, rs9, pmQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
          norm_num [pbC]) :
    th ≤ e 3 + e 7 :=
  ncfg_pm hc 3 4 7 8 0 m₁ m₂ m₃ t₀ t₁ t₂ t₃ th (nEGe hc 3) (nEGe hc 7)
    (hc.2.2.1 3) (hb 3).1 (hb 3).2.1 (hb 4).1 (hb 4).2.1 (hb 7).1 (hb 7).2.1 (hb 8).1 (hb 8).2.1
    (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hs)
    (Fin.ne_of_val_ne (by norm_num)) (Fin.ne_of_val_ne (by norm_num)) hpm

private lemma nbP1 {w : Fin 9 → Space 2} {e l u el : Fin 9 → ℝ}
    (hc : NCf w e) (hb : NBx w e l u el) {lin : ℝ} (hlin : lin ≤ e 1 + e 2 + e 5 + e 6)
    (m : ℕ) (c81 cm s m₁ m₂ m₃ : ℝ) (t₀ t₁ t₂ t₃ : ℝ × ℝ) (th : ℝ)
    (hext : bEQ l u el m c81 cm := by
      norm_num [mv9, rs9, bEQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
        norm_num [pbC])
    (hs : bSQ u el c81 lin m cm 1 5 s := by
      norm_num [mv9, rs9, bSQ] <;> norm_num [mv9, rs9, f9v, bA9, rA9, pre9, rsQ, cL6, cL6s])
    (hpm : pmQ (l 1) m₁ (l 8) (u 8) (l 5) (u 5) (l 4) (u 4) s (el 8 + el 0) t₀ th ∧
      pmQ m₁ m₂ (l 8) (u 8) (l 5) (u 5) (l 4) (u 4) s (el 8 + el 0) t₁ th ∧
      pmQ m₂ m₃ (l 8) (u 8) (l 5) (u 5) (l 4) (u 4) s (el 8 + el 0) t₂ th ∧
      pmQ m₃ (u 1) (l 8) (u 8) (l 5) (u 5) (l 4) (u 4) s (el 8 + el 0) t₃ th := by
        norm_num [mv9, rs9, pmQ] <;> norm_num [pbQ, cLb] <;> norm_num [cL6, cL6s, cL8s] <;>
          norm_num [pbC]) :
    th ≤ (e 8 + e 0) + e 4 :=
  ncfg_pm hc 1 8 5 4 (el 8 + el 0) m₁ m₂ m₃ t₀ t₁ t₂ t₃ th (nE80 hc)
    (vA_comm (w 4) (w 5) ▸ nEGe hc 4)
    (add_le_add (hb 8).2.2 (hb 0).2.2) (hb 1).1 (hb 1).2.1 (hb 8).1 (hb 8).2.1 (hb 5).1 (hb 5).2.1
    (hb 4).1 (hb 4).2.1 (bSQ_le hc hb hlin hext (Fin.ne_of_val_ne (by norm_num)) hs)
    (Fin.ne_of_val_ne (by norm_num)) (Fin.ne_of_val_ne (by norm_num)) hpm

private lemma c2b_0_s2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (91 / 200
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 5037 / 10000) (hlm : 4963 / 10000 ≤ ‖w 3‖) (hum : ‖w 3‖ ≤
    221 / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → 13 / 20 ≤ ‖w k‖) : False := by
  have b0 := nbI3 hc (13 / 20) (91 / 200) (5037 / 10000) (4963 / 10000) (221 / 400) 0 hl0 hu0 hlm
    hum hl (hc.2.2.1 0)
  have b1 := nbE hc b0 ![5291 / 10000, 3747 / 5000, 6087 / 10000, 6087 / 10000, 3747 / 5000, 3747 /
    5000, 3747 / 5000, 3747 / 5000, 5291 / 10000]
  exact nbC hc b1 (nbL0 hc) 3 3 (5291 / 5000) (12427 / 5000)

private lemma c2b_0_s3 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (91 / 200
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 5037 / 10000) (hlm : 4963 / 10000 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤
    221 / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 13 / 20 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (13 / 20) (91 / 200) (5037 / 10000) (4963 / 10000) (221 / 400) 0 hl0 hu0 hlm
    hum hl (hc.2.2.1 0)
  have b1 := nbE hc b0 ![5291 / 10000, 3747 / 5000, 3747 / 5000, 6087 / 10000, 6087 / 10000, 3747 /
    5000, 3747 / 5000, 3747 / 5000, 5291 / 10000]
  have b2 := nbD hc b1 (nbL0 hc) 4 (5291 / 5000) (12427 / 5000) ![91 / 200, 12667 / 10000, 8799 /
    10000, 1557 / 1250, 2519 / 5000, 1557 / 1250, 4037 / 5000, 8799 / 10000, 12667 / 10000]
  have b3 := nbO hc b2 (nbL0 hc) 4 (5291 / 5000) (12427 / 5000) ![5037 / 10000, 13621 / 10000, rs9,
    rs9, 221 / 400, 13411 / 10000, rs9, 13621 / 10000, rs9]
  have b4 := nbE hc b3 ![1353 / 2500, 1501 / 2000, 3747 / 5000, 1551 / 2500, 339 / 500, 1891 /
    2500, 1501 / 2000, 1501 / 2000, 5291 / 10000]
  have b5 := nbD hc b4 (nbL0 hc) 4 (10703 / 10000) (12427 / 5000) ![921 / 2000, 13047 / 10000, 927
    / 1000, 809 / 625, 2547 / 5000, 791 / 625, 411 / 500, 1867 / 2000, 2619 / 2000]
  have b6 := nbO hc b5 (nbL0 hc) 4 (10703 / 10000) (12427 / 5000) ![5037 / 10000, 2643 / 2000, rs9,
    13473 / 10000, 221 / 400, 1603 / 1250, 3379 / 2500, 807 / 625, 13623 / 10000]
  have b7 := nbE hc b6 ![6641 / 10000, 3809 / 5000, 7547 / 10000, 6713 / 10000, 4033 / 5000, 7771 /
    10000, 1937 / 2500, 771 / 1000, 2763 / 5000]
  exact nbC hc b7 (nbL0 hc) 4 0 (12167 / 10000) (12427 / 5000)

private lemma c2b_1_s2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (5037 /
    10000 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 221 / 400) (hlm : 5037 / 10000 ≤ ‖w 3‖) (hum : ‖w 3‖ ≤
    221 / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → 13 / 20 ≤ ‖w k‖) : False := by
  have b0 := nbI3 hc (13 / 20) (5037 / 10000) (221 / 400) (5037 / 10000) (221 / 400) 0 hl0 hu0 hlm
    hum hl (hc.2.2.1 0)
  have b1 := nbE hc b0 ![6203 / 10000, 3747 / 5000, 6203 / 10000, 6203 / 10000, 3747 / 5000, 3747 /
    5000, 3747 / 5000, 3747 / 5000, 6203 / 10000]
  exact nbC hc b1 (nbL0 hc) 3 3 (6203 / 5000) (11313 / 5000)

private lemma c2b_1_s3 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (5037 /
    10000 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 221 / 400) (hlm : 5037 / 10000 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤
    221 / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 13 / 20 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (13 / 20) (5037 / 10000) (221 / 400) (5037 / 10000) (221 / 400) 0 hl0 hu0 hlm
    hum hl (hc.2.2.1 0)
  have b1 := nbE hc b0 ![6203 / 10000, 3747 / 5000, 3747 / 5000, 6203 / 10000, 6203 / 10000, 3747 /
    5000, 3747 / 5000, 3747 / 5000, 6203 / 10000]
  have b2 := nbD hc b1 (nbL0 hc) 4 (6203 / 5000) (11313 / 5000) ![5037 / 10000, 6711 / 5000, 367 /
    400, 6711 / 5000, 5037 / 10000, 6711 / 5000, 367 / 400, 367 / 400, 6711 / 5000]
  have b3 := nbO hc b2 (nbL0 hc) 4 (6203 / 5000) (11313 / 5000) ![221 / 400, 12593 / 10000, rs9,
    12593 / 10000, 221 / 400, 12593 / 10000, 12593 / 10000, 12593 / 10000, 12593 / 10000]
  exact nbX b3 1

private lemma c2b_2_s2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (91 / 200
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 57 / 100) (hlm : 221 / 400 ≤ ‖w 3‖) (hum : ‖w 3‖ ≤ 13 / 20)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → 13 / 20 ≤ ‖w k‖) : False := by
  have b0 := nbI3 hc (13 / 20) (91 / 200) (57 / 100) (221 / 400) (13 / 20) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![5291 / 10000, 3747 / 5000, 273 / 400, 273 / 400, 3747 / 5000, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 5291 / 10000]
  have b2 := nbD hc b1 (nbL0 hc) 3 (5291 / 5000) (9593 / 5000) ![1017 / 2000, 2653 / 2000, 2611 /
    2000, 1183 / 2000, 2611 / 2000, 7769 / 10000, 13 / 20, 9293 / 10000, 2653 / 2000]
  have b3 := nbO hc b2 (nbL0 hc) 3 (5291 / 5000) (9593 / 5000) ![57 / 100, rs9, rs9, 13 / 20, 3073
    / 2500, 6237 / 5000, 3171 / 2500, 2713 / 2000, 6251 / 5000]
  exact nbX b3 4

private lemma c2b_2_s3 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (91 / 200
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 57 / 100) (hlm : 221 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 13 / 20)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 13 / 20 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (13 / 20) (91 / 200) (57 / 100) (221 / 400) (13 / 20) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![5291 / 10000, 3747 / 5000, 3747 / 5000, 273 / 400, 273 / 400, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 5291 / 10000]
  have b2 := nbD hc b1 (nbL0 hc) 4 (5291 / 5000) (9593 / 5000) ![91 / 200, 2653 / 2000, 9293 /
    10000, 2611 / 2000, 221 / 400, 2611 / 2000, 7769 / 10000, 9293 / 10000, 2653 / 2000]
  have b3 := nbO hc b2 (nbL0 hc) 4 (5291 / 5000) (9593 / 5000) ![57 / 100, 3171 / 2500, rs9, 2671 /
    2000, 13 / 20, 6237 / 5000, 2671 / 2000, 3171 / 2500, 2713 / 2000]
  exact nbX b3 1

private lemma c3a_0 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (7 / 20 :
    ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hlm : 109 / 200 ≤ ‖w 3‖) (hum : ‖w 3‖ ≤ 13 / 20)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI3 hc (18 / 25) (7 / 20) (91 / 200) (109 / 200) (13 / 20) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![0, 3747 / 5000, 6743 / 10000, 6743 / 10000, 3747 / 5000, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 0]
  have b2 := nbD hc b1 (nbL0 hc) 3 (3747 / 5000) (5619 / 2500) ![959 / 2500, 5383 / 5000, 11 / 10,
    2903 / 5000, 11587 / 10000, 18 / 25, 1923 / 2500, 138 / 125, 13193 / 10000]
  have b3 := nbO hc b2 (nbL0 hc) 3 (3747 / 5000) (5619 / 2500) ![91 / 200, rs9, rs9, 13 / 20, 3113
    / 2500, rs9, rs9, rs9, rs9]
  have b4 := nbE hc b3 ![517 / 2000, 3747 / 5000, 3549 / 5000, 4549 / 5000, 488 / 625, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 517 / 2000]
  exact nbC hc b4 (nbL0 hc) 3 3 (3747 / 5000) (5619 / 2500)

private lemma c3a_1_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b6 : NBx w e
    ![3331 / 10000, 721 / 625, 1529 / 1250, 13 / 20, 117 / 100, 18 / 25, 7381 / 10000, 2141 / 2000,
    3199 / 2500] ![91 / 200, rs9, rs9, 18 / 25, 12751 / 10000, rs9, 533 / 400, rs9, rs9] ![0, 3747 /
    5000, 1897 / 2500, 4101 / 5000, 7613 / 10000, 3747 / 5000, 3747 / 5000, 3747 / 5000, 0]) : False
    := by
  have b7 := nbE hc b6 ![0, 3747 / 5000, 1897 / 2500, 443 / 500, 7737 / 10000, 1897 / 2500, 1897 /
    2500, 3747 / 5000, 0]
  have b8 := nbD hc b7 (nbL0 hc) 3 (3747 / 5000) (1252 / 625) ![703 / 2000, 2377 / 2000, 162 / 125,
    13 / 20, 11981 / 10000, 18 / 25, 1539 / 2000, 221 / 200, 6529 / 5000]
  have b9 := nbO hc b8 (nbL0 hc) 3 (3747 / 5000) (1252 / 625) ![91 / 200, rs9, rs9, 18 / 25, 2493 /
    2000, 1707 / 1250, 12589 / 10000, rs9, 6771 / 5000]
  have b10 := nbE hc b9 ![0, 3747 / 5000, 1897 / 2500, 9241 / 10000, 3903 / 5000, 7777 / 10000, 486
    / 625, 941 / 1250, 0]
  have b11 := nbD hc b10 (nbL0 hc) 3 (941 / 1250) (1252 / 625) ![3709 / 10000, 12243 / 10000, 3399
    / 2500, 13 / 20, 6197 / 5000, 18 / 25, 397 / 500, 569 / 500, 13347 / 10000]
  have b12 := nbO hc b11 (nbL0 hc) 3 (941 / 1250) (1252 / 625) ![91 / 200, rs9, rs9, 18 / 25, 12153
    / 10000, 13269 / 10000, 11933 / 10000, rs9, 6553 / 5000]
  exact nbX b12 4

private lemma c3a_1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (7 / 25 :
    ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hlm : 13 / 20 ≤ ‖w 3‖) (hum : ‖w 3‖ ≤ 18 / 25) (hl
    : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI3 hc (18 / 25) (7 / 25) (91 / 200) (13 / 20) (18 / 25) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![0, 3747 / 5000, 1897 / 2500, 1897 / 2500, 3747 / 5000, 3747 / 5000, 3747 /
    5000, 3747 / 5000, 0]
  have b2 := nbD hc b1 (nbL0 hc) 3 (3747 / 5000) (1252 / 625) ![643 / 2000, 559 / 500, 1449 / 1250,
    13 / 20, 1449 / 1250, 18 / 25, 18 / 25, 5169 / 5000, 6163 / 5000]
  have b3 := nbO hc b2 (nbL0 hc) 3 (3747 / 5000) (1252 / 625) ![91 / 200, rs9, rs9, 18 / 25, 13231
    / 10000, rs9, rs9, rs9, rs9]
  have b4 := nbE hc b3 ![0, 3747 / 5000, 1897 / 2500, 4101 / 5000, 7613 / 10000, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 0]
  have b5 := nbD hc b4 (nbL0 hc) 3 (3747 / 5000) (1252 / 625) ![3331 / 10000, 721 / 625, 1529 /
    1250, 13 / 20, 117 / 100, 18 / 25, 7381 / 10000, 2141 / 2000, 3199 / 2500]
  have b6 := nbO hc b5 (nbL0 hc) 3 (3747 / 5000) (1252 / 625) ![91 / 200, rs9, rs9, 18 / 25, 12751
    / 10000, rs9, 533 / 400, rs9, rs9]
  exact c3a_1_p1 hc b6

private lemma c3b_0 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (257 / 625
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hlm : 109 / 200 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 368 /
    625) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (18 / 25) (257 / 625) (91 / 200) (109 / 200) (368 / 625) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![3991 / 10000, 3747 / 5000, 3747 / 5000, 6743 / 10000, 6743 / 10000, 3747 /
    5000, 3747 / 5000, 3747 / 5000, 3991 / 10000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3991 / 5000) (25551 / 10000) (25769 / 10000) (25769 / 10000)
    (25769 / 10000) (155917 / 50000)
  have b3 := nbD hc b1 hL2 4 (3991 / 5000) (25551 / 10000) ![4151 / 10000, 12899 / 10000, 1811 /
    2000, 761 / 625, 549 / 1000, 761 / 625, 18 / 25, 4813 / 5000, 12899 / 10000]
  have b4 := nbO hc b3 hL2 4 (3991 / 5000) (25551 / 10000) ![91 / 200, 1699 / 1250, rs9, rs9, 368 /
    625, 1287 / 1000, rs9, 1699 / 1250, rs9]
  have b5 := nbE hc b4 ![553 / 1250, 3757 / 5000, 3747 / 5000, 6787 / 10000, 413 / 500, 7707 /
    10000, 3757 / 5000, 3757 / 5000, 2069 / 5000]
  have hL6 := nbL7 hc b5 hL2 4 (4281 / 5000) (25551 / 10000) (511 / 200) (12767 / 5000) (25533 /
    10000) (630143 / 200000)
  have hp37 := nbP3 hc b5 hL6 4 (4281 / 5000) (25551 / 10000) (25533 / 10000) (12547 / 10000) (6459
    / 5000) (13289 / 10000) (8819 / 10000, 7579 / 10000) (327 / 400, 3839 / 5000) (3751 / 5000,
    7769 / 10000) (6787 / 10000, 3927 / 5000) (14641 / 10000)
  have hp15 := nbP1 hc b5 hL6 4 (4281 / 5000) (25551 / 10000) (511 / 200) (6509 / 5000) (821 / 625)
    (2651 / 2000) (4281 / 5000, 8641 / 10000) (4281 / 5000, 1769 / 2000) (4281 / 5000, 2261 / 2500)
    (4281 / 5000, 2311 / 2500) (17203 / 10000)
  linarith only [hc.2.2.2.1, pi_lt6, hL6, hp37, hp15]

private lemma c3b_1_e0 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (147 /
    400 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 257 / 625) (hlm : 368 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 253
    / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (heh0 : e 0 ≤ 3 / 10) : False
    := by
  have b0 := nbI4 hc (18 / 25) (147 / 400) (257 / 625) (368 / 625) (253 / 400) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![153 / 2000, 3747 / 5000, 3747 / 5000, 448 / 625, 448 / 625, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 153 / 2000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (6367 / 2500) (25631 / 10000) (25631 / 10000)
    (25631 / 10000) (156883 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (6367 / 2500) heh0 ![147 / 400, 13451 / 10000, 8317 /
    10000, 771 / 625, 368 / 625, 771 / 625, 18 / 25, 9323 / 10000, 12301 / 10000]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (6367 / 2500) ![257 / 625, 2659 / 2000, rs9, rs9, 253 /
    400, 609 / 500, rs9, 2659 / 2000, rs9]
  exact nbX b4 1

private lemma c3b_1_e1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (147 /
    400 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 257 / 625) (hlm : 368 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 253
    / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 3 / 10 ≤ e 0)
    (heh0 : e 0 ≤ 14 / 25) : False := by
  have b0 := nbI4 hc (18 / 25) (147 / 400) (257 / 625) (368 / 625) (253 / 400) (3 / 10) hl0 hu0 hlm
    hum hl hel0
  have b1 := nbE hc b0 ![3 / 10, 3747 / 5000, 3747 / 5000, 448 / 625, 448 / 625, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 153 / 2000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (6367 / 2500) (25631 / 10000) (25631 / 10000)
    (25631 / 10000) (156883 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (6367 / 2500) heh0 ![147 / 400, 12921 / 10000, 8317 /
    10000, 771 / 625, 368 / 625, 771 / 625, 18 / 25, 9787 / 10000, 6319 / 5000]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (6367 / 2500) ![257 / 625, 2659 / 2000, rs9, rs9, 253 /
    400, 1271 / 1000, rs9, 2659 / 2000, rs9]
  have b5 := nbE hc b4 ![3931 / 10000, 1899 / 2500, 3747 / 5000, 448 / 625, 4363 / 5000, 7747 /
    10000, 1899 / 2500, 1899 / 2500, 153 / 2000]
  have hL6 := nbL7 hc b5 hL2 4 (1899 / 2500) (6367 / 2500) (6379 / 2500) (1021 / 400) (6383 / 2500)
    (315257 / 100000)
  have hp37 := nbP3 hc b5 hL6 4 (1899 / 2500) (6367 / 2500) (6383 / 2500) (12667 / 10000) (6499 /
    5000) (13329 / 10000) (1099 / 1250, 7623 / 10000) (8271 / 10000, 1927 / 2500) (1933 / 2500,
    7789 / 10000) (448 / 625, 7863 / 10000) (15031 / 10000)
  have hp15 := nbP1 hc b5 hL6 4 (1899 / 2500) (6367 / 2500) (6379 / 2500) (6493 / 5000) (261 / 200)
    (2623 / 2000) (3839 / 5000, 1113 / 1250) (7661 / 10000, 2251 / 2500) (1911 / 2500, 4551 / 5000)
    (1899 / 2500, 9201 / 10000) (8291 / 5000)
  linarith only [hc.2.2.2.1, pi_lt6, hL6, hp37, hp15]

private lemma c3b_1_e2_p2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b16 : NBx w
    e ![3683 / 10000, 497 / 400, 1131 / 1250, 13387 / 10000, 5897 / 10000, 12831 / 10000, 4013 /
    5000, 11531 / 10000, 6787 / 5000] ![257 / 625, 12689 / 10000, rs9, rs9, 253 / 400, 2619 / 2000,
    rs9, 6059 / 5000, rs9] ![123 / 200, 773 / 1000, 3747 / 5000, 7171 / 10000, 8071 / 10000, 3821 /
    5000, 393 / 500, 393 / 500, 431 / 5000]) (hL14 : 25227 / 8000 ≤ e 1 + e 2 + e 5 + e 6) : False
    := by
  have b17 := nbE hc b16 ![647 / 1000, 969 / 1250, 3747 / 5000, 287 / 400, 203 / 250, 153 / 200,
    7881 / 10000, 7881 / 10000, 949 / 10000]
  have hL18 := nbL8 hc b17 hL14 4 (969 / 1250) (6367 / 2500) (5103 / 2000) (25521 / 10000) (12751 /
    5000) (634387 / 200000)
  have b19 := nbD hc b17 hL18 4 (969 / 1250) (6367 / 2500) ![461 / 1250, 2507 / 2000, 4563 / 5000,
    13553 / 10000, 5901 / 10000, 649 / 500, 8167 / 10000, 5869 / 5000, 3407 / 2500]
  have b20 := nbO hc b19 hL18 4 (969 / 1250) (6367 / 2500) ![257 / 625, 2507 / 2000, rs9, rs9, 253
    / 400, 649 / 500, rs9, 11949 / 10000, rs9]
  have b21 := nbE hc b20 ![3499 / 5000, 1947 / 2500, 3747 / 5000, 7179 / 10000, 8307 / 10000, 7679
    / 10000, 1979 / 2500, 1979 / 2500, 131 / 1250]
  have hL22 := nbL8 hc b21 hL18 4 (4023 / 5000) (6367 / 2500) (1594 / 625) (25509 / 10000) (12747 /
    5000) (9917 / 3125)
  exact nbC hc b21 hL22 4 0 (4023 / 5000) (6367 / 2500)

private lemma c3b_1_e2_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b8 : NBx w
    e ![147 / 400, 12401 / 10000, 1743 / 2000, 6509 / 5000, 368 / 625, 6277 / 5000, 773 / 1000, 2811
    / 2500, 13441 / 10000] ![257 / 625, 3247 / 2500, rs9, rs9, 253 / 400, 13141 / 10000, rs9, 2503 /
    2000, rs9] ![14 / 25, 1899 / 2500, 3747 / 5000, 448 / 625, 1579 / 2000, 3807 / 5000, 1899 /
    2500, 1899 / 2500, 153 / 2000]) (hL6 : 126023 / 40000 ≤ e 1 + e 2 + e 5 + e 6) : False := by
  have b9 := nbE hc b8 ![14 / 25, 7677 / 10000, 3747 / 5000, 448 / 625, 8041 / 10000, 7637 / 10000,
    7793 / 10000, 7793 / 10000, 153 / 2000]
  have hL10 := nbL7 hc b9 hL6 4 (7677 / 10000) (6367 / 2500) (1021 / 400) (3191 / 1250) (2551 /
    1000) (630563 / 200000)
  have b11 := nbD hc b9 hL10 4 (7677 / 10000) (6367 / 2500) ![3679 / 10000, 12401 / 10000, 8939 /
    10000, 3323 / 2500, 1473 / 2500, 3187 / 2500, 7811 / 10000, 2827 / 2500, 13493 / 10000]
  have b12 := nbO hc b11 hL10 4 (7677 / 10000) (6367 / 2500) ![257 / 625, 12777 / 10000, rs9, rs9,
    253 / 400, 3281 / 2500, rs9, 6109 / 5000, rs9]
  have b13 := nbE hc b12 ![123 / 200, 773 / 1000, 3747 / 5000, 7171 / 10000, 8071 / 10000, 3821 /
    5000, 393 / 500, 393 / 500, 431 / 5000]
  have hL14 := nbL7 hc b13 hL10 4 (773 / 1000) (6367 / 2500) (319 / 125) (1021 / 400) (5101 / 2000)
    (25227 / 8000)
  have b15 := nbD hc b13 hL14 4 (773 / 1000) (6367 / 2500) ![3683 / 10000, 497 / 400, 1131 / 1250,
    13387 / 10000, 5897 / 10000, 12831 / 10000, 4013 / 5000, 11531 / 10000, 6787 / 5000]
  have b16 := nbO hc b15 hL14 4 (773 / 1000) (6367 / 2500) ![257 / 625, 12689 / 10000, rs9, rs9,
    253 / 400, 2619 / 2000, rs9, 6059 / 5000, rs9]
  exact c3b_1_e2_p2 hc b16 hL14

private lemma c3b_1_e2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (147 /
    400 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 257 / 625) (hlm : 368 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 253
    / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 14 / 25 ≤ e 0)
    (heh0 : e 0 ≤ 37 / 50) : False := by
  have b0 := nbI4 hc (18 / 25) (147 / 400) (257 / 625) (368 / 625) (253 / 400) (14 / 25) hl0 hu0
    hlm hum hl hel0
  have b1 := nbE hc b0 ![14 / 25, 3747 / 5000, 3747 / 5000, 448 / 625, 448 / 625, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 153 / 2000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (6367 / 2500) (25631 / 10000) (25631 / 10000)
    (25631 / 10000) (156883 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (6367 / 2500) heh0 ![147 / 400, 12401 / 10000, 8317 /
    10000, 771 / 625, 368 / 625, 771 / 625, 7439 / 10000, 10913 / 10000, 13277 / 10000]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (6367 / 2500) ![257 / 625, 2659 / 2000, rs9, rs9, 253 /
    400, 1323 / 1000, rs9, 2659 / 2000, rs9]
  have b5 := nbE hc b4 ![14 / 25, 1899 / 2500, 3747 / 5000, 448 / 625, 1579 / 2000, 3807 / 5000,
    1899 / 2500, 1899 / 2500, 153 / 2000]
  have hL6 := nbL7 hc b5 hL2 4 (1899 / 2500) (6367 / 2500) (12771 / 5000) (1277 / 500) (25533 /
    10000) (126023 / 40000)
  have b7 := nbD hc b5 hL6 4 (1899 / 2500) (6367 / 2500) ![147 / 400, 12401 / 10000, 1743 / 2000,
    6509 / 5000, 368 / 625, 6277 / 5000, 773 / 1000, 2811 / 2500, 13441 / 10000]
  have b8 := nbO hc b7 hL6 4 (1899 / 2500) (6367 / 2500) ![257 / 625, 3247 / 2500, rs9, rs9, 253 /
    400, 13141 / 10000, rs9, 2503 / 2000, rs9]
  exact c3b_1_e2_p1 hc b8 hL6

private lemma c3b_1_e3_p1_q {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b16 : NBx
    w e ![919 / 2500, 12331 / 10000, 1771 / 2000, 6767 / 5000, 5889 / 10000, 13193 / 10000, 2091 /
    2500, 5957 / 5000, 273 / 200] ![257 / 625, 1543 / 1250, rs9, 3403 / 2500, 253 / 400, 6603 /
    5000, rs9, 1499 / 1250, rs9] ![37 / 50, 977 / 1250, 3747 / 5000, 448 / 625, 7737 / 10000, 1897 /
    2500, 1573 / 2000, 1573 / 2000, 153 / 2000]) (hL14 : 19799 / 6250 ≤ e 1 + e 2 + e 5 + e 6) :
    False := by
  have b17 := nbE hc b16 ![3791 / 5000, 979 / 1250, 1877 / 2500, 7253 / 10000, 1587 / 2000, 381 /
    500, 1977 / 2500, 1977 / 2500, 79 / 1000]
  have hL18 := nbL8 hc b17 hL14 4 (2093 / 2500) (6367 / 2500) (6379 / 2500) (25529 / 10000) (25507
    / 10000) (634233 / 200000)
  exact nbC hc b17 hL18 4 0 (2093 / 2500) (6367 / 2500)

private lemma c3b_1_e3_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b8 : NBx w
    e ![147 / 400, 6063 / 5000, 1711 / 2000, 13163 / 10000, 368 / 625, 2611 / 2000, 8159 / 10000,
    2937 / 2500, 1361 / 1000] ![257 / 625, 783 / 625, rs9, rs9, 253 / 400, 13457 / 10000, rs9, 12417
    / 10000, rs9] ![37 / 50, 771 / 1000, 3747 / 5000, 448 / 625, 3671 / 5000, 7523 / 10000, 771 /
    1000, 771 / 1000, 153 / 2000]) (hL6 : 632189 / 200000 ≤ e 1 + e 2 + e 5 + e 6) : False := by
  have b9 := nbE hc b8 ![37 / 50, 779 / 1000, 3747 / 5000, 448 / 625, 7517 / 10000, 472 / 625, 977
    / 1250, 977 / 1250, 153 / 2000]
  have hL10 := nbL8 hc b9 hL6 4 (1633 / 2000) (6367 / 2500) (12779 / 5000) (12791 / 5000) (511 /
    200) (9889 / 3125)
  have b11 := nbD hc b9 hL10 4 (1633 / 2000) (6367 / 2500) ![147 / 400, 1529 / 1250, 1743 / 2000,
    6677 / 5000, 368 / 625, 6571 / 5000, 8261 / 10000, 739 / 625, 13633 / 10000]
  have b12 := nbO hc b11 hL10 4 (1633 / 2000) (6367 / 2500) ![257 / 625, 776 / 625, rs9, rs9, 253 /
    400, 6663 / 5000, rs9, 3049 / 2500, rs9]
  have b13 := nbE hc b12 ![37 / 50, 977 / 1250, 3747 / 5000, 448 / 625, 7737 / 10000, 1897 / 2500,
    1573 / 2000, 1573 / 2000, 153 / 2000]
  have hL14 := nbL8 hc b13 hL10 4 (1633 / 2000) (6367 / 2500) (25537 / 10000) (6389 / 2500) (25527
    / 10000) (19799 / 6250)
  have b15 := nbD hc b13 hL14 4 (1633 / 2000) (6367 / 2500) ![919 / 2500, 12331 / 10000, 1771 /
    2000, 6767 / 5000, 5889 / 10000, 13193 / 10000, 2091 / 2500, 5957 / 5000, 273 / 200]
  have b16 := nbO hc b15 hL14 4 (1633 / 2000) (6367 / 2500) ![257 / 625, 1543 / 1250, rs9, 3403 /
    2500, 253 / 400, 6603 / 5000, rs9, 1499 / 1250, rs9]
  exact c3b_1_e3_p1_q hc b16 hL14

private lemma c3b_1_e3 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (147 /
    400 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 257 / 625) (hlm : 368 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 253
    / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 37 / 50 ≤ e 0)
    (heh0 : e 0 ≤ 21 / 25) : False := by
  have b0 := nbI4 hc (18 / 25) (147 / 400) (257 / 625) (368 / 625) (253 / 400) (37 / 50) hl0 hu0
    hlm hum hl hel0
  have b1 := nbE hc b0 ![37 / 50, 3747 / 5000, 3747 / 5000, 448 / 625, 448 / 625, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 153 / 2000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (1633 / 2000) (6367 / 2500) (25631 / 10000) (25631 / 10000)
    (25631 / 10000) (156883 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (1633 / 2000) (6367 / 2500) heh0 ![147 / 400, 12071 / 10000, 8317 /
    10000, 3193 / 2500, 368 / 625, 3193 / 2500, 8013 / 10000, 11599 / 10000, 13551 / 10000]
  have b4 := nbO hc b3 hL2 4 (1633 / 2000) (6367 / 2500) ![257 / 625, 12859 / 10000, rs9, rs9, 253
    / 400, 339 / 250, rs9, 12859 / 10000, rs9]
  have b5 := nbE hc b4 ![37 / 50, 771 / 1000, 3747 / 5000, 448 / 625, 3671 / 5000, 7523 / 10000,
    771 / 1000, 771 / 1000, 153 / 2000]
  have hL6 := nbL8 hc b5 hL2 4 (1633 / 2000) (6367 / 2500) (25583 / 10000) (5121 / 2000) (1279 /
    500) (632189 / 200000)
  have b7 := nbD hc b5 hL6 4 (1633 / 2000) (6367 / 2500) ![147 / 400, 6063 / 5000, 1711 / 2000,
    13163 / 10000, 368 / 625, 2611 / 2000, 8159 / 10000, 2937 / 2500, 1361 / 1000]
  have b8 := nbO hc b7 hL6 4 (1633 / 2000) (6367 / 2500) ![257 / 625, 783 / 625, rs9, rs9, 253 /
    400, 13457 / 10000, rs9, 12417 / 10000, rs9]
  exact c3b_1_e3_p1 hc b8 hL6

private lemma c3b_1_e4 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (147 /
    400 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 257 / 625) (hlm : 368 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 253
    / 400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 21 / 25 ≤ e 0) :
    False := by
  have b0 := nbI4 hc (18 / 25) (147 / 400) (257 / 625) (368 / 625) (253 / 400) (21 / 25) hl0 hu0
    hlm hum hl hel0
  have b1 := nbE hc b0 ![21 / 25, 3747 / 5000, 3747 / 5000, 448 / 625, 448 / 625, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 153 / 2000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (1833 / 2000) (6367 / 2500) (25631 / 10000) (25631 / 10000)
    (25631 / 10000) (156883 / 50000)
  have b3 := nbD hc b1 hL2 4 (1833 / 2000) (6367 / 2500) ![147 / 400, 1191 / 1000, 8317 / 10000,
    13391 / 10000, 368 / 625, 13391 / 10000, 8369 / 10000, 299 / 250, 13637 / 10000]
  have b4 := nbO hc b3 hL2 4 (1833 / 2000) (6367 / 2500) ![257 / 625, 153 / 125, rs9, 852 / 625,
    253 / 400, rs9, rs9, 153 / 125, rs9]
  have b5 := nbE hc b4 ![21 / 25, 1571 / 2000, 3751 / 5000, 7217 / 10000, 448 / 625, 3747 / 5000,
    1571 / 2000, 1571 / 2000, 153 / 2000]
  have hL6 := nbL8 hc b5 hL2 4 (1833 / 2000) (6367 / 2500) (1279 / 500) (25623 / 10000) (25581 /
    10000) (631951 / 200000)
  exact nbC hc b5 hL6 4 0 (1833 / 2000) (6367 / 2500)

private lemma c3b_2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (257 / 625
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hlm : 368 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 253 /
    400) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (18 / 25) (257 / 625) (91 / 200) (368 / 625) (253 / 400) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![3991 / 10000, 3747 / 5000, 3747 / 5000, 448 / 625, 448 / 625, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 3991 / 10000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3991 / 5000) (23221 / 10000) (25631 / 10000) (25631 / 10000)
    (25631 / 10000) (156883 / 50000)
  have b3 := nbD hc b1 hL2 4 (3991 / 5000) (23221 / 10000) ![257 / 625, 827 / 625, 9453 / 10000,
    2531 / 2000, 368 / 625, 2531 / 2000, 18 / 25, 10139 / 10000, 827 / 625]
  have b4 := nbO hc b3 hL2 4 (3991 / 5000) (23221 / 10000) ![91 / 200, 811 / 625, rs9, rs9, 253 /
    400, 12399 / 10000, rs9, 811 / 625, rs9]
  exact nbX b4 1

private lemma c3b_3_e0 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (216 /
    625 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 253 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 409
    / 625) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (heh0 : e 0 ≤ 3 / 10) : False
    := by
  have b0 := nbI4 hc (18 / 25) (216 / 625) (147 / 400) (253 / 400) (409 / 625) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![0, 3747 / 5000, 3747 / 5000, 1497 / 2000, 1497 / 2000, 3747 / 5000, 3747 /
    5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (27091 / 10000) (25559 / 10000) (25559 / 10000)
    (25559 / 10000) (157387 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (27091 / 10000) heh0 ![216 / 625, 13249 / 10000, 8539 /
    10000, 12703 / 10000, 253 / 400, 12703 / 10000, 7689 / 10000, 10229 / 10000, 3179 / 2500]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (27091 / 10000) ![147 / 400, 1607 / 1250, rs9, rs9, 409
    / 625, 1231 / 1000, rs9, 1607 / 1250, rs9]
  exact nbX b4 1

private lemma c3b_3_e1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (216 /
    625 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 253 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 409
    / 625) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 3 / 10 ≤ e 0)
    (heh0 : e 0 ≤ 14 / 25) : False := by
  have b0 := nbI4 hc (18 / 25) (216 / 625) (147 / 400) (253 / 400) (409 / 625) (3 / 10) hl0 hu0 hlm
    hum hl hel0
  have b1 := nbE hc b0 ![3 / 10, 3747 / 5000, 3747 / 5000, 1497 / 2000, 1497 / 2000, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (27091 / 10000) (25559 / 10000) (25559 / 10000)
    (25559 / 10000) (157387 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (27091 / 10000) heh0 ![216 / 625, 6379 / 5000, 8539 /
    10000, 12703 / 10000, 253 / 400, 12703 / 10000, 7689 / 10000, 10229 / 10000, 3179 / 2500]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (27091 / 10000) ![147 / 400, 1607 / 1250, rs9, rs9, 409
    / 625, 12801 / 10000, rs9, 1607 / 1250, rs9]
  have b5 := nbE hc b4 ![647 / 1250, 7711 / 10000, 3747 / 5000, 1497 / 2000, 1093 / 1250, 1931 /
    2500, 7711 / 10000, 7711 / 10000, 0]
  have hL6 := nbL7 hc b5 hL2 4 (7711 / 10000) (27091 / 10000) (25501 / 10000) (25501 / 10000)
    (25511 / 10000) (315551 / 100000)
  exact nbC hc b5 hL6 4 3 (7711 / 10000) (27091 / 10000)

private lemma c3b_3_e2 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (216 /
    625 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 253 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 409
    / 625) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 14 / 25 ≤ e 0)
    (heh0 : e 0 ≤ 37 / 50) : False := by
  have b0 := nbI4 hc (18 / 25) (216 / 625) (147 / 400) (253 / 400) (409 / 625) (14 / 25) hl0 hu0
    hlm hum hl hel0
  have b1 := nbE hc b0 ![14 / 25, 3747 / 5000, 3747 / 5000, 1497 / 2000, 1497 / 2000, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (27091 / 10000) (25559 / 10000) (25559 / 10000)
    (25559 / 10000) (157387 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (27091 / 10000) heh0 ![216 / 625, 3069 / 2500, 8539 /
    10000, 12703 / 10000, 253 / 400, 12703 / 10000, 3979 / 5000, 5579 / 5000, 1651 / 1250]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (27091 / 10000) ![147 / 400, 1607 / 1250, rs9, rs9, 409
    / 625, 13283 / 10000, rs9, 1607 / 1250, rs9]
  have b5 := nbE hc b4 ![14 / 25, 7711 / 10000, 3747 / 5000, 1497 / 2000, 8051 / 10000, 7599 /
    10000, 7711 / 10000, 7711 / 10000, 0]
  have hL6 := nbL7 hc b5 hL2 4 (7711 / 10000) (27091 / 10000) (12753 / 5000) (25511 / 10000) (25511
    / 10000) (630927 / 200000)
  have hp37 := nbP3 hc b5 hL6 4 (7711 / 10000) (27091 / 10000) (25511 / 10000) (6471 / 5000) (6591
    / 5000) (13421 / 10000) (534 / 625, 7723 / 10000) (8199 / 10000, 389 / 500) (7847 / 10000, 1567
    / 2000) (1497 / 2000, 7887 / 10000) (3843 / 2500)
  have hp15 := nbP1 hc b5 hL6 4 (7711 / 10000) (27091 / 10000) (12753 / 5000) (1551 / 1250) (12539
    / 10000) (12671 / 10000) (3909 / 5000, 8129 / 10000) (7787 / 10000, 104 / 125) (1939 / 2500,
    2127 / 2500) (7711 / 10000, 1087 / 1250) (15947 / 10000)
  linarith only [hc.2.2.2.1, pi_lt6, hL6, hp37, hp15]

private lemma c3b_3_e3_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b8 : NBx w
    e ![216 / 625, 11983 / 10000, 8727 / 10000, 13227 / 10000, 253 / 400, 6577 / 5000, 4311 / 5000,
    11883 / 10000, 6717 / 5000] ![147 / 400, 6189 / 5000, rs9, 13647 / 10000, 409 / 625, 13549 /
    10000, rs9, 12303 / 10000, rs9] ![37 / 50, 7711 / 10000, 3747 / 5000, 1497 / 2000, 949 / 1250,
    3757 / 5000, 7711 / 10000, 7711 / 10000, 0]) (hL6 : 158427 / 50000 ≤ e 1 + e 2 + e 5 + e 6) :
    False := by
  have b9 := nbE hc b8 ![37 / 50, 489 / 625, 3749 / 5000, 1501 / 2000, 1531 / 2000, 3763 / 5000,
    7841 / 10000, 7841 / 10000, 0]
  have hL10 := nbL8 hc b9 hL6 4 (489 / 625) (27091 / 10000) (25519 / 10000) (25539 / 10000) (6379 /
    2500) (634009 / 200000)
  have b11 := nbD hc b9 hL10 4 (489 / 625) (27091 / 10000) ![216 / 625, 2411 / 2000, 177 / 200,
    2689 / 2000, 253 / 400, 834 / 625, 8693 / 10000, 5957 / 5000, 13443 / 10000]
  have b12 := nbO hc b11 hL10 4 (489 / 625) (27091 / 10000) ![147 / 400, 487 / 400, rs9, 6801 /
    5000, 409 / 625, 1683 / 1250, rs9, 12071 / 10000, rs9]
  have b13 := nbE hc b12 ![387 / 500, 7869 / 10000, 7511 / 10000, 3787 / 5000, 7783 / 10000, 151 /
    200, 7891 / 10000, 7891 / 10000, 0]
  have hL14 := nbL8 hc b13 hL10 4 (7869 / 10000) (27091 / 10000) (12753 / 5000) (25523 / 10000)
    (25503 / 10000) (126883 / 40000)
  exact nbC hc b13 hL14 4 3 (7869 / 10000) (27091 / 10000)

private lemma c3b_3_e3 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (216 /
    625 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 253 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 409
    / 625) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 37 / 50 ≤ e 0)
    (heh0 : e 0 ≤ 21 / 25) : False := by
  have b0 := nbI4 hc (18 / 25) (216 / 625) (147 / 400) (253 / 400) (409 / 625) (37 / 50) hl0 hu0
    hlm hum hl hel0
  have b1 := nbE hc b0 ![37 / 50, 3747 / 5000, 3747 / 5000, 1497 / 2000, 1497 / 2000, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (27091 / 10000) (25559 / 10000) (25559 / 10000)
    (25559 / 10000) (157387 / 50000)
  have b3 := nbD0 hc b1 hL2 4 (3747 / 5000) (27091 / 10000) heh0 ![216 / 625, 11969 / 10000, 8539 /
    10000, 12703 / 10000, 253 / 400, 12703 / 10000, 8509 / 10000, 11779 / 10000, 3351 / 2500]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (27091 / 10000) ![147 / 400, 1607 / 1250, rs9, rs9, 409
    / 625, 1359 / 1000, rs9, 1607 / 1250, rs9]
  have b5 := nbE hc b4 ![37 / 50, 7711 / 10000, 3747 / 5000, 1497 / 2000, 949 / 1250, 3757 / 5000,
    7711 / 10000, 7711 / 10000, 0]
  have hL6 := nbL8 hc b5 hL2 4 (7711 / 10000) (27091 / 10000) (6383 / 2500) (25547 / 10000) (2553 /
    1000) (158427 / 50000)
  have b7 := nbD hc b5 hL6 4 (7711 / 10000) (27091 / 10000) ![216 / 625, 11983 / 10000, 8727 /
    10000, 13227 / 10000, 253 / 400, 6577 / 5000, 4311 / 5000, 11883 / 10000, 6717 / 5000]
  have b8 := nbO hc b7 hL6 4 (7711 / 10000) (27091 / 10000) ![147 / 400, 6189 / 5000, rs9, 13647 /
    10000, 409 / 625, 13549 / 10000, rs9, 12303 / 10000, rs9]
  exact c3b_3_e3_p1 hc b8 hL6

private lemma c3b_3_e4 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (216 /
    625 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 253 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 409
    / 625) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) (hel0 : 21 / 25 ≤ e 0) :
    False := by
  have b0 := nbI4 hc (18 / 25) (216 / 625) (147 / 400) (253 / 400) (409 / 625) (21 / 25) hl0 hu0
    hlm hum hl hel0
  have b1 := nbE hc b0 ![21 / 25, 3747 / 5000, 3747 / 5000, 1497 / 2000, 1497 / 2000, 3747 / 5000,
    3747 / 5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (21 / 25) (27091 / 10000) (25559 / 10000) (25559 / 10000)
    (25559 / 10000) (157387 / 50000)
  have b3 := nbD hc b1 hL2 4 (21 / 25) (27091 / 10000) ![216 / 625, 1181 / 1000, 8539 / 10000, 6667
    / 5000, 253 / 400, 6667 / 5000, 1769 / 2000, 121 / 100, 269 / 200]
  have b4 := nbO hc b3 hL2 4 (21 / 25) (27091 / 10000) ![147 / 400, 489 / 400, rs9, 13459 / 10000,
    409 / 625, rs9, rs9, 489 / 400, rs9]
  have b5 := nbE hc b4 ![21 / 25, 3929 / 5000, 7551 / 10000, 779 / 1000, 1497 / 2000, 3747 / 5000,
    3929 / 5000, 3929 / 5000, 0]
  have hL6 := nbL8 hc b5 hL2 4 (21 / 25) (27091 / 10000) (6377 / 2500) (25529 / 10000) (25511 /
    10000) (634261 / 200000)
  exact nbC hc b5 hL6 4 0 (21 / 25) (27091 / 10000)

private lemma c3b_4_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b8 : NBx w e
    ![1619 / 5000, 11883 / 10000, 4397 / 5000, 13239 / 10000, 409 / 625, 13239 / 10000, 7937 /
    10000, 11021 / 10000, 2601 / 2000] ![147 / 400, 12281 / 10000, rs9, rs9, 3381 / 5000, 13637 /
    10000, rs9, 12281 / 10000, rs9] ![5021 / 10000, 1549 / 2000, 3747 / 5000, 7613 / 10000, 7613 /
    10000, 3747 / 5000, 1549 / 2000, 1549 / 2000, 0]) (hL6 : 315201 / 100000 ≤ e 1 + e 2 + e 5 + e
    6) : False := by
  have b9 := nbE hc b8 ![3453 / 5000, 3923 / 5000, 3747 / 5000, 7613 / 10000, 3823 / 5000, 7501 /
    10000, 3923 / 5000, 3923 / 5000, 0]
  have hL10 := nbL7 hc b9 hL6 4 (3923 / 5000) (25327 / 10000) (3189 / 1250) (12767 / 5000) (3189 /
    1250) (157639 / 50000)
  have b11 := nbD hc b9 hL10 4 (3923 / 5000) (25327 / 10000) ![1619 / 5000, 477 / 400, 4439 / 5000,
    3353 / 2500, 409 / 625, 13389 / 10000, 8559 / 10000, 5821 / 5000, 6601 / 5000]
  have b12 := nbO hc b11 hL10 4 (3923 / 5000) (25327 / 10000) ![147 / 400, 12123 / 10000, rs9, rs9,
    3381 / 5000, 13587 / 10000, rs9, 121 / 100, rs9]
  have b13 := nbE hc b12 ![3749 / 5000, 197 / 250, 3747 / 5000, 7613 / 10000, 3859 / 5000, 1503 /
    2000, 1577 / 2000, 1577 / 2000, 0]
  have hL14 := nbL8 hc b13 hL10 4 (197 / 250) (25327 / 10000) (25507 / 10000) (3191 / 1250) (12753
    / 5000) (634317 / 200000)
  have hp37 := nbP3 hc b13 hL14 4 (197 / 250) (25327 / 10000) (12753 / 5000) (6737 / 5000) (846 /
    625) (6799 / 5000) (7879 / 10000, 3943 / 5000) (7791 / 10000, 7899 / 10000) (3851 / 5000, 989 /
    1250) (7613 / 10000, 317 / 400) (7769 / 5000)
  have hp15 := nbP1 hc b13 hL14 4 (197 / 250) (25327 / 10000) (25507 / 10000) (11973 / 10000) (6011
    / 5000) (1207 / 1000) (7911 / 10000, 309 / 400) (7901 / 10000, 3897 / 5000) (7891 / 10000, 983
    / 1250) (197 / 250, 1983 / 2500) (3909 / 2500)
  linarith only [hc.2.2.2.1, pi_lt6, hL14, hp37, hp15]

private lemma c3b_4 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (1619 /
    5000 : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 409 / 625 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤
    3381 / 5000) (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (18 / 25) (1619 / 5000) (147 / 400) (409 / 625) (3381 / 5000) 0 hl0 hu0 hlm
    hum hl (hc.2.2.1 0)
  have b1 := nbE hc b0 ![0, 3747 / 5000, 3747 / 5000, 7613 / 10000, 7613 / 10000, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (25327 / 10000) (25557 / 10000) (25557 / 10000)
    (25557 / 10000) (157401 / 50000)
  have b3 := nbD hc b1 hL2 4 (3747 / 5000) (25327 / 10000) ![1619 / 5000, 11797 / 10000, 539 / 625,
    12841 / 10000, 409 / 625, 12841 / 10000, 456 / 625, 9597 / 10000, 12147 / 10000]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (25327 / 10000) ![147 / 400, 3179 / 2500, rs9, rs9, 3381
    / 5000, rs9, rs9, 3179 / 2500, rs9]
  have b5 := nbE hc b4 ![5021 / 10000, 1549 / 2000, 3747 / 5000, 7613 / 10000, 7613 / 10000, 3747 /
    5000, 1549 / 2000, 1549 / 2000, 0]
  have hL6 := nbL7 hc b5 hL2 4 (1549 / 2000) (25327 / 10000) (319 / 125) (25537 / 10000) (319 /
    125) (315201 / 100000)
  have b7 := nbD hc b5 hL6 4 (1549 / 2000) (25327 / 10000) ![1619 / 5000, 11883 / 10000, 4397 /
    5000, 13239 / 10000, 409 / 625, 13239 / 10000, 7937 / 10000, 11021 / 10000, 2601 / 2000]
  have b8 := nbO hc b7 hL6 4 (1549 / 2000) (25327 / 10000) ![147 / 400, 12281 / 10000, rs9, rs9,
    3381 / 5000, 13637 / 10000, rs9, 12281 / 10000, rs9]
  exact c3b_4_p1 hc b8 hL6

private lemma c3b_5_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b8 : NBx w e
    ![7 / 25, 11729 / 10000, 8891 / 10000, 13441 / 10000, 3381 / 5000, 13441 / 10000, 474 / 625,
    10553 / 10000, 3107 / 2500] ![147 / 400, 6033 / 5000, rs9, rs9, 18 / 25, rs9, rs9, 6033 / 5000,
    rs9] ![69 / 200, 311 / 400, 3747 / 5000, 7723 / 10000, 7723 / 10000, 3747 / 5000, 311 / 400, 311
    / 400, 0]) (hL6 : 315397 / 100000 ≤ e 1 + e 2 + e 5 + e 6) : False := by
  have b9 := nbE hc b8 ![1647 / 2500, 1973 / 2500, 3747 / 5000, 7723 / 10000, 7723 / 10000, 3747 /
    5000, 1973 / 2500, 1973 / 2500, 0]
  have hL10 := nbL7 hc b9 hL6 4 (1973 / 2500) (22847 / 10000) (12751 / 5000) (12761 / 5000) (12751
    / 5000) (39429 / 12500)
  have hp37 := nbP3 hc b9 hL10 4 (1973 / 2500) (22847 / 10000) (12751 / 5000) (1687 / 1250) (13551
    / 10000) (2721 / 2000) (3973 / 5000, 7893 / 10000) (7871 / 10000, 1581 / 2000) (3899 / 5000,
    1979 / 2500) (7723 / 10000, 7927 / 10000) (313 / 200)
  have hp15 := nbP1 hc b9 hL10 4 (1973 / 2500) (22847 / 10000) (12751 / 5000) (2953 / 2500) (2379 /
    2000) (5989 / 5000) (7943 / 10000, 7723 / 10000) (7927 / 10000, 7723 / 10000) (791 / 1000, 1559
    / 2000) (1973 / 2500, 1977 / 2500) (313 / 200)
  linarith only [hc.2.2.2.1, pi_lt6, hL10, hp37, hp15]

private lemma c3b_5 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (7 / 25 :
    ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 147 / 400) (hlm : 3381 / 5000 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 18 / 25)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (18 / 25) (7 / 25) (147 / 400) (3381 / 5000) (18 / 25) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![0, 3747 / 5000, 3747 / 5000, 7723 / 10000, 7723 / 10000, 3747 / 5000, 3747
    / 5000, 3747 / 5000, 0]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (22847 / 10000) (25557 / 10000) (25557 / 10000)
    (25557 / 10000) (157401 / 50000)
  have b3 := nbD hc b1 hL2 4 (3747 / 5000) (22847 / 10000) ![7 / 25, 5823 / 5000, 4349 / 5000,
    12967 / 10000, 3381 / 5000, 12967 / 10000, 18 / 25, 9227 / 10000, 5823 / 5000]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (22847 / 10000) ![147 / 400, 1259 / 1000, rs9, rs9, 18 /
    25, rs9, rs9, 1259 / 1000, rs9]
  have b5 := nbE hc b4 ![69 / 200, 311 / 400, 3747 / 5000, 7723 / 10000, 7723 / 10000, 3747 / 5000,
    311 / 400, 311 / 400, 0]
  have hL6 := nbL7 hc b5 hL2 4 (311 / 400) (22847 / 10000) (25507 / 10000) (12761 / 5000) (25507 /
    10000) (315397 / 100000)
  have b7 := nbD hc b5 hL6 4 (311 / 400) (22847 / 10000) ![7 / 25, 11729 / 10000, 8891 / 10000,
    13441 / 10000, 3381 / 5000, 13441 / 10000, 474 / 625, 10553 / 10000, 3107 / 2500]
  have b8 := nbO hc b7 hL6 4 (311 / 400) (22847 / 10000) ![147 / 400, 6033 / 5000, rs9, rs9, 18 /
    25, rs9, rs9, 6033 / 5000, rs9]
  exact c3b_5_p1 hc b8 hL6

private lemma c3b_6_q {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (b8 : NBx w e
    ![147 / 400, 6193 / 5000, 8679 / 10000, 6663 / 5000, 253 / 400, 261 / 200, 7613 / 10000, 11467 /
    10000, 2707 / 2000] ![91 / 200, 12463 / 10000, rs9, rs9, 18 / 25, 13127 / 10000, rs9, 2437 /
    2000, rs9] ![5849 / 10000, 7711 / 10000, 3747 / 5000, 1497 / 2000, 3943 / 5000, 7569 / 10000,
    7711 / 10000, 7711 / 10000, 153 / 2000]) (hL6 : 157681 / 50000 ≤ e 1 + e 2 + e 5 + e 6) : False
    := by
  have b9 := nbE hc b8 ![1441 / 2000, 1561 / 2000, 3747 / 5000, 1497 / 2000, 4139 / 5000, 7641 /
    10000, 7867 / 10000, 7867 / 10000, 153 / 2000]
  have hL10 := nbL7 hc b9 hL6 4 (797 / 1000) (1252 / 625) (5099 / 2000) (25499 / 10000) (25493 /
    10000) (315649 / 100000)
  exact nbC hc b9 hL10 4 0 (797 / 1000) (1252 / 625)

private lemma c3b_6 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : (147 / 400
    : ℝ) ≤ ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hlm : 253 / 400 ≤ ‖w 4‖) (hum : ‖w 4‖ ≤ 18 / 25)
    (hl : ∀ k : Fin 9, k ≠ 0 → k ≠ 4 → 18 / 25 ≤ ‖w k‖) : False := by
  have b0 := nbI4 hc (18 / 25) (147 / 400) (91 / 200) (253 / 400) (18 / 25) 0 hl0 hu0 hlm hum hl
    (hc.2.2.1 0)
  have b1 := nbE hc b0 ![153 / 2000, 3747 / 5000, 3747 / 5000, 1497 / 2000, 1497 / 2000, 3747 /
    5000, 3747 / 5000, 3747 / 5000, 153 / 2000]
  have hL2 := nbL7 hc b1 (nbL0 hc) 4 (3747 / 5000) (1252 / 625) (25559 / 10000) (25559 / 10000)
    (25559 / 10000) (157387 / 50000)
  have b3 := nbD hc b1 hL2 4 (3747 / 5000) (1252 / 625) ![147 / 400, 3041 / 2500, 8287 / 10000,
    12703 / 10000, 253 / 400, 12703 / 10000, 18 / 25, 1789 / 2000, 3041 / 2500]
  have b4 := nbO hc b3 hL2 4 (3747 / 5000) (1252 / 625) ![91 / 200, 1607 / 1250, rs9, rs9, 18 / 25,
    2679 / 2000, rs9, 1607 / 1250, rs9]
  have b5 := nbE hc b4 ![5849 / 10000, 7711 / 10000, 3747 / 5000, 1497 / 2000, 3943 / 5000, 7569 /
    10000, 7711 / 10000, 7711 / 10000, 153 / 2000]
  have hL6 := nbL7 hc b5 hL2 4 (7711 / 10000) (1252 / 625) (25513 / 10000) (12761 / 5000) (25511 /
    10000) (157681 / 50000)
  have b7 := nbD hc b5 hL6 4 (7711 / 10000) (1252 / 625) ![147 / 400, 6193 / 5000, 8679 / 10000,
    6663 / 5000, 253 / 400, 261 / 200, 7613 / 10000, 11467 / 10000, 2707 / 2000]
  have b8 := nbO hc b7 hL6 4 (7711 / 10000) (1252 / 625) ![91 / 200, 12463 / 10000, rs9, rs9, 18 /
    25, 13127 / 10000, rs9, 2437 / 2000, rs9]
  exact c3b_6_q hc b8 hL6

private lemma c3c_25 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : 7 / 25 ≤
    ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hl2 : 109 / 200 ≤ ‖w 2‖) (hu2 : ‖w 2‖ ≤ 18 / 25) (hl3 :
    (18 / 25) ≤ ‖w 3‖) (hl4 : 18 / 25 ≤ ‖w 4‖) (hl5 : 109 / 200 ≤ ‖w 5‖) (hu5 : ‖w 5‖ ≤ (18 /
    25)) (hl6 : 18 / 25 ≤ ‖w 6‖) (hl7 : 18 / 25 ≤ ‖w 7‖) (hl8 : 18 / 25 ≤ ‖w 8‖) : False :=
    by
  have f28 := nPE hc 2 (6743 / 10000) hl2 hu2 hl3 (hc.1 3).2
  have f29 := nPE hc 3 (3747 / 5000) hl3 (hc.1 3).2 hl4 (hc.1 4).2
  have f30 := nPE hc 4 (6743 / 10000) hl4 (hc.1 4).2 hl5 hu5
  have f31 := nPE hc 5 (6743 / 10000) hl5 hu5 hl6 (hc.1 6).2
  have f32 := nPE hc 6 (3747 / 5000) hl6 (hc.1 6).2 hl7 (hc.1 7).2
  have f33 := nPE hc 7 (3747 / 5000) hl7 (hc.1 7).2 hl8 (hc.1 8).2
  have f35 := nPA hc 0 2 (1252 / 625) hl0 hu0 hl2 hu2
  have k3502 := nAS hc 0 2 f35
  norm_num [nArc, f9c] at k3502
  have f39 := nDL hc 0 8 (9 / 1000) (12799 / 10000) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3502, f28, f29, f30, f31, f32, f33])
  have f40 := nDR hc 2 3 (171 / 250) (3403 / 2500) hl2 hu2
    (by norm_num [nArc, f9c]; linarith only [f29, f30, f31, f32, f33, k3502, hc.2.2.1 8])
  have f44 := nRO hc 8 3 (93 / 200) (12583 / 10000) f40
    (by norm_num [nArc, f9c]; linarith only [k3502,
    f28, hc.2.2.1 8]) (by norm_num [nArc, f9c]; linarith only [f29, f30, f31, f32, f33])
  linarith only [f39, f44]

private lemma c3c_35_p1 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    (hu0 : ‖w 0‖ ≤ 91 / 200) (hu3 : ‖w 3‖ ≤ 18 / 25) (hu5 : ‖w 5‖ ≤ 18 / 25)
    (f27 : 3747 / 5000 ≤ e 1) (f32 : 3747 / 5000 ≤ e 6) (f33 : 3747 / 5000 ≤ e 7)
    (k3503 : 1252 / 625 ≤ e 0 + (e 1 + e 2)) (k3782 : 3747 / 5000 ≤ e 8 + e 0)
    (f41 : 5647 / 10000 ≤ ‖w 5‖) (f44 : 787 / 2500 ≤ ‖w 0‖)
    (f49 : 7143 / 10000 ≤ e 2) (f52 : 139 / 200 ≤ e 5)
    (f60 : 8067 / 10000 ≤ e 3) (f61 : 496 / 625 ≤ e 4) : False := by
  have f63 := nDR hc 0 3 (249 / 100) (5993 / 10000) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [f60, f61, f52, f32, f33, hc.2.2.1 8])
  have f65 := nDL hc 0 8 (243 / 500) (6337 / 5000) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f60, f61, f52, f32, f33])
  have f66 := nDL hc 3 2 (991 / 1000) (5963 / 5000) f63 hu3
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f60, f61, f52, f32, f33])
  have f67 := nDR hc 3 4 (1083 / 1000) (1109 / 1000) f63 hu3
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f49, f61, f52, f32, f33])
  have f68 := nDR hc 5 6 (971 / 1000) (6017 / 5000) f41 hu5
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f49, f60, f61, f32, f33])
  have f69 := nRO hc 2 6 (18 / 125) (13523 / 10000) f68
    (by norm_num [nArc, f9c]; linarith only [f49,
    f60, f61, f52]) (by norm_num [nArc, f9c]; linarith only [k3782, f27, f32, f33])
  have f70 := nRO hc 4 8 (31 / 200) (6447 / 5000) f65
    (by norm_num [nArc, f9c]; linarith only [f61,
    f52, f32, f33]) (by norm_num [nArc, f9c]; linarith only [k3782, f27, f49, f60])
  have f71 := nPE hc 2 (3741 / 5000) f66 f69 f63 hu3
  have f72 := nPE hc 3 (1697 / 2000) f63 hu3 f67 f70
  have f73 := nPE hc 4 (1039 / 1250) f67 f70 f41 hu5
  have f74 := nDR hc 0 1 (913 / 1000) (11609 / 10000) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [f27, f71, f72, f73, f52, f32, f33, hc.2.2.1 8])
  have f75 := nDR hc 0 3 (241 / 100) (6141 / 10000) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [f72, f73, f52, f32, f33, hc.2.2.1 8])
  have f76 := nDL hc 0 5 (2601 / 1000) (291 / 500) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f72, f73])
  have f77 := nDL hc 0 7 (289 / 250) (2711 / 2500) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f72, f73, f52, f32])
  have f78 := nDL hc 0 8 (407 / 1000) (3203 / 2500) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f72, f73, f52, f32, f33])
  have f80 := nDL hc 3 2 (911 / 1000) (3127 / 2500) f75 hu3
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f72, f73, f52, f32, f33])
  have f82 := nDL hc 5 4 (497 / 500) (11899 / 10000) f76 hu5
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f71, f72, f52, f32, f33])
  have f83 := nDR hc 5 6 (429 / 500) (799 / 625) f76 hu5
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f71, f72, f73, f32, f33])
  have f84 := nRO hc 6 2 (18 / 125) (13049 / 10000) f80
    (by norm_num [nArc, f9c]; linarith only [k3782,
    f27, f32, f33]) (by norm_num [nArc, f9c]; linarith only [f71, f72, f73, f52])
  have f85 := nRO hc 2 6 (18 / 125) (12773 / 10000) f83
    (by norm_num [nArc, f9c]; linarith only [f71,
    f72, f73, f52]) (by norm_num [nArc, f9c]; linarith only [k3782, f27, f32, f33])
  have f86 := nRO hc 4 8 (117 / 1000) (12723 / 10000) f78
    (by norm_num [nArc, f9c]; linarith only [f73,
    f52, f32, f33]) (by norm_num [nArc, f9c]; linarith only [k3782, f27, f71, f72])
  have f87 := nPE hc 1 (7731 / 10000) f74 (hc.1 1).2 f80 f85
  have f88 := nPE hc 2 (2181 / 2500) f80 f85 f75 hu3
  have f89 := nPE hc 3 (8797 / 10000) f75 hu3 f82 f86
  have f90 := nPE hc 4 (8677 / 10000) f82 f86 f76 hu5
  have f91 := nPE hc 5 (1019 / 1250) f76 hu5 f83 f84
  have f92 := nPE hc 6 (7661 / 10000) f83 f84 f77 (hc.1 7).2
  linarith only [hc.2.2.2.1, pi_lt6, f87, k3782, f88, f89, f90, f91, f92, f33]

private lemma c3c_35 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : 7 / 25 ≤
    ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hl1 : 18 / 25 ≤ ‖w 1‖) (hl2 : 18 / 25 ≤ ‖w 2‖) (hl3 :
    (109 / 200) ≤ ‖w 3‖) (hu3 : ‖w 3‖ ≤ 18 / 25) (hl4 : 18 / 25 ≤ ‖w 4‖) (hl5 : 109 / 200 ≤
    ‖w 5‖) (hu5 : ‖w 5‖ ≤ 18 / 25) (hl6 : 18 / 25 ≤ ‖w 6‖) (hl7 : 18 / 25 ≤ ‖w 7‖) (hl8 : (18
    / 25) ≤ ‖w 8‖) : False := by
  have f27 := nPE hc 1 (3747 / 5000) hl1 (hc.1 1).2 hl2 (hc.1 2).2
  have f28 := nPE hc 2 (6743 / 10000) hl2 (hc.1 2).2 hl3 hu3
  have f29 := nPE hc 3 (6743 / 10000) hl3 hu3 hl4 (hc.1 4).2
  have f30 := nPE hc 4 (6743 / 10000) hl4 (hc.1 4).2 hl5 hu5
  have f31 := nPE hc 5 (6743 / 10000) hl5 hu5 hl6 (hc.1 6).2
  have f32 := nPE hc 6 (3747 / 5000) hl6 (hc.1 6).2 hl7 (hc.1 7).2
  have f33 := nPE hc 7 (3747 / 5000) hl7 (hc.1 7).2 hl8 (hc.1 8).2
  have f34 := nPA hc 3 5 (1919 / 1250) hl3 hu3 hl5 hu5
  have f35 := nPA hc 0 3 (1252 / 625) hl0 hu0 hl3 hu3
  have f37 := nPA hc 1 8 (3747 / 5000) hl1 (hc.1 1).2 hl8 (hc.1 8).2
  have k3432 := nAS hc 3 2 f34
  norm_num [nArc, f9c] at k3432
  have f40 := nDR hc 0 3 (103 / 40) (2929 / 5000) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3432, f31, f32, f33, hc.2.2.1 8])
  have k3503 := nAS hc 0 3 f35
  norm_num [nArc, f9c] at k3503
  have f41 := nDL hc 0 5 (549 / 200) (5647 / 10000) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, k3432])
  have f43 := nDL hc 0 8 (143 / 250) (6119 / 5000) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, k3432, f31, f32, f33])
  have f44 := nDL hc 3 0 (103 / 40) (787 / 2500) f40 hu3
    (by norm_num [nArc, f9c]; linarith only [k3432, f31, f32, f33, hc.2.2.1 8])
  have k3782 := nAS' hc 8 2 f37
  norm_num [nArc, f9c] at k3782
  have f45 := nDL hc 3 2 (1077 / 1000) (2229 / 2000) f40 hu3
    (by norm_num [nArc, f9c]; linarith only [k3432, f31, f32, f33, k3782, f27])
  have f46 := nDR hc 3 4 (1263 / 1000) (4727 / 5000) f40 hu3
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f28, f30, f31, f32, f33])
  have f47 := nDR hc 5 6 (1077 / 1000) (2229 / 2000) f41 hu5
    (by norm_num [nArc, f9c]; linarith only [f32, f33, k3782, f27, f28, k3432])
  have f48 := nRO hc 4 8 (59 / 200) (3383 / 2500) f43
    (by norm_num [nArc, f9c]; linarith only [f30,
    f31, f32, f33]) (by norm_num [nArc, f9c]; linarith only [k3782, f27, f28, f29])
  have f49 := nPE hc 2 (7143 / 10000) f45 (hc.1 2).2 f40 hu3
  have f50 := nPE hc 3 (3683 / 5000) f40 hu3 f46 f48
  have f51 := nPE hc 4 (7189 / 10000) f46 f48 f41 hu5
  have f52 := nPE hc 5 (139 / 200) f41 hu5 f47 (hc.1 6).2
  have f54 := nDL hc 0 8 (551 / 1000) (2509 / 2000) f44 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, k3432, f52, f32, f33])
  have f57 := nDL hc 5 4 (57 / 50) (10569 / 10000) f41 hu5
    (by norm_num [nArc, f9c]; linarith only [k3782, f27, f49, f50, f52, f32, f33])
  have f59 := nRO hc 4 8 (229 / 1000) (6557 / 5000) f54
    (by norm_num [nArc, f9c]; linarith only [f51,
    f52, f32, f33]) (by norm_num [nArc, f9c]; linarith only [k3782, f27, f49, f50])
  have f60 := nPE hc 3 (8067 / 10000) f40 hu3 f57 f59
  have f61 := nPE hc 4 (496 / 625) f57 f59 f41 hu5
  exact c3c_35_p1 hc hu0 hu3 hu5 f27 f32 f33 k3503 k3782 f41 f44 f49 f52 f60 f61

private lemma c3c_36 {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) (hl0 : 7 / 25 ≤
    ‖w 0‖) (hu0 : ‖w 0‖ ≤ 91 / 200) (hl1 : 18 / 25 ≤ ‖w 1‖) (hl2 : 18 / 25 ≤ ‖w 2‖) (hl3 :
    (109 / 200) ≤ ‖w 3‖) (hu3 : ‖w 3‖ ≤ 18 / 25) (hl4 : 18 / 25 ≤ ‖w 4‖) (hl5 : 18 / 25 ≤ ‖w
    5‖) (hl6 : 109 / 200 ≤ ‖w 6‖) (hu6 : ‖w 6‖ ≤ 18 / 25) (hl7 : 18 / 25 ≤ ‖w 7‖) (hl8 : (18
    / 25) ≤ ‖w 8‖) : False := by
  have f27 := nPE hc 1 (3747 / 5000) hl1 (hc.1 1).2 hl2 (hc.1 2).2
  have f28 := nPE hc 2 (6743 / 10000) hl2 (hc.1 2).2 hl3 hu3
  have f29 := nPE hc 3 (6743 / 10000) hl3 hu3 hl4 (hc.1 4).2
  have f30 := nPE hc 4 (3747 / 5000) hl4 (hc.1 4).2 hl5 (hc.1 5).2
  have f31 := nPE hc 5 (6743 / 10000) hl5 (hc.1 5).2 hl6 hu6
  have f32 := nPE hc 6 (6743 / 10000) hl6 hu6 hl7 (hc.1 7).2
  have f33 := nPE hc 7 (3747 / 5000) hl7 (hc.1 7).2 hl8 (hc.1 8).2
  have f35 := nPA hc 0 3 (1252 / 625) hl0 hu0 hl3 hu3
  have f36 := nPA hc 0 6 (1252 / 625) hl0 hu0 hl6 hu6
  have f37 := nPA hc 1 8 (3747 / 5000) hl1 (hc.1 1).2 hl8 (hc.1 8).2
  have k3663 := nAS' hc 6 3 f36
  norm_num [nArc, f9c] at k3663
  have f38 := nDR hc 0 1 (759 / 1000) (2961 / 2500) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [f27, f28, f29, f30, f31, k3663])
  have f39 := nDR hc 0 2 (377 / 250) (4597 / 5000) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [f28, f29, f30, f31, k3663])
  have f40 := nDR hc 0 3 (1091 / 500) (1667 / 2500) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [f29, f30, f31, k3663])
  have k3503 := nAS hc 0 3 f35
  norm_num [nArc, f9c] at k3503
  have f41 := nDL hc 0 6 (1091 / 500) (1667 / 2500) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f29, f30, f31])
  have f42 := nDL hc 0 7 (377 / 250) (4597 / 5000) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f29, f30, f31, f32])
  have f43 := nDL hc 0 8 (759 / 1000) (2961 / 2500) hl0 hu0
    (by norm_num [nArc, f9c]; linarith only [k3503, f29, f30, f31, f32, f33])
  have f44 := nDL hc 3 0 (1091 / 500) (493 / 1250) f40 hu3
    (by norm_num [nArc, f9c]; linarith only [f29, f30, f31, k3663])
  have f45 := nDR hc 3 4 (427 / 500) (521 / 400) f40 hu3
    (by norm_num [nArc, f9c]; linarith only [f30,
    f31, k3663, k3503])
  have f46 := nDL hc 6 5 (427 / 500) (521 / 400) f41 hu6
    (by norm_num [nArc, f9c]; linarith only [k3663, k3503, f29, f30])
  have k3782 := nAS' hc 8 2 f37
  norm_num [nArc, f9c] at k3782
  have f47 := nRO hc 1 5 (59 / 200) (6373 / 5000) f46
    (by norm_num [nArc, f9c]; linarith only [f27,
    f28, f29, f30]) (by norm_num [nArc, f9c]; linarith only [k3782, f31, f32, f33])
  have f48 := nRO hc 8 4 (59 / 200) (6373 / 5000) f45
    (by norm_num [nArc, f9c]; linarith only [k3782,
    f27, f28, f29]) (by norm_num [nArc, f9c]; linarith only [f30, f31, f32, f33])
  have f49 := nPE hc 0 (273 / 400) f44 hu0 f38 f47
  have f50 := nPE hc 2 (7677 / 10000) f39 (hc.1 2).2 f40 hu3
  have f51 := nPE hc 3 (7677 / 10000) f40 hu3 f45 (hc.1 4).2
  have f52 := nPE hc 5 (7677 / 10000) f46 (hc.1 5).2 f41 hu6
  have f53 := nPE hc 6 (7677 / 10000) f41 hu6 f42 (hc.1 7).2
  have f54 := nPE hc 8 (273 / 400) f43 f48 f44 hu0
  linarith only [hc.2.2.2.1, pi_lt6, f49, f27, f50, f51, f30, f52, f53, f33, f54]

private lemma nCfgV {v : Fin 9 → Space 2}
    (hv : ∀ i, v i ≠ 0 ∧ ‖v i‖ ≤ rs9)
    (hdist : ∀ i j, i ≠ j → 1 ≤ ‖v i - v j‖ ∧ ‖v i - v j‖ ≤ 31863 / 12500)
    (i₀ : Fin 9) :
    ∃ (τ : Equiv.Perm (Fin 9)) (e : Fin 9 → ℝ), τ 0 = i₀ ∧ NCf (v ∘ τ) e := by
  obtain ⟨σ, e₀, he0, hsum0, _, hang0⟩ :=
    cyclic_polar_order (by omega : 2 ≤ 9) v (fun i => (hv i).1)
  let s : Fin 9 := σ.symm i₀
  let sh : Equiv.Perm (Fin 9) :=
    { toFun := fun k => ⟨(k.1 + s.1) % 9, Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.1 + 9 - s.1) % 9, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => Fin.ext (by dsimp only; omega)
      right_inv := fun k => Fin.ext (by dsimp only; omega) }
  let τ : Equiv.Perm (Fin 9) := sh.trans σ
  let e : Fin 9 → ℝ := e₀ ∘ sh
  have hτ0 : τ 0 = i₀ := by
    change σ ⟨(0 + s.1) % 9, _⟩ = i₀
    have : (⟨(0 + s.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = s :=
      Fin.ext (by dsimp only; have := s.2; omega)
    rw [this]; exact σ.apply_symm_apply i₀
  have harc : ∀ a b : Fin 9, cArc e a b = cArc e₀ (sh a) (sh b) := by
    intro a b
    dsimp only [cArc, e, Function.comp_apply]
    refine Equiv.sum_comp sh (fun k =>
      if ((sh a).1 < (sh b).1 ∧ (sh a).1 ≤ k.1 ∧ k.1 < (sh b).1) ∨
        ((sh b).1 < (sh a).1 ∧ ((sh a).1 ≤ k.1 ∨ k.1 < (sh b).1))
      then e₀ k else 0) ▸ Finset.sum_congr rfl fun k _ => ?_
    have ha := a.2; have hb := b.2; have hk := k.2; have hs := s.2
    have hsa : (sh a).1 = (a.1 + s.1) % 9 := rfl
    have hsb : (sh b).1 = (b.1 + s.1) % 9 := rfl
    have hsk : (sh k).1 = (k.1 + s.1) % 9 := rfl
    rw [hsa, hsb, hsk]
    by_cases h1 : (a.1 < b.1 ∧ a.1 ≤ k.1 ∧ k.1 < b.1) ∨ (b.1 < a.1 ∧ (a.1 ≤ k.1 ∨ k.1 < b.1))
    · have h2 : ((a.1 + s.1) % 9 < (b.1 + s.1) % 9 ∧ (a.1 + s.1) % 9 ≤ (k.1 + s.1) % 9 ∧
          (k.1 + s.1) % 9 < (b.1 + s.1) % 9) ∨
          ((b.1 + s.1) % 9 < (a.1 + s.1) % 9 ∧
            ((a.1 + s.1) % 9 ≤ (k.1 + s.1) % 9 ∨ (k.1 + s.1) % 9 < (b.1 + s.1) % 9)) := by omega
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ (((a.1 + s.1) % 9 < (b.1 + s.1) % 9 ∧ (a.1 + s.1) % 9 ≤ (k.1 + s.1) % 9 ∧
          (k.1 + s.1) % 9 < (b.1 + s.1) % 9) ∨
          ((b.1 + s.1) % 9 < (a.1 + s.1) % 9 ∧
            ((a.1 + s.1) % 9 ≤ (k.1 + s.1) % 9 ∨ (k.1 + s.1) % 9 < (b.1 + s.1) % 9))) := by omega
      rw [if_neg h1, if_neg h2]
  refine ⟨τ, e, hτ0, fun i => hv (τ i),
    fun i j hij => hdist (τ i) (τ j) (τ.injective.ne hij),
    fun k => he0 (sh k), ?_, fun a b hab => ?_⟩
  · rw [← nSum9]
    exact (Equiv.sum_comp sh e₀).trans hsum0
  · rw [harc a b, harc b a]
    exact hang0 (sh a) (sh b) (sh.injective.ne hab)

private def rP9 : Equiv.Perm (Fin 9) where
  toFun k := ⟨(9 - k.1) % 9, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(9 - k.1) % 9, Nat.mod_lt _ (by omega)⟩
  left_inv k := Fin.ext (by dsimp only; omega)
  right_inv k := Fin.ext (by dsimp only; omega)

private lemma nCfgR {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e) :
    ∃ e' : Fin 9 → ℝ, NCf (w ∘ rP9) e' := by
  let er : Equiv.Perm (Fin 9) :=
    { toFun := fun k => ⟨8 - k.1, by omega⟩
      invFun := fun k => ⟨8 - k.1, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp only; omega)
      right_inv := fun k => Fin.ext (by dsimp only; omega) }
  let e' : Fin 9 → ℝ := e ∘ er
  have harc : ∀ a b : Fin 9, a ≠ b →
      cArc e' a b = cArc e (rP9 b) (rP9 a) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    dsimp only [cArc, e', Function.comp_apply]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Equiv.sum_comp er fun k =>
      if ((rP9 b).1 < (rP9 a).1 ∧ (rP9 b).1 ≤ k.1 ∧ k.1 < (rP9 a).1) ∨
        ((rP9 a).1 < (rP9 b).1 ∧ ((rP9 b).1 ≤ k.1 ∨ k.1 < (rP9 a).1))
      then e k else 0)
    have ha := a.2; have hb := b.2; have hk := k.2
    have hra : (rP9 a).1 = (9 - a.1) % 9 := rfl
    have hrb : (rP9 b).1 = (9 - b.1) % 9 := rfl
    have hrk : (er k).1 = 8 - k.1 := rfl
    rw [hra, hrb, hrk]
    by_cases h1 : (a.1 < b.1 ∧ a.1 ≤ k.1 ∧ k.1 < b.1) ∨ (b.1 < a.1 ∧ (a.1 ≤ k.1 ∨ k.1 < b.1))
    · have h2 : ((9 - b.1) % 9 < (9 - a.1) % 9 ∧ (9 - b.1) % 9 ≤ 8 - k.1 ∧
          8 - k.1 < (9 - a.1) % 9) ∨
          ((9 - a.1) % 9 < (9 - b.1) % 9 ∧
            ((9 - b.1) % 9 ≤ 8 - k.1 ∨ 8 - k.1 < (9 - a.1) % 9)) := by omega
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ (((9 - b.1) % 9 < (9 - a.1) % 9 ∧ (9 - b.1) % 9 ≤ 8 - k.1 ∧
          8 - k.1 < (9 - a.1) % 9) ∨
          ((9 - a.1) % 9 < (9 - b.1) % 9 ∧
            ((9 - b.1) % 9 ≤ 8 - k.1 ∨ 8 - k.1 < (9 - a.1) % 9))) := by omega
      rw [if_neg h1, if_neg h2]
  refine ⟨e', fun i => hc.1 (rP9 i),
    fun i j hij => hc.2.1 _ _ (rP9.injective.ne hij),
    fun k => hc.2.2.1 (er k), ?_, fun a b hab => ?_⟩
  · rw [← nSum9]
    exact (Equiv.sum_comp er e).trans (nSum9 e ▸ hc.2.2.2.1)
  · rw [harc a b hab, harc b a hab.symm, min_comm]
    exact hc.2.2.2.2 _ _ (rP9.injective.ne hab)

private lemma nCfg2 {v : Fin 9 → Space 2}
    (hv : ∀ i, v i ≠ 0 ∧ ‖v i‖ ≤ rs9)
    (hdist : ∀ i j, i ≠ j → 1 ≤ ‖v i - v j‖ ∧ ‖v i - v j‖ ≤ 31863 / 12500)
    {i₀ i₁ : Fin 9} (h01 : i₀ ≠ i₁) :
    ∃ (τ : Equiv.Perm (Fin 9)) (e : Fin 9 → ℝ) (m : Fin 9),
      1 ≤ m.1 ∧ m.1 ≤ 4 ∧ τ 0 = i₀ ∧ τ m = i₁ ∧ NCf (v ∘ τ) e := by
  obtain ⟨τ, e, hτ0, hc⟩ := nCfgV hv hdist i₀
  let m₀ : Fin 9 := τ.symm i₁
  have hm0_pos : 1 ≤ m₀.1 := by
    have : m₀ ≠ 0 := fun h => h01 (by rw [← hτ0, ← h, τ.apply_symm_apply])
    have := Fin.val_ne_of_ne this; omega
  by_cases hm4 : m₀.1 ≤ 4
  · exact ⟨τ, e, m₀, hm0_pos, hm4, hτ0, τ.apply_symm_apply i₁, hc⟩
  · obtain ⟨e', hc'⟩ := nCfgR hc
    let m : Fin 9 := ⟨9 - m₀.1, by omega⟩
    have hrm : rP9 m = m₀ := Fin.ext (by change (9 - (9 - m₀.1)) % 9 = m₀.1; omega)
    refine ⟨rP9.trans τ, e', m, by dsimp only [m]; omega, by dsimp only [m]; omega,
      hτ0, ?_, hc'⟩
    change τ (rP9 m) = i₁
    rw [hrm]; exact τ.apply_symm_apply i₁

private lemma no9_2ce {w : Fin 9 → Space 2} {e : Fin 9 → ℝ} (hc : NCf w e)
    {a b : Fin 9} (ha2 : 2 ≤ a.1) (hab2 : a.1 + 2 ≤ b.1) (hb7 : b.1 ≤ 7)
    (hsm_all : ∀ k : Fin 9, 91 / 200 ≤ ‖w k‖)
    (hsm_mem : ∀ k : Fin 9, k = 0 ∨ k = a ∨ k = b → ‖w k‖ ≤ 13 / 20)
    (hlg_ne : ∀ k : Fin 9, k ≠ 0 → k ≠ a → k ≠ b → 13 / 20 ≤ ‖w k‖)
    (hedge_ll : ∀ k : Fin 9, k ≠ 0 → k ≠ a → k ≠ b →
      k + 1 ≠ 0 → k + 1 ≠ a → k + 1 ≠ b → 3747 / 5000 ≤ e k) : False := by
  have hpart3 : cArc e 0 a + cArc e a b + cArc e b 0 = 2 * Real.pi := by
    rw [← hc.2.2.2.1, ← nSum9]
    simp only [cArc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := k.2; have := b.2
    have h0v : (0 : Fin 9).1 = 0 := rfl
    rw [h0v]; split_ifs <;> first | ring1 | omega
  have h0a_ne : (0 : Fin 9) ≠ a := Fin.ne_of_val_ne (by change 0 ≠ a.1; omega)
  have hab_ne : a ≠ b := Fin.ne_of_val_ne (by omega)
  have hb0_ne : b ≠ 0 := Fin.ne_of_val_ne (by change b.1 ≠ 0; omega)
  have hc1 := vA_2ca (hsm_all 0) (hsm_mem 0 (Or.inl rfl))
    (hsm_all a) (hsm_mem a (Or.inr (Or.inl rfl))) (hc.2.1 0 a h0a_ne).1
  have hc2 := vA_2ca (hsm_all a) (hsm_mem a (Or.inr (Or.inl rfl)))
    (hsm_all b) (hsm_mem b (Or.inr (Or.inr rfl))) (hc.2.1 a b hab_ne).1
  have hc3 := vA_2ca (hsm_all b) (hsm_mem b (Or.inr (Or.inr rfl)))
    (hsm_all 0) (hsm_mem 0 (Or.inl rfl)) (hc.2.1 b 0 hb0_ne).1
  have ha01 : vAng (w 0) (w a) ≤ cArc e 0 a := by
    rw [hc.2.2.2.2 0 a h0a_ne]; exact min_le_left _ _
  have ha12 : vAng (w a) (w b) ≤ cArc e a b := by
    rw [hc.2.2.2.2 a b hab_ne]; exact min_le_left _ _
  have ha20 : vAng (w b) (w 0) ≤ cArc e b 0 := by
    rw [hc.2.2.2.2 b 0 hb0_ne]; exact min_le_left _ _
  let t₀ : ℝ := (‖w 0‖ - 91 / 200) / (39 / 200)
  let t₁ : ℝ := (‖w a‖ - 91 / 200) / (39 / 200)
  let t₂ : ℝ := (‖w b‖ - 91 / 200) / (39 / 200)
  have ht0 : 0 ≤ t₀ ∧ t₀ ≤ 1 ∧ ‖w 0‖ = 91 / 200 + (39 / 200) * t₀ :=
    ⟨by dsimp only [t₀]; linarith [hsm_all 0],
      by dsimp only [t₀]; linarith [hsm_mem 0 (Or.inl rfl)], by dsimp only [t₀]; ring⟩
  have ht1 : 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ ‖w a‖ = 91 / 200 + (39 / 200) * t₁ :=
    ⟨by dsimp only [t₁]; linarith [hsm_all a],
      by dsimp only [t₁]; linarith [hsm_mem a (Or.inr (Or.inl rfl))],
      by dsimp only [t₁]; ring⟩
  have ht2 : 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ ‖w b‖ = 91 / 200 + (39 / 200) * t₂ :=
    ⟨by dsimp only [t₂]; linarith [hsm_all b],
      by dsimp only [t₂]; linarith [hsm_mem b (Or.inr (Or.inr rfl))],
      by dsimp only [t₂]; ring⟩
  have hT : (18477 / 10000 : ℝ) ≤ t₀ + t₁ + t₂ := by
    linarith [pi_lt6, ht0.2.2, ht1.2.2, ht2.2.2]
  let phi : ℝ → ℝ := fun t =>
    (529 / 1000 : ℝ) + (2297 / 10000 : ℝ) * t + (3 / 40 : ℝ) * t * (1 - t)
  have he_sm_r : ∀ (s : Fin 9) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ‖w s‖ = 91 / 200 + (39 / 200) * t →
      s + 1 ≠ 0 → s + 1 ≠ a → s + 1 ≠ b → phi t ≤ e s := fun s t h0 h1 heq n0 na nb => by
    have hne : s ≠ s + 1 := fun h => by
      have : s.1 = (s.1 + 1) % 9 := congrArg Fin.val h; have := s.2; omega
    exact le_trans (vA_2cb h0 h1 heq (hlg_ne _ n0 na nb) (hc.1 _).2 (hc.2.1 _ _ hne).1)
      (nEGe hc s)
  have he_sm_l : ∀ (s : Fin 9) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ‖w s‖ = 91 / 200 + (39 / 200) * t →
      s - 1 ≠ 0 → s - 1 ≠ a → s - 1 ≠ b → phi t ≤ e (s - 1) := fun s t h0 h1 heq n0 na nb => by
    have hadd : s - 1 + 1 = s := sub_add_cancel s 1
    have hne : s ≠ s - 1 := fun h => by
      have h1 : ((s - 1).1 + 1) % 9 = s.1 := congrArg Fin.val hadd
      rw [← h] at h1; have := s.2; omega
    have hang := vA_2cb h0 h1 heq (hlg_ne _ n0 na nb) (hc.1 _).2 (hc.2.1 _ _ hne).1
    rw [vA_comm] at hang
    exact le_trans hang (by simpa only [hadd] using nEGe hc (s - 1))
  have hsum_ge : 3 * (3747 / 5000 : ℝ) + 2 * (phi t₀ + phi t₁ + phi t₂) ≤ 2 * Real.pi := by
    let S6 : Finset (Fin 9) := {0, 8, a, a - 1, b, b - 1}
    have hval_a1 : (a - 1).1 = a.1 - 1 := by
      have : ((a - 1) + 1).1 = a.1 := congrArg Fin.val (sub_add_cancel a 1)
      change (a - 1).1 = a.1 - 1
      have h1 : ((a - 1).1 + 1) % 9 = a.1 := this
      have := (a - 1).2; omega
    have hval_b1 : (b - 1).1 = b.1 - 1 := by
      have h1 : ((b - 1).1 + 1) % 9 = b.1 := congrArg Fin.val (sub_add_cancel b 1)
      have := (b - 1).2; omega
    have hval_a' : (a + 1).1 = a.1 + 1 := by change (a.1 + 1) % 9 = a.1 + 1; omega
    have hval_b' : (b + 1).1 = b.1 + 1 := by change (b.1 + 1) % 9 = b.1 + 1; omega
    have ne_v : ∀ {x y : Fin 9}, x.1 ≠ y.1 → x ≠ y := fun h => Fin.ne_of_val_ne h
    have h0v : (0 : Fin 9).1 = 0 := rfl
    have hS6_sum : ∑ k ∈ S6, e k = e 0 + e 8 + e a + e (a - 1) + e b + e (b - 1) := by
      dsimp only [S6]
      rw [Finset.sum_insert (by simp [Fin.ext_iff, hval_a1, hval_b1]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff, hval_a1, hval_b1]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff, hval_a1, hval_b1]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff, hval_a1]; omega),
        Finset.sum_pair (ne_v (by rw [hval_b1]; omega))]
      ring
    have hS6_card : S6.card = 6 := by
      dsimp only [S6]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hval_a1, hval_b1]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hval_a1, hval_b1]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hval_a1, hval_b1]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hval_a1]; omega),
        Finset.card_pair (ne_v (by rw [hval_b1]; omega))]
    have hSc_card : S6ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hS6_card]
    have hSc_sum : 3 * (3747 / 5000 : ℝ) ≤ ∑ k ∈ S6ᶜ, e k := by
      have hle : ∑ _k ∈ S6ᶜ, (3747 / 5000 : ℝ) ≤ ∑ k ∈ S6ᶜ, e k :=
        Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_compl] at hk
          dsimp only [S6] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rcases hk with ⟨n0, n8, na, na1, nb, nb1⟩
          have hk1 : (k + 1).1 = (k.1 + 1) % 9 := rfl
          have := k.2
          exact hedge_ll k n0 na nb
            (ne_v fun h => n8 (Fin.ext (by rw [hk1, h0v] at h; change k.1 = 8; omega)))
            (ne_v fun h => na1 (Fin.ext (by rw [hk1] at h; rw [hval_a1]; omega)))
            (ne_v fun h => nb1 (Fin.ext (by rw [hk1] at h; rw [hval_b1]; omega)))
      rw [Finset.sum_const, hSc_card, nsmul_eq_mul] at hle; linarith only [hle]
    have hp0r := he_sm_r 0 t₀ ht0.1 ht0.2.1 ht0.2.2 (by simp)
      (ne_v (by change 1 ≠ a.1; omega)) (ne_v (by change 1 ≠ b.1; omega))
    have hp0l : phi t₀ ≤ e 8 := he_sm_l 0 t₀ ht0.1 ht0.2.1 ht0.2.2 (by simp)
      (ne_v (by change 8 ≠ a.1; omega)) (ne_v (by change 8 ≠ b.1; omega))
    have hpar := he_sm_r a t₁ ht1.1 ht1.2.1 ht1.2.2
      (ne_v (by rw [hval_a', h0v]; omega)) (ne_v (by rw [hval_a']; omega))
      (ne_v (by rw [hval_a']; omega))
    have hpal := he_sm_l a t₁ ht1.1 ht1.2.1 ht1.2.2
      (ne_v (by rw [hval_a1, h0v]; omega)) (ne_v (by rw [hval_a1]; omega))
      (ne_v (by rw [hval_a1]; omega))
    have hpbr := he_sm_r b t₂ ht2.1 ht2.2.1 ht2.2.2
      (ne_v (by rw [hval_b', h0v]; omega)) (ne_v (by rw [hval_b']; omega))
      (ne_v (by rw [hval_b']; omega))
    have hpbl := he_sm_l b t₂ ht2.1 ht2.2.1 ht2.2.2
      (ne_v (by rw [hval_b1, h0v]; omega)) (ne_v (by rw [hval_b1]; omega))
      (ne_v (by rw [hval_b1]; omega))
    have htot : ∑ k ∈ S6, e k + ∑ k ∈ S6ᶜ, e k = 2 * Real.pi := by
      rw [Finset.sum_add_sum_compl, nSum9, hc.2.2.2.1]
    linarith
  let T : ℝ := t₀ + t₁ + t₂
  have hconc_nn : 0 ≤ t₀ * (1 - t₀) + t₁ * (1 - t₁) + t₂ * (1 - t₂) :=
    add_nonneg (add_nonneg (mul_nonneg ht0.1 (by linarith [ht0.2.1]))
      (mul_nonneg ht1.1 (by linarith [ht1.2.1])))
      (mul_nonneg ht2.1 (by linarith [ht2.2.1]))
  have hphi_sum : phi t₀ + phi t₁ + phi t₂ =
      3 * (529 / 1000) + (2297 / 10000) * T +
        (3 / 40) * (t₀ * (1 - t₀) + t₁ * (1 - t₁) + t₂ * (1 - t₂)) := by
    dsimp only [phi, T]; ring
  by_cases hT2 : 2 ≤ T
  · linarith [pi_lt6]
  · have hid : t₀ * (1 - t₀) + t₁ * (1 - t₁) + t₂ * (1 - t₂) - (T - 1) * (2 - T) =
        2 * ((1 - t₀) * (1 - t₁) * (1 - t₂) + t₀ * t₁ * t₂) := by dsimp only [T]; ring
    have hrhs : 0 ≤ (1 - t₀) * (1 - t₁) * (1 - t₂) + t₀ * t₁ * t₂ :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith [ht0.2.1]) (by linarith [ht1.2.1]))
        (by linarith [ht2.2.1])) (mul_nonneg (mul_nonneg ht0.1 ht1.1) ht2.1)
    have hquad : 0 ≤
        (T - 18477 / 10000) * ((2297 / 10000) - (3 / 40) * (T + 18477 / 10000 - 3)) :=
      mul_nonneg (by dsimp only [T]; linarith) (by linarith)
    have hqeq : (2297 / 10000 : ℝ) * T + (3 / 40) * ((T - 1) * (2 - T)) =
        (2297 / 10000) * (18477 / 10000) +
          (3 / 40) * ((18477 / 10000 - 1) * (2 - 18477 / 10000)) +
          (T - 18477 / 10000) * ((2297 / 10000) - (3 / 40) * (T + 18477 / 10000 - 3)) := by
      ring
    have hval : (3141593 / 500000 : ℝ) < 3 * (3747 / 5000) +
        2 * (3 * (529 / 1000) + (2297 / 10000) * T + (3 / 40) * ((T - 1) * (2 - T))) := by
      linarith only [hquad, hqeq]
    linarith [pi_lt6]

private lemma no9_2c {y : Fin 9 → Space 2}
    (hmono : Monotone fun i : Fin 9 => ‖y i‖)
    (hy : ∀ i, y i ≠ 0 ∧ ‖y i‖ ≤ rs9)
    (hdist : ∀ i j, i ≠ j → 1 ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ 31863 / 12500)
    (h0_lo : 91 / 200 ≤ ‖y 0‖) (h2_hi : ‖y 2‖ < 13 / 20) : False := by
  obtain ⟨τ, e, hτ0, hc⟩ := nCfgV hy hdist 0
  let w : Fin 9 → Space 2 := y ∘ τ
  have hsm_all : ∀ k : Fin 9, 91 / 200 ≤ ‖w k‖ :=
    fun k => le_trans h0_lo (hmono (Fin.zero_le (τ k)))
  have h3_lo : 13 / 20 ≤ ‖y 3‖ := by
    by_contra h3; push Not at h3
    let S : Finset (Fin 9) := Finset.univ.filter fun k : Fin 9 => (τ k).1 ≤ 3
    have hcard : S.card = 4 := by
      have : S = (Finset.univ.filter fun j : Fin 9 => j.1 ≤ 3).image τ.symm := by
        ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨τ k, h, τ.symm_apply_apply k⟩,
          fun ⟨j, hj, hjk⟩ => by rw [← hjk, τ.apply_symm_apply]; exact hj⟩
      rw [this, Finset.card_image_of_injective _ τ.symm.injective]
      have : (Finset.univ.filter fun j : Fin 9 => j.1 ≤ 3) = {0, 1, 2, 3} := by
        ext j; fin_cases j <;> simp
      rw [this]; simp
    have h0S : (0 : Fin 9) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hτ0]; norm_num
    have hex3 : ∃ a b c : Fin 9, 0 < a.1 ∧ a.1 < b.1 ∧ b.1 < c.1 ∧
        a ∈ S ∧ b ∈ S ∧ c ∈ S := by
      let S' : Finset (Fin 9) := S.erase 0
      have hc3 : S'.card = 3 := by rw [Finset.card_erase_of_mem h0S, hcard]
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
      have ha_min := Finset.exists_min_image S' Fin.val ⟨a, ha⟩
      rcases ha_min with ⟨m₁, hm₁, hmin₁⟩
      let S'' : Finset (Fin 9) := S'.erase m₁
      have hc2 : S''.card = 2 := by rw [Finset.card_erase_of_mem hm₁, hc3]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S''.card)
      rcases Finset.exists_min_image S'' Fin.val ⟨b, hb⟩ with ⟨m₂, hm₂, hmin₂⟩
      let S''' : Finset (Fin 9) := S''.erase m₂
      have hc1 : S'''.card = 1 := by rw [Finset.card_erase_of_mem hm₂, hc2]
      obtain ⟨m₃, hm₃⟩ := Finset.card_pos.mp (by omega : 0 < S'''.card)
      have hm1S := Finset.mem_of_mem_erase hm₁
      have hm10 : m₁.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm₁)
      have hm2S' := Finset.mem_of_mem_erase hm₂
      have hm21 : m₂.1 ≠ m₁.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm₂)
      have hm3S'' := Finset.mem_of_mem_erase hm₃
      have hm32 : m₃.1 ≠ m₂.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm₃)
      have h12 := hmin₁ m₂ hm2S'
      have h23 := hmin₂ m₃ hm3S''
      exact ⟨m₁, m₂, m₃, by omega, by omega, by omega, hm1S,
        Finset.mem_of_mem_erase hm2S', Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm3S'')⟩
    rcases hex3 with ⟨a, b, c, h0a, hab, hbc, haS, hbS, hcS⟩
    have hhiS : ∀ k ∈ S, ‖w k‖ ≤ 13 / 20 := fun k hk => by
      have hk3 : τ k ≤ 3 := (Finset.mem_filter.mp hk).2
      exact le_trans (hmono hk3) h3.le
    have hpb : ∀ i j : Fin 9, i ≠ j → i ∈ S → j ∈ S → (7 / 4 : ℝ) ≤ cArc e i j :=
      fun i j hij hi hj => le_trans (vApb (th := 7 / 4) (hsm_all i) (hhiS i hi)
        (hsm_all j) (hhiS j hj) (hc.2.1 i j hij).1
        (by norm_num [pbQ, cLb]; norm_num [cL8s]; norm_num [pbC]))
        (by rw [hc.2.2.2.2 i j hij]; exact min_le_left _ _)
    have h1 := hpb 0 a (Fin.ne_of_val_ne (by change 0 ≠ a.1; omega)) h0S haS
    have h2 := hpb a b (Fin.ne_of_val_ne (by omega)) haS hbS
    have h3' := hpb b c (Fin.ne_of_val_ne (by omega)) hbS hcS
    have h4 := hpb c 0 (Fin.ne_of_val_ne (by change c.1 ≠ 0; omega)) hcS h0S
    have hpart : cArc e 0 a + cArc e a b + cArc e b c + cArc e c 0 = ∑ k : Fin 9, e k := by
      simp only [cArc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := k.2; have := c.2
      have h0v : (0 : Fin 9).1 = 0 := rfl
      rw [h0v]
      split_ifs <;> first | ring1 | omega
    rw [nSum9, hc.2.2.2.1] at hpart
    linarith [pi_lt6]
  have hk_sm : ∀ k : Fin 9, (τ k).1 ≤ 2 → ‖w k‖ ≤ 13 / 20 := fun k hk =>
    le_trans (hmono (show τ k ≤ 2 from hk)) h2_hi.le
  have hk_lg : ∀ k : Fin 9, 3 ≤ (τ k).1 → 13 / 20 ≤ ‖w k‖ := fun k hk =>
    le_trans h3_lo (hmono (show (3 : Fin 9) ≤ τ k from hk))
  let m₁' : Fin 9 := τ.symm 1
  let m₂' : Fin 9 := τ.symm 2
  have hm10 : m₁'.1 ≠ 0 := Fin.val_ne_of_ne fun h : m₁' = 0 => (by simp : (1 : Fin 9) ≠ 0)
    (by have h' := congrArg τ h; rwa [τ.apply_symm_apply, hτ0] at h')
  have hm20 : m₂'.1 ≠ 0 := Fin.val_ne_of_ne fun h : m₂' = 0 => (by simp : (2 : Fin 9) ≠ 0)
    (by have h' := congrArg τ h; rwa [τ.apply_symm_apply, hτ0] at h')
  have hm12 : m₁'.1 ≠ m₂'.1 := Fin.val_ne_of_ne (τ.symm.injective.ne (by simp))
  obtain ⟨a, b, h0a, hab, hset⟩ : ∃ a b : Fin 9, 0 < a.1 ∧ a.1 < b.1 ∧
      ∀ k : Fin 9, (τ k).1 ≤ 2 ↔ k = 0 ∨ k = a ∨ k = b := by
    have hiff : ∀ k : Fin 9, (τ k).1 ≤ 2 ↔ k = 0 ∨ k = m₁' ∨ k = m₂' := fun k => by
      refine ⟨fun h => ?_, ?_⟩
      · have hcases : τ k = 0 ∨ τ k = 1 ∨ τ k = 2 := by
          have hv : (τ k).1 = 0 ∨ (τ k).1 = 1 ∨ (τ k).1 = 2 := by omega
          rcases hv with hv | hv | hv
          exacts [Or.inl (Fin.ext hv), Or.inr (Or.inl (Fin.ext hv)),
            Or.inr (Or.inr (Fin.ext hv))]
        rcases hcases with h0 | h1 | h2
        · exact Or.inl (τ.injective (h0.trans hτ0.symm))
        · exact Or.inr (Or.inl (by dsimp only [m₁']; rw [← h1, τ.symm_apply_apply]))
        · exact Or.inr (Or.inr (by dsimp only [m₂']; rw [← h2, τ.symm_apply_apply]))
      · rintro (rfl | rfl | rfl)
        · rw [hτ0]; norm_num
        · dsimp only [m₁']; rw [τ.apply_symm_apply]; norm_num
        · dsimp only [m₂']; rw [τ.apply_symm_apply]; norm_num
    by_cases hlt : m₁'.1 < m₂'.1
    · exact ⟨m₁', m₂', by omega, hlt, hiff⟩
    · refine ⟨m₂', m₁', by omega, by omega, fun k => (hiff k).trans ?_⟩
      tauto
  have hlg_ne : ∀ k : Fin 9, k ≠ 0 → k ≠ a → k ≠ b → 13 / 20 ≤ ‖w k‖ := fun k h0 ha hb =>
    hk_lg k (by have := mt (hset k).mp (by tauto); omega)
  have hsm_mem : ∀ k : Fin 9, k = 0 ∨ k = a ∨ k = b → ‖w k‖ ≤ 13 / 20 := fun k hk =>
    hk_sm k ((hset k).mpr hk)
  have hedge_ll : ∀ k : Fin 9, k ≠ 0 → k ≠ a → k ≠ b →
      k + 1 ≠ 0 → k + 1 ≠ a → k + 1 ≠ b → 3747 / 5000 ≤ e k := fun k h1 h2 h3 h4 h5 h6 =>
    nPE hc k (3747 / 5000) (hlg_ne k h1 h2 h3) (hc.1 k).2
      (hlg_ne (k + 1) h4 h5 h6) (hc.1 (k + 1)).2
  have hedge_sl : ∀ k : Fin 9, (k = 0 ∨ k = a ∨ k = b) →
      k + 1 ≠ 0 → k + 1 ≠ a → k + 1 ≠ b → 5291 / 10000 ≤ e k := fun k hs h4 h5 h6 =>
    nPE hc k (5291 / 10000) (hsm_all k) (hsm_mem k hs)
      (hlg_ne (k + 1) h4 h5 h6) (hc.1 (k + 1)).2
  have hedge_ls : ∀ k : Fin 9, k ≠ 0 → k ≠ a → k ≠ b →
      (k + 1 = 0 ∨ k + 1 = a ∨ k + 1 = b) → 5291 / 10000 ≤ e k := fun k h1 h2 h3 hs =>
    nPE hc k (5291 / 10000) (hlg_ne k h1 h2 h3) (hc.1 k).2
      (hsm_all (k + 1)) (hsm_mem (k + 1) hs)
  have hedge_ss : ∀ k : Fin 9, (k = 0 ∨ k = a ∨ k = b) →
      (k + 1 = 0 ∨ k + 1 = a ∨ k + 1 = b) → 351 / 200 ≤ e k := fun k hs1 hs2 =>
    nPE hc k (351 / 200) (hsm_all k) (hsm_mem k hs1)
      (hsm_all (k + 1)) (hsm_mem (k + 1) hs2)
  have hedge_any : ∀ k : Fin 9, 5291 / 10000 ≤ e k := fun k => by
    by_cases h1 : k = 0 ∨ k = a ∨ k = b <;> by_cases h2 : k + 1 = 0 ∨ k + 1 = a ∨ k + 1 = b
    · linarith [hedge_ss k h1 h2]
    · exact hedge_sl k h1 (by tauto) (by tauto) (by tauto)
    · exact hedge_ls k (by tauto) (by tauto) (by tauto) h2
    · linarith [hedge_ll k (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)]
  have hnonadj : 2 ≤ a.1 ∧ a.1 + 2 ≤ b.1 ∧ b.1 ≤ 7 := by
    by_contra hbad
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 9, (k₀ = 0 ∨ k₀ = a ∨ k₀ = b) ∧
        (k₀ + 1 = 0 ∨ k₀ + 1 = a ∨ k₀ + 1 = b) := by
      have hb9 := b.2
      by_cases ha1 : a.1 = 1
      · exact ⟨0, Or.inl rfl, Or.inr (Or.inl (Fin.ext ha1.symm))⟩
      · by_cases hab1 : b.1 = a.1 + 1
        · refine ⟨a, Or.inr (Or.inl rfl), Or.inr (Or.inr (Fin.ext ?_))⟩
          change (a.1 + 1) % 9 = b.1; omega
        · have hb8 : b.1 = 8 := by omega
          refine ⟨b, Or.inr (Or.inr rfl), Or.inl (Fin.ext ?_)⟩
          change (b.1 + 1) % 9 = 0; omega
    have hss := hedge_ss k₀ hk₀.1 hk₀.2
    let bad : Finset (Fin 9) := {0, a, b, 8, a - 1, b - 1}
    have h6 : bad.card ≤ 6 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      Finset.card_le_two)))))))
    have hll_of : ∀ k ∉ bad, 3747 / 5000 ≤ e k ∧ k ≠ k₀ := fun k hk => by
      simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine ⟨hedge_ll k hk.1 hk.2.1 hk.2.2.1
        (fun h => hk.2.2.2.1 (Fin.ext (by
          have : (k.1 + 1) % 9 = 0 := congrArg Fin.val h; have := k.2; change k.1 = 8; omega)))
        (fun h => hk.2.2.2.2.1 (by rw [← h, add_sub_cancel_right]))
        (fun h => hk.2.2.2.2.2 (by rw [← h, add_sub_cancel_right])),
        fun h => by
          subst h; rcases hk₀.1 with rfl | rfl | rfl
          exacts [hk.1 rfl, hk.2.1 rfl, hk.2.2.1 rfl]⟩
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show bad.card < (Finset.univ : Finset (Fin 9)).card by simp; omega)
    obtain ⟨k₂, _, hk₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (insert k₁ bad).card < (Finset.univ : Finset (Fin 9)).card by
        have := Finset.card_insert_le k₁ bad; simp; omega)
    rw [Finset.mem_insert, not_or] at hk₂
    rcases hk₂ with ⟨hk21, hk2b⟩
    have hl1 := hll_of k₁ hk₁; have hl2 := hll_of k₂ hk2b
    let R6 : Finset (Fin 9) := ((Finset.univ.erase k₀).erase k₁).erase k₂
    have hm1 : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hl1.2, Finset.mem_univ _⟩
    have hm2 : k₂ ∈ (Finset.univ.erase k₀).erase k₁ :=
      Finset.mem_erase.mpr ⟨hk21, Finset.mem_erase.mpr ⟨hl2.2, Finset.mem_univ _⟩⟩
    have hR6c : R6.card = 6 := by
      rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hR6 : (6 : ℝ) * (5291 / 10000) ≤ ∑ k ∈ R6, e k := by
      have : (R6.card : ℝ) * (5291 / 10000) ≤ ∑ k ∈ R6, e k := by
        simpa using Finset.sum_le_sum fun k _ => hedge_any k
      rwa [hR6c, Nat.cast_ofNat] at this
    have htot : e k₀ + (e k₁ + (e k₂ + ∑ k ∈ R6, e k)) = 2 * Real.pi := by
      rw [Finset.add_sum_erase _ _ hm2, Finset.add_sum_erase _ _ hm1,
        Finset.add_sum_erase _ _ (Finset.mem_univ _), nSum9, hc.2.2.2.1]
    linarith only [hss, hl1.1, hl2.1, hR6, htot, pi_lt6]
  exact no9_2ce hc hnonadj.1 hnonadj.2.1 hnonadj.2.2 hsm_all hsm_mem hlg_ne hedge_ll

private lemma no9_3a {y : Fin 9 → Space 2}
    (hmono : Monotone fun i : Fin 9 => ‖y i‖)
    (hy_hi : ∀ i, ‖y i‖ ≤ rs9)
    (hdist : ∀ i j, i ≠ j → 1 ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ 31863 / 12500)
    (h1_lo : 18 / 25 ≤ ‖y 1‖) : False := by
  let v : Fin 8 → Space 2 := fun j => y j.succ
  have hv_lo : ∀ j : Fin 8, 18 / 25 ≤ ‖v j‖ :=
    fun j => le_trans h1_lo (hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)))
  have hv_nz : ∀ j : Fin 8, v j ≠ 0 := fun j => norm_pos_iff.mp (by linarith [hv_lo j])
  obtain ⟨σ, e, _, hsum, hedge, hang⟩ := cyclic_polar_order (by omega : 2 ≤ 8) v hv_nz
  let u : Fin 8 → Space 2 := v ∘ σ
  have hdist_u : ∀ a b : Fin 8, a ≠ b → 1 ≤ ‖u a - u b‖ ∧ ‖u a - u b‖ ≤ 31863 / 12500 :=
    fun a b hab => hdist _ _ (Fin.succ_injective 8 |>.ne (σ.injective.ne hab))
  have he_lb : ∀ k : Fin 8, 3747 / 5000 ≤ e k := fun k => by
    let k' : Fin 8 := ⟨(k.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩
    have hne : k ≠ k' := fun h => by have : k.1 = (k.1 + 1) % 8 := congrArg Fin.val h; omega
    have hp := vApb (th := 3747 / 5000) (hv_lo (σ k)) (hy_hi _) (hv_lo (σ k'))
      (hy_hi _) (hdist_u k k' hne).1
      (by norm_num [pbQ, cLb]; norm_num [cL6, cL6s]; norm_num [pbC])
    rw [hang k k' hne] at hp
    exact le_trans hp (by rw [hedge k]; exact min_le_left _ _)
  have hopp : ∀ k : Fin 8,
      max ‖u k‖ (11829 / 10000) + max ‖u (k + 4)‖ (11829 / 10000) ≤ 25557 / 10000 := by
    intro k
    have hne : k ≠ k + 4 := fun h => by have : k.1 = (k.1 + 4) % 8 := congrArg Fin.val h; omega
    have hf8 : (0 : Fin 8) + 4 = 4 ∧ (1 : Fin 8) + 4 = 5 ∧ (2 : Fin 8) + 4 = 6 ∧
        (3 : Fin 8) + 4 = 7 ∧ (4 : Fin 8) + 4 = 0 ∧ (5 : Fin 8) + 4 = 1 ∧
        (6 : Fin 8) + 4 = 2 ∧ (7 : Fin 8) + 4 = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hv8 : (0 : Fin 8).1 = 0 ∧ (1 : Fin 8).1 = 1 ∧ (2 : Fin 8).1 = 2 ∧ (3 : Fin 8).1 = 3 ∧
        (4 : Fin 8).1 = 4 ∧ (5 : Fin 8).1 = 5 ∧ (6 : Fin 8).1 = 6 ∧ (7 : Fin 8).1 = 7 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have harc1 : (392699 / 125000 - 17999 / 125000 : ℝ) ≤ cArc e k (k + 4) := by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hf8, cArc,
        Fin.sum_univ_eight, hv8] <;> norm_num <;>
        linarith [he_lb 0, he_lb 1, he_lb 2, he_lb 3, he_lb 4, he_lb 5, he_lb 6, he_lb 7]
    have harc2 : (392699 / 125000 - 17999 / 125000 : ℝ) ≤ cArc e (k + 4) k := by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hf8, cArc,
        Fin.sum_univ_eight, hv8] <;> norm_num <;>
        linarith [he_lb 0, he_lb 1, he_lb 2, he_lb 3, he_lb 4, he_lb 5, he_lb 6, he_lb 7]
    have hang_k : (392699 / 125000 - 17999 / 125000 : ℝ) ≤ vAng (u k) (u (k + 4)) := by
      dsimp only [u, Function.comp_apply]; rw [hang k (k + 4) hne]; exact le_min harc1 harc2
    have hrs := nRsm (s := 25557 / 10000) (hv_nz (σ k)) (hv_nz (σ (k + 4)))
      (hdist_u k (k + 4) hne).2 hang_k (by norm_num [rsQ, cL6, cL6s])
    exact (max_cap_add_le (hy_hi _) (hy_hi _) hrs).trans (by norm_num [rs9])
  have he_lin : ∀ k : Fin 8,
      (3363 / 2000 : ℝ) - (7 / 20) *
        (max ‖u k‖ (11829 / 10000) + max ‖u (k + 1)‖ (11829 / 10000)) ≤ e k := fun k => by
    let k' : Fin 8 := ⟨(k.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩
    have hk' : k + 1 = k' := Fin.ext rfl
    have hne : k ≠ k + 1 := fun h => by have : k.1 = (k.1 + 1) % 8 := congrArg Fin.val h; omega
    have hl := vA_lin (Or.inl ⟨rfl, rfl⟩) (hv_lo (σ k)) (hy_hi _)
      (hv_lo (σ (k + 1))) (hy_hi _) (hdist_u k (k + 1) hne).1
    rw [hang k (k + 1) hne, hk', ← hedge k] at hl
    exact le_trans hl (min_le_left _ _)
  rw [Fin.sum_univ_eight] at hsum
  have hl0 := he_lin 0; have hl1 := he_lin 1; have hl2 := he_lin 2; have hl3 := he_lin 3
  have hl4 := he_lin 4; have hl5 := he_lin 5; have hl6 := he_lin 6; have hl7 := he_lin 7
  have ho0 := hopp 0; have ho1 := hopp 1; have ho2 := hopp 2; have ho3 := hopp 3
  change _ ≤ _ at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 ho0 ho1 ho2 ho3
  have h8s : (0 : Fin 8) + 1 = 1 ∧ (1 : Fin 8) + 1 = 2 ∧ (2 : Fin 8) + 1 = 3 ∧
      (3 : Fin 8) + 1 = 4 ∧ (4 : Fin 8) + 1 = 5 ∧ (5 : Fin 8) + 1 = 6 ∧ (6 : Fin 8) + 1 = 7 ∧
      (7 : Fin 8) + 1 = 0 ∧ (0 : Fin 8) + 4 = 4 ∧ (1 : Fin 8) + 4 = 5 ∧ (2 : Fin 8) + 4 = 6 ∧
      (3 : Fin 8) + 4 = 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [h8s] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 ho0 ho1 ho2 ho3
  linarith only [hsum, pi_lt6, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, ho0, ho1, ho2, ho3]

private lemma no9_3c {y : Fin 9 → Space 2}
    (hmono : Monotone fun i : Fin 9 => ‖y i‖)
    (hy : ∀ i, y i ≠ 0 ∧ ‖y i‖ ≤ rs9)
    (hdist : ∀ i j, i ≠ j → 1 ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ 31863 / 12500)
    (h0_lo : 7 / 25 ≤ ‖y 0‖) (h0_hi : ‖y 0‖ ≤ 91 / 200)
    (h1_lo : 109 / 200 ≤ ‖y 1‖) (h2_hi : ‖y 2‖ ≤ 18 / 25) : False := by
  obtain ⟨τ₀, e₀, hτ0, hc₀⟩ := nCfgV hy hdist 0
  have h3_lo : 18 / 25 ≤ ‖y 3‖ := by
    by_contra h3; push Not at h3
    let S : Finset (Fin 9) := {τ₀.symm 1, τ₀.symm 2, τ₀.symm 3}
    have h0nS : (0 : Fin 9) ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;>
        have := (congrArg τ₀ h).symm.trans hτ0 <;> simp at this
    have hc3 : S.card = 3 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [τ₀.symm.injective.eq_iff]),
        Finset.card_pair (τ₀.symm.injective.ne (by simp))]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rcases Finset.exists_min_image S Fin.val ⟨p, hp⟩ with ⟨a, haS, hmina⟩
    have hc2 : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem haS, hc3]
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    rcases Finset.exists_min_image (S.erase a) Fin.val ⟨q, hq⟩ with ⟨b, hbE, hminb⟩
    have hc1 : ((S.erase a).erase b).card = 1 := by rw [Finset.card_erase_of_mem hbE, hc2]
    obtain ⟨c, hcE⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    have hbS := Finset.mem_of_mem_erase hbE
    have hcS' := Finset.mem_of_mem_erase hcE
    have hcS := Finset.mem_of_mem_erase hcS'
    have h0a : 0 < a.1 := by have := Fin.val_ne_of_ne (fun h : a = 0 => h0nS (h ▸ haS)); omega
    have hab : a.1 < b.1 :=
      lt_of_le_of_ne (hmina b hbS) (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hbE).symm)
    have hbc : b.1 < c.1 :=
      lt_of_le_of_ne (hminb c hcS') (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hcE).symm)
    have hrg : ∀ k ∈ S, 109 / 200 ≤ ‖y (τ₀ k)‖ ∧ ‖y (τ₀ k)‖ ≤ 18 / 25 := fun k hk => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> rw [τ₀.apply_symm_apply]
      · exact ⟨h1_lo, le_trans (hmono (by simp : (1 : Fin 9) ≤ 3)) h3.le⟩
      · exact ⟨le_trans h1_lo (hmono (by simp)),
          le_trans (hmono (by simp : (2 : Fin 9) ≤ 3)) h3.le⟩
      · exact ⟨le_trans h1_lo (hmono (by simp)), h3.le⟩
    have hw0 : 7 / 25 ≤ ‖y (τ₀ 0)‖ ∧ ‖y (τ₀ 0)‖ ≤ 91 / 200 := by
      rw [hτ0]; exact ⟨h0_lo, h0_hi⟩
    have ha1 : (1252 / 625 : ℝ) ≤ cArc e₀ 0 a := by
      have hne : (0 : Fin 9) ≠ a := Fin.ne_of_val_ne (by change 0 ≠ a.1; omega)
      exact le_trans (nPA hc₀ 0 a (1252 / 625) hw0.1 hw0.2 (hrg a haS).1 (hrg a haS).2 hne)
        (by rw [hc₀.2.2.2.2 0 a hne]; exact min_le_left _ _)
    have ha2 : (15352 / 10000 : ℝ) ≤ cArc e₀ a b := by
      have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
      exact le_trans (nPA hc₀ a b (15352 / 10000) (hrg a haS).1 (hrg a haS).2
        (hrg b hbS).1 (hrg b hbS).2 hne) (by rw [hc₀.2.2.2.2 a b hne]; exact min_le_left _ _)
    have ha3 : (15352 / 10000 : ℝ) ≤ cArc e₀ b c := by
      have hne : b ≠ c := Fin.ne_of_val_ne (by omega)
      exact le_trans (nPA hc₀ b c (15352 / 10000) (hrg b hbS).1 (hrg b hbS).2
        (hrg c hcS).1 (hrg c hcS).2 hne) (by rw [hc₀.2.2.2.2 b c hne]; exact min_le_left _ _)
    have ha4 : (1252 / 625 : ℝ) ≤ cArc e₀ c 0 := by
      have hne : c ≠ 0 := Fin.ne_of_val_ne (by change c.1 ≠ 0; omega)
      exact le_trans (nPA hc₀ c 0 (1252 / 625) (hrg c hcS).1 (hrg c hcS).2 hw0.1 hw0.2 hne)
        (by rw [hc₀.2.2.2.2 c 0 hne]; exact min_le_left _ _)
    have hpart : cArc e₀ 0 a + cArc e₀ a b + cArc e₀ b c + cArc e₀ c 0 =
        2 * Real.pi := by
      rw [← hc₀.2.2.2.1, ← nSum9]
      simp only [cArc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := k.2; have := c.2
      have h0v : (0 : Fin 9).1 = 0 := rfl
      rw [h0v]; split_ifs <;> first | ring1 | omega
    linarith [pi_lt6]
  obtain ⟨w, e, a, b, h1a, hab, hb8, hsum9, hc, hw0, hwa, hwb, hwL⟩ :
      ∃ (w : Fin 9 → Space 2) (e : Fin 9 → ℝ) (a b : ℕ),
        1 ≤ a ∧ a < b ∧ b ≤ 8 ∧ a + b ≤ 9 ∧ NCf w e ∧
        (7 / 25 ≤ ‖w 0‖ ∧ ‖w 0‖ ≤ 91 / 200) ∧
        (109 / 200 ≤ ‖w (Fin.ofNat 9 a)‖ ∧ ‖w (Fin.ofNat 9 a)‖ ≤ 18 / 25) ∧
        (109 / 200 ≤ ‖w (Fin.ofNat 9 b)‖ ∧ ‖w (Fin.ofNat 9 b)‖ ≤ 18 / 25) ∧
        (∀ k : Fin 9, k.1 ≠ 0 → k.1 ≠ a → k.1 ≠ b → 18 / 25 ≤ ‖w k‖) := by
    let p₁ : Fin 9 := τ₀.symm 1
    let p₂ : Fin 9 := τ₀.symm 2
    have hp10 : p₁.1 ≠ 0 := Fin.val_ne_of_ne fun h : p₁ = 0 => (by simp : (1 : Fin 9) ≠ 0)
      (by have h' := congrArg τ₀ h; rwa [τ₀.apply_symm_apply, hτ0] at h')
    have hp20 : p₂.1 ≠ 0 := Fin.val_ne_of_ne fun h : p₂ = 0 => (by simp : (2 : Fin 9) ≠ 0)
      (by have h' := congrArg τ₀ h; rwa [τ₀.apply_symm_apply, hτ0] at h')
    have hp12 : p₁.1 ≠ p₂.1 := Fin.val_ne_of_ne (τ₀.symm.injective.ne (by simp))
    let a₀ : ℕ := min p₁.1 p₂.1
    let b₀ : ℕ := max p₁.1 p₂.1
    have ha0 : 1 ≤ a₀ := by dsimp only [a₀]; omega
    have hab0 : a₀ < b₀ := by dsimp only [a₀, b₀]; omega
    have hb0 : b₀ ≤ 8 := by dsimp only [b₀]; have := p₁.2; have := p₂.2; omega
    have hmem : ∀ m : ℕ, m = a₀ ∨ m = b₀ →
        109 / 200 ≤ ‖y (τ₀ (Fin.ofNat 9 m))‖ ∧ ‖y (τ₀ (Fin.ofNat 9 m))‖ ≤ 18 / 25 := by
      intro m hm
      have hmp : Fin.ofNat 9 m = p₁ ∨ Fin.ofNat 9 m = p₂ := by
        have : m = p₁.1 ∨ m = p₂.1 := by dsimp only [a₀, b₀] at hm; omega
        rcases this with h | h
        · exact Or.inl (Fin.ext (by change m % 9 = p₁.1; have := p₁.2; omega))
        · exact Or.inr (Fin.ext (by change m % 9 = p₂.1; have := p₂.2; omega))
      rcases hmp with h | h <;> rw [h]
      · dsimp only [p₁]; rw [τ₀.apply_symm_apply]
        exact ⟨h1_lo, le_trans (hmono (by simp : (1 : Fin 9) ≤ 2)) h2_hi⟩
      · dsimp only [p₂]; rw [τ₀.apply_symm_apply]
        exact ⟨le_trans h1_lo (hmono (by simp : (1 : Fin 9) ≤ 2)), h2_hi⟩
    have hrest : ∀ k : Fin 9, k.1 ≠ 0 → k.1 ≠ a₀ → k.1 ≠ b₀ →
        18 / 25 ≤ ‖y (τ₀ k)‖ := fun k hk0 hka hkb => by
      have hne0 : τ₀ k ≠ 0 := fun h => hk0 (congrArg Fin.val (τ₀.injective (h.trans hτ0.symm)))
      have hne1 : τ₀ k ≠ 1 := fun h => by
        have : k = p₁ := by dsimp only [p₁]; rw [← h, τ₀.symm_apply_apply]
        have : k.1 = p₁.1 := congrArg Fin.val this; dsimp only [a₀, b₀] at hka hkb; omega
      have hne2 : τ₀ k ≠ 2 := fun h => by
        have : k = p₂ := by dsimp only [p₂]; rw [← h, τ₀.symm_apply_apply]
        have : k.1 = p₂.1 := congrArg Fin.val this; dsimp only [a₀, b₀] at hka hkb; omega
      have h3k : (3 : Fin 9) ≤ τ₀ k := by
        have := Fin.val_ne_of_ne hne0; have := Fin.val_ne_of_ne hne1
        have := Fin.val_ne_of_ne hne2; change 3 ≤ (τ₀ k).1; omega
      exact le_trans h3_lo (hmono h3k)
    by_cases hs : a₀ + b₀ ≤ 9
    · exact ⟨y ∘ τ₀, e₀, a₀, b₀, ha0, hab0, hb0, hs, hc₀,
        by dsimp only [Function.comp_apply]; rw [hτ0]; exact ⟨h0_lo, h0_hi⟩,
        hmem a₀ (Or.inl rfl), hmem b₀ (Or.inr rfl), hrest⟩
    · obtain ⟨e', hc'⟩ := nCfgR hc₀
      refine ⟨(y ∘ τ₀) ∘ rP9, e', 9 - b₀, 9 - a₀, by omega, by omega, by omega, by omega,
        hc', by change 7 / 25 ≤ ‖y (τ₀ 0)‖ ∧ ‖y (τ₀ 0)‖ ≤ 91 / 200
                rw [hτ0]; exact ⟨h0_lo, h0_hi⟩, ?_, ?_, ?_⟩
      · have : rP9 (Fin.ofNat 9 (9 - b₀)) = Fin.ofNat 9 b₀ :=
          Fin.ext (by change (9 - (9 - b₀) % 9) % 9 = b₀ % 9; omega)
        dsimp only [Function.comp_apply]; rw [this]; exact hmem b₀ (Or.inr rfl)
      · have : rP9 (Fin.ofNat 9 (9 - a₀)) = Fin.ofNat 9 a₀ :=
          Fin.ext (by change (9 - (9 - a₀) % 9) % 9 = a₀ % 9; omega)
        dsimp only [Function.comp_apply]; rw [this]; exact hmem a₀ (Or.inl rfl)
      · intro k hk0 hka hkb
        have := k.2
        have hrk : (rP9 k).1 = 9 - k.1 := by change (9 - k.1) % 9 = 9 - k.1; omega
        exact hrest (rP9 k) (by omega) (by omega) (by omega)
  have hpe_ll (k : Fin 9) (n1 : k.1 ≠ 0 := by norm_num [f9v])
      (n2 : k.1 ≠ a := by norm_num [f9v]) (n3 : k.1 ≠ b := by norm_num [f9v])
      (m1 : (k + 1).1 ≠ 0 := by norm_num [f9s, f9v]) (m2 : (k + 1).1 ≠ a := by norm_num [f9s, f9v])
      (m3 : (k + 1).1 ≠ b := by norm_num [f9s, f9v]) : 3747 / 5000 ≤ e k :=
    nPE hc k (3747 / 5000) (hwL k n1 n2 n3) (hc.1 k).2 (hwL _ m1 m2 m3) (hc.1 _).2
  have hL (k : Fin 9) (n1 : k.1 ≠ 0 := by norm_num [f9v]) (n2 : k.1 ≠ a := by norm_num [f9v])
      (n3 : k.1 ≠ b := by norm_num [f9v]) : 18 / 25 ≤ ‖w k‖ := hwL k n1 n2 n3
  have hS : ∀ k : Fin 9, k.1 = a ∨ k.1 = b →
      109 / 200 ≤ ‖w k‖ ∧ ‖w k‖ ≤ 18 / 25 := by
    rintro k (h | h)
    · have : k = Fin.ofNat 9 a := Fin.ext (by change k.1 = a % 9; omega)
      rwa [this]
    · have : k = Fin.ofNat 9 b := Fin.ext (by change k.1 = b % 9; omega)
      rwa [this]
  have hSL : ∀ k : Fin 9, (k.1 = a ∨ k.1 = b) →
      (k + 1).1 ≠ 0 → (k + 1).1 ≠ a → (k + 1).1 ≠ b → 6743 / 10000 ≤ e k :=
    fun k hs m1 m2 m3 =>
      nPE hc k (6743 / 10000) (hS k hs).1 (hS k hs).2 (hL _ m1 m2 m3) (hc.1 _).2
  have hLS : ∀ k : Fin 9, k.1 ≠ 0 → k.1 ≠ a → k.1 ≠ b →
      ((k + 1).1 = a ∨ (k + 1).1 = b) → 6743 / 10000 ≤ e k :=
    fun k n1 n2 n3 hs =>
      nPE hc k (6743 / 10000) (hL k n1 n2 n3) (hc.1 k).2 (hS _ hs).1 (hS _ hs).2
  have hSS : ∀ k : Fin 9, (k.1 = a ∨ k.1 = b) → ((k + 1).1 = a ∨ (k + 1).1 = b) →
      15352 / 10000 ≤ e k := fun k h1 h2 =>
    nPE hc k (15352 / 10000) (hS k h1).1 (hS k h1).2 (hS _ h2).1 (hS _ h2).2
  have ha4 : a ≤ 4 := by omega
  have hSL' (k : Fin 9) (hs : k.1 = a ∨ k.1 = b := by norm_num [f9v])
      (m1 : (k + 1).1 ≠ 0 := by norm_num [f9s, f9v]) (m2 : (k + 1).1 ≠ a := by norm_num [f9s, f9v])
      (m3 : (k + 1).1 ≠ b := by norm_num [f9s, f9v]) : 6743 / 10000 ≤ e k := hSL k hs m1 m2 m3
  have hLS' (k : Fin 9) (n1 : k.1 ≠ 0 := by norm_num [f9v]) (n2 : k.1 ≠ a := by norm_num [f9v])
      (n3 : k.1 ≠ b := by norm_num [f9v])
      (hs : (k + 1).1 = a ∨ (k + 1).1 = b := by norm_num [f9s, f9v]) : 6743 / 10000 ≤ e k :=
    hLS k n1 n2 n3 hs
  have hSS' (k : Fin 9) (h1 : k.1 = a ∨ k.1 = b := by norm_num [f9v])
      (h2 : (k + 1).1 = a ∨ (k + 1).1 = b := by norm_num [f9s, f9v]) : 15352 / 10000 ≤ e k :=
    hSS k h1 h2
  have h0a_arc (m : ℕ) (hm1 : 1 ≤ m := by omega) (hm8 : m ≤ 8 := by omega)
      (heq : m = a := by omega) : (1252 / 625 : ℝ) ≤ nArc e 0 m :=
    nAS hc 0 m (by
      rw [zero_add, heq]; exact nPA hc 0 (Fin.ofNat 9 a) (1252 / 625) hw0.1 hw0.2 hwa.1 hwa.2
        (Fin.ne_of_val_ne (by change 0 ≠ a % 9; omega))) (by omega) hm1 hm8
  have hb0_arc (m : ℕ) (hm1 : 1 ≤ m := by omega) (hm8 : m ≤ 8 := by omega)
      (heq : m = b := by omega) : (1252 / 625 : ℝ) ≤ nArc e m (9 - m) := by
    have h9 : Fin.ofNat 9 (m + (9 - m)) = (0 : Fin 9) :=
      Fin.ext (by change (m + (9 - m)) % 9 = 0; omega)
    exact nAS' hc m (9 - m) (by
      rw [h9, heq]; exact nPA hc 0 (Fin.ofNat 9 b) (1252 / 625) hw0.1 hw0.2 hwb.1 hwb.2
        (Fin.ne_of_val_ne (by change 0 ≠ b % 9; omega))) (by omega) (by omega) (by omega)
  have h0a1 (heq : 1 = a := by omega) : 1252 / 625 ≤ e 0 := by
    have h := h0a_arc 1; norm_num [nArc, f9c] at h; exact h
  have hb08 (heq : 8 = b := by omega) : 1252 / 625 ≤ e 8 := by
    have h := hb0_arc 8; norm_num [nArc, f9c] at h; exact h
  have h80_ll (h1a' : 1 ≠ a := by omega) (h1b' : 1 ≠ b := by omega)
      (h8a' : 8 ≠ a := by omega) (h8b' : 8 ≠ b := by omega) : 3747 / 5000 ≤ e 8 + e 0 := by
    have h := nAS' hc 8 2 (nPA hc 1 8 (3747 / 5000)
      (hwL 1 (by norm_num [f9v]) h1a' h1b') (hc.1 1).2
      (hwL 8 (by norm_num [f9v]) h8a' h8b') (hc.1 8).2)
    norm_num [nArc, f9c] at h; linarith only [h]
  have hs9 := hc.2.2.2.1; have hn9 := hc.2.2.1
  have hba : b ≤ 9 - a := by omega
  interval_cases a <;> norm_num at hba <;> interval_cases b
  · linarith [hs9, pi_lt6, h0a1, hSS' 1, hSL' 2, hpe_ll 3, hpe_ll 4,
      hpe_ll 5, hpe_ll 6, hpe_ll 7, hn9 8]
  · linarith [hs9, pi_lt6, h0a1, hSL' 1, hLS' 2, hSL' 3, hpe_ll 4, hpe_ll 5, hpe_ll 6,
      hpe_ll 7, hn9 8]
  · linarith [hs9, pi_lt6, h0a1, hSL' 1, hpe_ll 2, hLS' 3, hSL' 4, hpe_ll 5, hpe_ll 6,
      hpe_ll 7, hn9 8]
  · linarith [hs9, pi_lt6, h0a1, hSL' 1, hpe_ll 2, hpe_ll 3, hLS' 4, hSL' 5, hpe_ll 6,
      hpe_ll 7, hn9 8]
  · have c6 := hb0_arc 6; norm_num [nArc, f9c] at c6
    linarith [hs9, pi_lt6, h0a1, hSL' 1, hpe_ll 2, hpe_ll 3, hpe_ll 4, hLS' 5, c6]
  · have c7 := hb0_arc 7; norm_num [nArc, f9c] at c7
    linarith [hs9, pi_lt6, h0a1, hSL' 1, hpe_ll 2, hpe_ll 3, hpe_ll 4, hpe_ll 5, hn9 6, c7]
  · linarith [hs9, pi_lt6, h0a1, hSL' 1, hpe_ll 2, hpe_ll 3, hpe_ll 4, hn9 5, hn9 6, hn9 7,
      hb08]
  · have c0 := h0a_arc 2; norm_num [nArc, f9c] at c0
    linarith [hs9, pi_lt6, c0, hSS' 2, hSL' 3, hpe_ll 4, hpe_ll 5, hpe_ll 6,
      hpe_ll 7, hn9 8]
  · have c0 := h0a_arc 2; have c2 := nAS hc 2 2
      (nPA hc 2 4 (15352 / 10000) hwa.1 hwa.2 hwb.1 hwb.2)
    norm_num [nArc, f9c] at c0 c2
    linarith [hs9, pi_lt6, c0, c2, hSL' 4, hpe_ll 5, hpe_ll 6, hpe_ll 7, hn9 8]
  · exact c3c_25 hc hw0.1 hw0.2 hwa.1 hwa.2 (hL 3) (hL 4) hwb.1 hwb.2 (hL 6) (hL 7) (hL 8)
  · have c0 := h0a_arc 2; have c6 := hb0_arc 6; norm_num [nArc, f9c] at c0 c6
    linarith [hs9, pi_lt6, c0, hSL' 2, hpe_ll 3, hpe_ll 4, hLS' 5, c6]
  · have c0 := h0a_arc 2; have c7 := hb0_arc 7; norm_num [nArc, f9c] at c0 c7
    linarith [hs9, pi_lt6, c0, hSL' 2, hpe_ll 3, hpe_ll 4, hpe_ll 5, hLS' 6, c7]
  · linarith [hs9, pi_lt6, h80_ll, hpe_ll 1, hLS' 2, hSS' 3, hSL' 4,
      hpe_ll 5, hpe_ll 6, hpe_ll 7]
  · exact c3c_35 hc hw0.1 hw0.2 (hL 1) (hL 2) hwa.1 hwa.2 (hL 4) hwb.1 hwb.2 (hL 6) (hL 7) (hL
      8)
  · exact c3c_36 hc hw0.1 hw0.2 (hL 1) (hL 2) hwa.1 hwa.2 (hL 4) (hL 5) hwb.1 hwb.2 (hL 7) (hL
      8)
  · linarith [hs9, pi_lt6, h80_ll, hpe_ll 1, hpe_ll 2, hLS' 3, hSS' 4,
      hSL' 5, hpe_ll 6, hpe_ll 7]

private lemma no9Ctr (x : Fin 9 → Space 2)
    (hrad : ∀ i, ‖x i‖ ≤ rs9)
    (hdist : ∀ i j, i ≠ j → 1 ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 31863 / 12500) : False := by
  obtain ⟨π, hmono⟩ := fin_sort_perm (fun i : Fin 9 => ‖x i‖)
  let y : Fin 9 → Space 2 := x ∘ π
  have hy_hi : ∀ i, ‖y i‖ ≤ rs9 := fun i => hrad (π i)
  have hy_d : ∀ i j, i ≠ j → 1 ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ 31863 / 12500 :=
    fun i j hij => hdist (π i) (π j) (π.injective.ne hij)
  have hmono' : Monotone fun i : Fin 9 => ‖y i‖ := hmono
  have hsum01 : 1 ≤ ‖y 0‖ + ‖y 1‖ :=
    le_trans (hy_d 0 1 (by simp)).1 (le_trans (norm_sub_le _ _) (by linarith))
  by_cases hc1 : 57 / 100 ≤ ‖y 0‖
  · have hy_lo : ∀ i, 57 / 100 ≤ ‖y i‖ := fun i => le_trans hc1 (hmono' (Fin.zero_le i))
    have hy : ∀ i, y i ≠ 0 ∧ ‖y i‖ ≤ rs9 :=
      fun i => ⟨norm_pos_iff.mp (by linarith [hy_lo i]), hy_hi i⟩
    obtain ⟨τ, e, _, hc⟩ := nCfgV hy hy_d 0
    have he : ∀ k : Fin 9, 7001 / 10000 ≤ e k := fun k =>
      nPE hc k (7001 / 10000) (hy_lo (τ k)) (hc.1 k).2 (hy_lo (τ (k + 1))) (hc.1 (k + 1)).2
    linarith only [hc.2.2.2.1, pi_lt6, he 0, he 1, he 2, he 3, he 4, he 5, he 6, he 7, he 8]
  · push Not at hc1
    by_cases hc2 : 91 / 200 ≤ ‖y 0‖
    · have hy : ∀ i, y i ≠ 0 ∧ ‖y i‖ ≤ rs9 := fun i =>
        ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
          (le_trans hc2 (hmono' (Fin.zero_le i)))), hy_hi i⟩
      by_cases hc2a : 13 / 20 ≤ ‖y 1‖
      · obtain ⟨τ, e, hτ0, hc⟩ := nCfgV hy hy_d 0
        have hl : ∀ k : Fin 9, k ≠ 0 → 13 / 20 ≤ ‖y (τ k)‖ := fun k hk => by
          have : (1 : Fin 9) ≤ τ k := by
            have := Fin.val_ne_of_ne (fun h => hk (τ.injective (h.trans hτ0.symm)))
            change 1 ≤ (τ k).1; omega
          exact le_trans hc2a (hmono' this)
        have h0 : 91 / 200 ≤ ‖y (τ 0)‖ ∧ ‖y (τ 0)‖ ≤ 57 / 100 := by
          rw [hτ0]; exact ⟨hc2, hc1.le⟩
        have e0 := nPE hc 0 (5291 / 10000) h0.1 h0.2 (hl 1 (by simp)) (hc.1 1).2
        have e8 := nPE hc 8 (5291 / 10000) (hl 8 (by simp)) (hc.1 8).2 h0.1 h0.2
        have em : ∀ k : Fin 9, k ≠ 0 → k + 1 ≠ 0 → 3747 / 5000 ≤ e k := fun k h1 h2 =>
          nPE hc k (3747 / 5000) (hl k h1) (hc.1 k).2 (hl (k + 1) h2) (hc.1 (k + 1)).2
        linarith only [hc.2.2.2.1, pi_lt6, e0, e8,
          em 1 (by simp) (by simp), em 2 (by simp) (by simp),
          em 3 (by simp) (by simp), em 4 (by simp) (by simp),
          em 5 (by simp) (by simp), em 6 (by simp) (by simp),
          em 7 (by simp) (by simp)]
      · push Not at hc2a
        by_cases hc2b : 13 / 20 ≤ ‖y 2‖
        · obtain ⟨τ, e, m, hm1, hm4, hτ0, hτm, hc⟩ :=
            nCfg2 hy hy_d (by simp : (0 : Fin 9) ≠ 1)
          let w : Fin 9 → Space 2 := y ∘ τ
          have hc : NCf w e := hc
          have hl : ∀ k : Fin 9, k ≠ 0 → k ≠ m → 13 / 20 ≤ ‖w k‖ := fun k h0 hm => by
            have hn0 := Fin.val_ne_of_ne (fun h => h0 (τ.injective (h.trans hτ0.symm)))
            have hn1 := Fin.val_ne_of_ne (fun h => hm (τ.injective (h.trans hτm.symm)))
            exact le_trans hc2b (hmono' (show (2 : Fin 9) ≤ τ k by change 2 ≤ (τ k).1; omega))
          have hw0 : 91 / 200 ≤ ‖w 0‖ ∧ ‖w 0‖ ≤ 57 / 100 := by
            dsimp only [w, Function.comp_apply]; rw [hτ0]; exact ⟨hc2, hc1.le⟩
          have hwm : ‖w 0‖ ≤ ‖w m‖ ∧ ‖w m‖ ≤ 13 / 20 := by
            dsimp only [w, Function.comp_apply]; rw [hτ0, hτm]; exact ⟨hmono' (by simp), hc2a.le⟩
          have hsum_wm : 1 ≤ ‖w 0‖ + ‖w m‖ := by
            dsimp only [w, Function.comp_apply]; rw [hτ0, hτm]; exact hsum01
          fin_cases m
          · dsimp only at hm1; omega
          · have e0 := nPE hc 0 (9593 / 5000) hw0.1 hw0.2
              (le_trans hw0.1 hwm.1) hwm.2
            have e1 := nPE hc 1 (5291 / 10000) (le_trans hw0.1 hwm.1) hwm.2
              (hl 2 (by simp) (by simp)) (hc.1 2).2
            have e8 := nPE hc 8 (5291 / 10000) (hl 8 (by simp) (by simp))
              (hc.1 8).2 hw0.1 hw0.2
            have em (k : Fin 9) (a : k ≠ 0 := by simp) (b : k ≠ 1 := by simp)
                (c : k + 1 ≠ 0 := by simp) (d : k + 1 ≠ 1 := by simp) : 3747 / 5000 ≤ e k :=
              nPE hc k (3747 / 5000) (hl k a b) (hc.1 k).2 (hl (k + 1) c d) (hc.1 (k + 1)).2
            linarith only [hc.2.2.2.1, pi_lt6, e0, e1, e8,
              em 2,
              em 3,
              em 4,
              em 5,
              em 6,
              em 7]
          · have e01 := nAS hc 0 2 (nPA hc 0 2 (9593 / 5000) hw0.1 hw0.2
              (le_trans hw0.1 hwm.1) hwm.2)
            norm_num [nArc, f9c] at e01
            have e2 := nPE hc 2 (5291 / 10000) (le_trans hw0.1 hwm.1) hwm.2
              (hl 3 (by simp) (by simp)) (hc.1 3).2
            have e8 := nPE hc 8 (5291 / 10000) (hl 8 (by simp) (by simp))
              (hc.1 8).2 hw0.1 hw0.2
            have em (k : Fin 9) (a : k ≠ 0 := by simp) (b : k ≠ 2 := by simp)
                (c : k + 1 ≠ 0 := by simp) (d : k + 1 ≠ 2 := by simp) : 3747 / 5000 ≤ e k :=
              nPE hc k (3747 / 5000) (hl k a b) (hc.1 k).2 (hl (k + 1) c d) (hc.1 (k + 1)).2
            linarith only [hc.2.2.2.1, pi_lt6, e01, e2, e8,
              em 3,
              em 4,
              em 5,
              em 6,
              em 7]
          · change ‖w 0‖ ≤ ‖w 3‖ ∧ ‖w 3‖ ≤ 13 / 20 at hwm
            change 1 ≤ ‖w 0‖ + ‖w 3‖ at hsum_wm
            by_cases hb : ‖w 3‖ ≤ 221 / 400
            · by_cases ha : ‖w 0‖ ≤ 5037 / 10000
              · exact c2b_0_s2 hc hw0.1 ha (by linarith) hb hl
              · exact c2b_1_s2 hc (le_of_not_ge ha) (by linarith [hwm.1])
                  (by linarith [hwm.1]) hb hl
            · exact c2b_2_s2 hc hw0.1 hw0.2 (le_of_not_ge hb) hwm.2 hl
          · change ‖w 0‖ ≤ ‖w 4‖ ∧ ‖w 4‖ ≤ 13 / 20 at hwm
            change 1 ≤ ‖w 0‖ + ‖w 4‖ at hsum_wm
            by_cases hb : ‖w 4‖ ≤ 221 / 400
            · by_cases ha : ‖w 0‖ ≤ 5037 / 10000
              · exact c2b_0_s3 hc hw0.1 ha (by linarith) hb hl
              · exact c2b_1_s3 hc (le_of_not_ge ha) (by linarith [hwm.1])
                  (by linarith [hwm.1]) hb hl
            · exact c2b_2_s3 hc hw0.1 hw0.2 (le_of_not_ge hb) hwm.2 hl
          all_goals dsimp only at hm4; omega
        · exact no9_2c hmono' hy hy_d hc2 (lt_of_not_ge hc2b)
    · push Not at hc2
      by_cases hc3a : 18 / 25 ≤ ‖y 1‖
      · exact no9_3a hmono' hy_hi hy_d hc3a
      · push Not at hc3a
        have h0_lo : 7 / 25 ≤ ‖y 0‖ := by linarith
        have h1_lo : 109 / 200 ≤ ‖y 1‖ := by linarith
        have hy : ∀ i, y i ≠ 0 ∧ ‖y i‖ ≤ rs9 := fun i =>
          ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
            (le_trans h0_lo (hmono' (Fin.zero_le i)))), hy_hi i⟩
        by_cases hc3b : 18 / 25 ≤ ‖y 2‖
        · obtain ⟨τ, e, m, hm1, hm4, hτ0, hτm, hc⟩ :=
            nCfg2 hy hy_d (by simp : (0 : Fin 9) ≠ 1)
          let w : Fin 9 → Space 2 := y ∘ τ
          have hc : NCf w e := hc
          have hl : ∀ k : Fin 9, k ≠ 0 → k ≠ m → 18 / 25 ≤ ‖w k‖ := fun k h0 hm => by
            have hn0 := Fin.val_ne_of_ne (fun h => h0 (τ.injective (h.trans hτ0.symm)))
            have hn1 := Fin.val_ne_of_ne (fun h => hm (τ.injective (h.trans hτm.symm)))
            exact le_trans hc3b (hmono' (show (2 : Fin 9) ≤ τ k by change 2 ≤ (τ k).1; omega))
          have hw0 : 7 / 25 ≤ ‖w 0‖ ∧ ‖w 0‖ ≤ 91 / 200 := by
            dsimp only [w, Function.comp_apply]; rw [hτ0]; exact ⟨h0_lo, hc2.le⟩
          have hwm : 109 / 200 ≤ ‖w m‖ ∧ ‖w m‖ ≤ 18 / 25 := by
            dsimp only [w, Function.comp_apply]; rw [hτm]; exact ⟨h1_lo, hc3a.le⟩
          have hsum_wm : 1 ≤ ‖w 0‖ + ‖w m‖ := by
            dsimp only [w, Function.comp_apply]; rw [hτ0, hτm]; exact hsum01
          fin_cases m
          · dsimp only at hm1; omega
          · have e0 := nPE hc 0 (1252 / 625) hw0.1 hw0.2 hwm.1 hwm.2
            have e1 := nPE hc 1 (6743 / 10000) hwm.1 hwm.2
              (hl 2 (by simp) (by simp)) (hc.1 2).2
            have em (k : Fin 9) (a : k ≠ 0 := by simp) (b : k ≠ 1 := by simp)
                (c : k + 1 ≠ 0 := by simp) (d : k + 1 ≠ 1 := by simp) : 3747 / 5000 ≤ e k :=
              nPE hc k (3747 / 5000) (hl k a b) (hc.1 k).2 (hl (k + 1) c d) (hc.1 (k + 1)).2
            linarith only [hc.2.2.2.1, pi_lt6, e0, e1, hc.2.2.1 8,
              em 2,
              em 3,
              em 4,
              em 5,
              em 6,
              em 7]
          · have e01 := nAS hc 0 2
              (nPA hc 0 2 (1252 / 625) hw0.1 hw0.2 hwm.1 hwm.2)
            norm_num [nArc, f9c] at e01
            have e2 := nPE hc 2 (6743 / 10000) hwm.1 hwm.2
              (hl 3 (by simp) (by simp)) (hc.1 3).2
            have em (k : Fin 9) (a : k ≠ 0 := by simp) (b : k ≠ 2 := by simp)
                (c : k + 1 ≠ 0 := by simp) (d : k + 1 ≠ 2 := by simp) : 3747 / 5000 ≤ e k :=
              nPE hc k (3747 / 5000) (hl k a b) (hc.1 k).2 (hl (k + 1) c d) (hc.1 (k + 1)).2
            linarith only [hc.2.2.2.1, pi_lt6, e01, e2, hc.2.2.1 8,
              em 3,
              em 4,
              em 5,
              em 6,
              em 7]
          · change 109 / 200 ≤ ‖w 3‖ ∧ ‖w 3‖ ≤ 18 / 25 at hwm
            change 1 ≤ ‖w 0‖ + ‖w 3‖ at hsum_wm
            by_cases hb : ‖w 3‖ ≤ 13 / 20
            · exact c3a_0 hc (by linarith) hw0.2 hwm.1 hb hl
            · exact c3a_1 hc hw0.1 hw0.2 (le_of_not_ge hb) hwm.2 hl
          · change 109 / 200 ≤ ‖w 4‖ ∧ ‖w 4‖ ≤ 18 / 25 at hwm
            change 1 ≤ ‖w 0‖ + ‖w 4‖ at hsum_wm
            by_cases hb1 : ‖w 4‖ ≤ 368 / 625
            · exact c3b_0 hc (by linarith) hw0.2 hwm.1 hb1 hl
            · by_cases hb2 : ‖w 4‖ ≤ 253 / 400
              · by_cases ha1 : ‖w 0‖ ≤ 257 / 625
                · have ha0 : 147 / 400 ≤ ‖w 0‖ := by linarith
                  have hb1' := le_of_not_ge hb1
                  by_cases he1 : e 0 ≤ 3 / 10
                  · exact c3b_1_e0 hc ha0 ha1 hb1' hb2 hl he1
                  · by_cases he2 : e 0 ≤ 14 / 25
                    · exact c3b_1_e1 hc ha0 ha1 hb1' hb2 hl (le_of_not_ge he1) he2
                    · by_cases he3 : e 0 ≤ 37 / 50
                      · exact c3b_1_e2 hc ha0 ha1 hb1' hb2 hl (le_of_not_ge he2) he3
                      · by_cases he4 : e 0 ≤ 21 / 25
                        · exact c3b_1_e3 hc ha0 ha1 hb1' hb2 hl (le_of_not_ge he3) he4
                        · exact c3b_1_e4 hc ha0 ha1 hb1' hb2 hl (le_of_not_ge he4)
                · exact c3b_2 hc (le_of_not_ge ha1) hw0.2 (le_of_not_ge hb1) hb2 hl
              · have hb2' := le_of_not_ge hb2
                by_cases ha2 : 147 / 400 ≤ ‖w 0‖
                · exact c3b_6 hc ha2 hw0.2 hb2' hwm.2 hl
                · have ha2' := le_of_not_ge ha2
                  by_cases hb3 : ‖w 4‖ ≤ 409 / 625
                  · have ha0 : 216 / 625 ≤ ‖w 0‖ := by linarith
                    by_cases he1 : e 0 ≤ 3 / 10
                    · exact c3b_3_e0 hc ha0 ha2' hb2' hb3 hl he1
                    · by_cases he2 : e 0 ≤ 14 / 25
                      · exact c3b_3_e1 hc ha0 ha2' hb2' hb3 hl (le_of_not_ge he1) he2
                      · by_cases he3 : e 0 ≤ 37 / 50
                        · exact c3b_3_e2 hc ha0 ha2' hb2' hb3 hl (le_of_not_ge he2) he3
                        · by_cases he4 : e 0 ≤ 21 / 25
                          · exact c3b_3_e3 hc ha0 ha2' hb2' hb3 hl (le_of_not_ge he3) he4
                          · exact c3b_3_e4 hc ha0 ha2' hb2' hb3 hl (le_of_not_ge he4)
                  · by_cases hb4 : ‖w 4‖ ≤ 3381 / 5000
                    · exact c3b_4 hc (by linarith) ha2' (le_of_not_ge hb3) hb4 hl
                    · exact c3b_5 hc hw0.1 ha2' (le_of_not_ge hb4) hwm.2 hl
          all_goals dsimp only at hm4; omega
        · exact no9_3c hmono' hy hy_d h0_lo hc2.le h1_lo (le_of_not_ge hc3b)

/-- Sharp planar upper bound: at most `8` planar bodies of constant width `1` with pairwise
disjoint interiors can intersect any bounded planar set `F` of diameter at most `1`. -/
theorem planar_interiorDisjoint_le_eight {n : ℕ} (F : Set (Space 2))
    (hbdd : Bornology.IsBounded F) (hdiam : Metric.diam F ≤ 1)
    (Fs : Fin n → Set (Space 2)) (hFs : IsInteriorDisjointTouching 2 n F Fs) :
    n ≤ 8 := by
  by_contra hgt; push Not at hgt
  let G : Fin 9 → Set (Space 2) := fun i => Fs ⟨i.1, by omega⟩
  have hcw : ∀ i : Fin 9, IsConstantWidthOne 2 (G i) := fun i => hFs.1 _
  have hdisj : Pairwise fun i j : Fin 9 => Disjoint (interior (G i)) (interior (G j)) :=
    fun i j hij => hFs.2.1 (Fin.ne_of_val_ne (show i.1 ≠ j.1 from Fin.val_ne_of_ne hij))
  choose p hpG hpF using fun i : Fin 9 => hFs.2.2 ⟨i.1, by omega⟩
  obtain ⟨O, hOF⟩ := jung_enclosing_ball (Set.range p) ⟨p 0, 0, rfl⟩
    (hbdd.subset (Set.range_subset_iff.mpr hpF))
    ((Metric.diam_mono (Set.range_subset_iff.mpr hpF) hbdd).trans hdiam)
  choose c r hr_lo _ hsub hsup using
    fun i : Fin 9 => constantWidthOne_inradius_ge (by omega) (G i) (hcw i)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173205 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_lt : Real.sqrt 3 < (1732051 / 1000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732051 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hj2 : jungRadius 2 = 1 / Real.sqrt 3 := by
    unfold jungRadius; norm_num
  have hr2_pos : 0 < 1 - jungRadius 2 := by
    rw [hj2, sub_pos, div_lt_one hs3_pos]; linarith
  let lam : ℝ := 1 / (2 * (1 - jungRadius 2))
  have hlam_pos : 0 < lam := div_pos zero_lt_one (by linarith)
  have hlam_val : lam = (3 + Real.sqrt 3) / 4 := by
    dsimp only [lam]; rw [hj2]
    have h1 : Real.sqrt 3 - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hs3_pos, h1]
    linarith [hs3_sq]
  have hcp : ∀ i : Fin 9, ‖c i - p i‖ ≤ jungRadius 2 := fun i => by
    have := Metric.mem_closedBall.mp (hsup i (hpG i))
    rw [dist_eq_norm, norm_sub_rev] at this; linarith [hr_lo i]
  have hpO : ∀ i : Fin 9, ‖p i - O‖ ≤ jungRadius 2 := fun i => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hOF ⟨i, rfl⟩
  let x : Fin 9 → Space 2 := fun i => lam • (c i - O)
  refine no9Ctr x (fun i => ?_) (fun i j hij => ⟨?_, ?_⟩)
  · have hcO : ‖c i - O‖ ≤ 2 * jungRadius 2 := by
      have : c i - O = (c i - p i) + (p i - O) := by abel
      rw [this]; linarith [norm_add_le (c i - p i) (p i - O), hcp i, hpO i]
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hprod : lam * (2 * jungRadius 2) = (Real.sqrt 3 + 1) / 2 := by
      rw [hlam_val, hj2]; field_simp [ne_of_gt hs3_pos]; linarith [hs3_sq]
    calc lam * ‖c i - O‖ ≤ lam * (2 * jungRadius 2) := mul_le_mul_of_nonneg_left hcO hlam_pos.le
      _ = (Real.sqrt 3 + 1) / 2 := hprod
      _ ≤ 136603 / 100000 := by linarith
  · have hcc : 2 * (1 - jungRadius 2) ≤ ‖c i - c j‖ := by
      by_contra hlt; push Not at hlt
      let m : Space 2 := (1 / 2 : ℝ) • c i + (1 / 2 : ℝ) • c j
      have hmi : m ∈ interior (G i) := by
        refine interior_maximal (Metric.ball_subset_closedBall.trans (hsub i))
          Metric.isOpen_ball (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, show m - c i = -(1 / 2 : ℝ) • (c i - c j) by
          dsimp only [m]; ext k; simp; ring1,
          norm_smul, Real.norm_eq_abs]; norm_num; linarith [hr_lo i]
      have hmj : m ∈ interior (G j) := by
        refine interior_maximal (Metric.ball_subset_closedBall.trans (hsub j))
          Metric.isOpen_ball (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, show m - c j = (1 / 2 : ℝ) • (c i - c j) by
          dsimp only [m]; ext k; simp; ring1,
          norm_smul, Real.norm_eq_abs]; norm_num; linarith [hr_lo j]
      exact Set.disjoint_left.mp (hdisj hij) hmi hmj
    change 1 ≤ ‖lam • (c i - O) - lam • (c j - O)‖
    rw [← smul_sub, show (c i - O) - (c j - O) = c i - c j by abel,
      norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hmul : lam * (2 * (1 - jungRadius 2)) = 1 :=
      one_div_mul_cancel (by linarith)
    nlinarith
  · have hpp : ‖p i - p j‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hbdd (hpF i) (hpF j)).trans hdiam
    have hcc : ‖c i - c j‖ ≤ 1 + 2 * jungRadius 2 := by
      have : c i - c j = (c i - p i) + (p i - p j) + (p j - c j) := by abel
      rw [this]
      have h1 := norm_add_le ((c i - p i) + (p i - p j)) (p j - c j)
      have h2 := norm_add_le (c i - p i) (p i - p j)
      rw [norm_sub_rev (p j) (c j)] at h1
      linarith [hcp i, hcp j]
    change ‖lam • (c i - O) - lam • (c j - O)‖ ≤ 31863 / 12500
    rw [← smul_sub, show (c i - O) - (c j - O) = c i - c j by abel,
      norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hprod : lam * (1 + 2 * jungRadius 2) = (5 + 3 * Real.sqrt 3) / 4 := by
      rw [hlam_val, hj2]; field_simp [ne_of_gt hs3_pos]; linarith [hs3_sq]
    calc lam * ‖c i - c j‖
        ≤ lam * (1 + 2 * jungRadius 2) := mul_le_mul_of_nonneg_left hcc hlam_pos.le
      _ = (5 + 3 * Real.sqrt 3) / 4 := hprod
      _ ≤ 31863 / 12500 := by linarith

/-- Exact planar answer to MathOverflow 483655: the maximum number `N(2)` of pairwise disjoint
planar bodies of constant width `1` all intersecting a common planar body of constant width `1` is
`8`. -/
theorem maxDisjointTouching_two : maxDisjointTouching 2 = 8 := by
  have hF : IsConstantWidthOne 2 (Metric.closedBall 0 (1 / 2)) := isConstantWidthOne_closedBall 0
  obtain ⟨Fs, hFs, _⟩ := universal_eight_congruent_reuleaux_touching _ hF
  have h8 : 8 ∈ admissibleCounts 2 := ⟨_, Fs, hF, hFs⟩
  have hub : ∀ n ∈ admissibleCounts 2, n ≤ 8 := by
    rintro n ⟨F, Gs, hF', hcw, hdisj, hmeet⟩
    exact planar_interiorDisjoint_le_eight F hF'.2.1.isBounded
      (isConstantWidthOne_diam_and_interior (by omega) F hF').1.le Gs
      ⟨hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩
  exact le_antisymm (csSup_le ⟨8, h8⟩ hub) (le_csSup ⟨8, hub⟩ h8)

/-- Relaxing pairwise disjointness to pairwise disjoint interiors leaves the planar maximum
unchanged: `N^{int}(2) = 8`. -/
theorem maxInteriorDisjointTouching_two : maxInteriorDisjointTouching 2 = 8 := by
  have hF : IsConstantWidthOne 2 (Metric.closedBall 0 (1 / 2)) := isConstantWidthOne_closedBall 0
  obtain ⟨Fs, ⟨hcw, hdisj, hmeet⟩, _⟩ := universal_eight_congruent_reuleaux_touching _ hF
  have h8 : 8 ∈ interiorAdmissibleCounts 2 :=
    ⟨_, Fs, hF, hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩
  have hub : ∀ n ∈ interiorAdmissibleCounts 2, n ≤ 8 := by
    rintro n ⟨F, Gs, hF', hGs⟩
    exact planar_interiorDisjoint_le_eight F hF'.2.1.isBounded
      (isConstantWidthOne_diam_and_interior (by omega) F hF').1.le Gs hGs
  exact le_antisymm (csSup_le ⟨8, h8⟩ hub) (le_csSup ⟨8, hub⟩ h8)

/-- Universal planar central-body invariance: for EVERY planar body `F` of constant width `1`, the
maximum number `N_F(2)` of pairwise disjoint planar bodies of constant width `1` intersecting `F`
is `8`. -/
theorem maxDisjointTouchingOf_two (F : Set (Space 2)) (hF : IsConstantWidthOne 2 F) :
    maxDisjointTouchingOf 2 F = 8 := by
  obtain ⟨Fs, hFs, _⟩ := universal_eight_congruent_reuleaux_touching F hF
  have h8 : 8 ∈ admissibleCountsOf 2 F := ⟨Fs, hFs⟩
  have hub : ∀ n ∈ admissibleCountsOf 2 F, n ≤ 8 := by
    rintro n ⟨Gs, hcw, hdisj, hmeet⟩
    exact planar_interiorDisjoint_le_eight F hF.2.1.isBounded
      (isConstantWidthOne_diam_and_interior (by omega) F hF).1.le Gs
      ⟨hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩
  exact le_antisymm (csSup_le ⟨8, h8⟩ hub) (le_csSup ⟨8, hub⟩ h8)

/-- Exact planar exterior-touching number: for EVERY planar body `F` of constant width `1`,
`N_F^{ext}(2) = 7`. The non-congruent upper bound `N_F^{ext}(2) <= 7` is due to I. Hortobagyi
(1976, sharpening J. Schopp, 1970) and follows immediately by adjoining `F` itself to
`planar_interiorDisjoint_le_eight`; the matching universal lower bound follows from
`universal_seven_strictExterior_reuleaux`. -/
theorem maxExteriorTouchingOf_two (F : Set (Space 2)) (hF : IsConstantWidthOne 2 F) :
    maxExteriorTouchingOf 2 F = 7 := by
  obtain ⟨Fs, ⟨⟨hcw, hdisj, hmeet⟩, hext⟩, _⟩ := universal_seven_strictExterior_reuleaux F hF
  have h7 : 7 ∈ exteriorCountsOf 2 F :=
    ⟨Fs, ⟨hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩, hext⟩
  have hub : ∀ n ∈ exteriorCountsOf 2 F, n ≤ 7 := by
    rintro n ⟨Gs, ⟨hcw', hdisj', hmeet'⟩, hext'⟩
    let Hs : Fin (n + 1) → Set (Space 2) := Fin.cases F Gs
    have hHs : IsInteriorDisjointTouching 2 (n + 1) F Hs := by
      refine ⟨Fin.cases hF hcw', fun i j hij => ?_, Fin.cases ?_ hmeet'⟩
      · revert j hij; refine Fin.cases ?_ (fun i' => ?_) i
        · exact Fin.cases (fun h => (h rfl).elim) (fun j' _ => (hext' j').symm)
        · exact Fin.cases (fun _ => hext' i')
            (fun j' h => hdisj' (fun he => h (congrArg Fin.succ he)))
      · rcases hF.1 with ⟨x, hx⟩; exact ⟨x, hx, hx⟩
    have hle := planar_interiorDisjoint_le_eight F hF.2.1.isBounded
      (isConstantWidthOne_diam_and_interior (by omega) F hF).1.le Hs hHs
    omega
  exact le_antisymm (csSup_le ⟨7, h7⟩ hub) (le_csSup ⟨7, hub⟩ h7)

/-- Exact planar strict exterior-touching number: for EVERY planar body `F` of constant width `1`,
the maximum number `N_F^{ext,strict}(2)` of strictly pairwise disjoint planar bodies of constant
width `1` touching `F` from outside is `7`. -/
theorem maxStrictExteriorTouchingOf_two (F : Set (Space 2)) (hF : IsConstantWidthOne 2 F) :
    maxStrictExteriorTouchingOf 2 F = 7 := by
  obtain ⟨Fs, hFs, _⟩ := universal_seven_strictExterior_reuleaux F hF
  have h7 : 7 ∈ strictExteriorCountsOf 2 F := ⟨Fs, hFs⟩
  have hsub : strictExteriorCountsOf 2 F ⊆ exteriorCountsOf 2 F := by
    rintro n ⟨Gs, ⟨hcw, hdisj, hmeet⟩, hext⟩
    exact ⟨Gs, ⟨hcw, fun i j hij => (hdisj hij).mono interior_subset interior_subset, hmeet⟩, hext⟩
  have hub : ∀ n ∈ strictExteriorCountsOf 2 F, n ≤ 7 := fun n hn => by
    rw [← maxExteriorTouchingOf_two F hF]
    refine le_csSup ⟨8, ?_⟩ (hsub hn)
    rintro m ⟨Gs, hGs, _⟩
    exact planar_interiorDisjoint_le_eight F hF.2.1.isBounded
      (isConstantWidthOne_diam_and_interior (by omega) F hF).1.le Gs hGs
  exact le_antisymm (csSup_le ⟨7, h7⟩ hub) (le_csSup ⟨7, hub⟩ h7)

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
              (maxStrictExteriorTouchingOf d F : ℝ)) :=
  ⟨maxDisjointTouching_one,
    maxInteriorDisjointTouching_one,
    maxDisjointTouchingOf_one,
    maxDisjointTouching_two,
    maxInteriorDisjointTouching_two,
    fun F hF => ⟨maxDisjointTouchingOf_two F hF, maxExteriorTouchingOf_two F hF,
      maxStrictExteriorTouchingOf_two F hF⟩,
    maxDisjointTouching_three_ge_twenty.2,
    fun _ hd => maxDisjointTouching_le_exp hd,
    fun _ hd => ⟨(maxDisjointTouching_ge_exp hd).2,
      fun F hF => (maxStrictExteriorTouchingOf_ge_exp hd F hF).1⟩⟩

end Mathoverflow483655

end
