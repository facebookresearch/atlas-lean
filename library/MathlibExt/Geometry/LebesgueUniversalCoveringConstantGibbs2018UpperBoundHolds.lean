/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import MathlibExt.Geometry.LebesgueUniversalCoveringJung
public import MathlibExt.Geometry.LebesgueUniversalCoveringHansen
public import MathlibExt.Geometry.LebesgueUniversalCoveringSprague
public import MathlibExt.Geometry.LebesgueUniversalCoveringWidth
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920HexagonUpperBoundHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920TruncatedHexagonUpperBoundHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantElekes1994MinimalCoverExistsHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantBrassSharifi2005LowerBoundHolds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Gibbs's upper bound for Lebesgue's universal covering constant

This module defines the statement
`MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted.gibbs2018UpperBound`, that the
Lebesgue universal covering constant is at most $0.8440935944$, and proves it as
`MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted.gibbs2018UpperBound_holds`.

The proof gives an explicit polygon of area less than $0.8440919$ that is a universal convex cover.
The polygon and the choice of the hexagon below were found for this module; they are not taken
from the source of the bound.

## Proof

It suffices to cover each set $K$ of constant width $1$. Let $h(\theta)$ be the support function of
$K$ at the unit vector of angle $\theta$, and let
$F(\theta) = h(\theta) + h(\theta + 2\pi/3) + h(\theta + 4\pi/3) - 3/2$.

* *Choice of a hexagon.* Since $F(\theta + \pi/3) = -F(\theta)$, an antiderivative of $F$ is
  periodic and has a minimum. There $F$ vanishes, so the supporting lines of $K$ at that angle and
  its translates by multiples of $\pi/3$ bound a regular hexagon, and the integrals of $F$ from that
  angle are nonnegative. Move $K$ so that the angle is $0$ and the hexagon is centered at the
  origin. Rotations by multiples of $\pi/3$ and reflections in the axes of the hexagon only change
  the common sign of the integrals of $F$ from $0$.
* *Lower corners.* Cut each corner of the hexagon by a line at distance $1/2$ from the center,
  turned from the symmetric position by the angle $\arcsin(73/2665)$. The width of $K$ is $1$, so
  $K$ does not enter two opposite cut corners, and after a rotation it avoids the two lower corners
  to the right and to the left of the bottom vertex. The points where $K$ touches the two lower
  slanted sides of the hexagon are then at a bounded distance from the bottom vertex, and tangent
  lines of the unit disks about them bound $K$ from above.
* *Top corner.* Two more lines cut the top corner. If $K$ avoids the top corner or the lower right
  corner cut with the opposite slant, then $K$ lies below both lines. Otherwise the mirror image
  $K'$ of $K$ in the axis perpendicular to the lower left side avoids its two lower corners too. If
  $K$ has a point above one of the lines, then that point and the two contacts bound $h$ from below
  and show $\int_{-0.16}^0 F > 0$. If $K'$ also has such a point, then $\int_0^{0.16} F > 0$. The
  integrals of $F$ from $0$ to $-0.16$ and to $0.16$ then have opposite signs, which contradicts
  the choice of the hexagon. So $K$ or $K'$ lies in the polygon.
* *Area.* The polygon is covered by $23$ trapezoids whose areas are bounded by rational numbers.

## References

* Philip Gibbs, An upper bound for Lebesgue's covering problem, arXiv:1810.10089 (2018): the bound.
* John C. Baez, Karine Bagdasaryan and Philip Gibbs, The Lebesgue universal covering problem,
  Journal of Computational Geometry 6 (2015), 288–299, arXiv:1502.01251: slanted corner cuts and
  the comparison of a set with its mirror image.
-/

open MeasureTheory Set

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

/-! ## Coordinates and isometries of the plane -/

/-- The coordinate of `p` along the unit vector at angle `θ`. -/
private noncomputable def along (θ : ℝ) (p : Plane) : ℝ := Real.cos θ * p 0 + Real.sin θ * p 1

private theorem along_sub (θ : ℝ) (p q : Plane) : along θ (p - q) = along θ p - along θ q := by
  change Real.cos θ * (p 0 - q 0) + Real.sin θ * (p 1 - q 1) = _
  rw [along, along]
  ring

private theorem along_add_pi (θ : ℝ) (p : Plane) : along (θ + Real.pi) p = -along θ p := by
  rw [along, along, Real.cos_add_pi, Real.sin_add_pi]
  ring

private noncomputable def unitVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

private theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (unitVec θ)
  rw [Fin.sum_univ_two] at h
  change ‖unitVec θ‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 at h
  rw [Real.cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (unitVec θ)]

private theorem along_unitVec (θ : ℝ) : along θ (unitVec θ) = 1 := by
  change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Two points at distance at most one differ by at most one along every unit vector. -/
private theorem unit_form_le {p q : Plane} (h : ‖p - q‖ ≤ 1) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    a * (p 0 - q 0) + b * (p 1 - q 1) ≤ 1 := by
  have hs : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ 1 := by
    have := EuclideanSpace.real_norm_sq_eq (p - q)
    rw [Fin.sum_univ_two] at this
    change ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 at this
    rw [← this]
    exact pow_le_one₀ (norm_nonneg _) h
  nlinarith [sq_nonneg (a - (p 0 - q 0)), sq_nonneg (b - (p 1 - q 1))]

/-- A linear map of the plane that preserves the sum of the squares of the coordinates. -/
private noncomputable def planeIso (a b c d : ℝ) (h₁ : a ^ 2 + c ^ 2 = 1) (h₂ : b ^ 2 + d ^ 2 = 1)
    (h₃ : a * b + c * d = 0) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun p => !₂[a * p 0 + b * p 1, c * p 0 + d * p 1]
      map_add' := fun p q => by
        ext i
        fin_cases i
        · change a * (p 0 + q 0) + b * (p 1 + q 1) = a * p 0 + b * p 1 + (a * q 0 + b * q 1)
          ring
        · change c * (p 0 + q 0) + d * (p 1 + q 1) = c * p 0 + d * p 1 + (c * q 0 + d * q 1)
          ring
      map_smul' := fun t p => by
        ext i
        fin_cases i
        · change a * (t * p 0) + b * (t * p 1) = t * (a * p 0 + b * p 1)
          ring
        · change c * (t * p 0) + d * (t * p 1) = t * (c * p 0 + d * p 1)
          ring
      norm_map' := fun p => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        change (a * p 0 + b * p 1) ^ 2 + (c * p 0 + d * p 1) ^ 2 = p 0 ^ 2 + p 1 ^ 2
        linear_combination p 0 ^ 2 * h₁ + p 1 ^ 2 * h₂ + 2 * p 0 * p 1 * h₃ } rfl

/-- The rotation by the angle `β`. -/
private noncomputable def rot (β : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  planeIso (Real.cos β) (-Real.sin β) (Real.sin β) (Real.cos β)
    (by linear_combination Real.sin_sq_add_cos_sq β)
    (by linear_combination Real.sin_sq_add_cos_sq β) (by ring)

private theorem along_rot (θ β : ℝ) (p : Plane) : along θ (rot β p) = along (θ - β) p := by
  change Real.cos θ * (Real.cos β * p 0 + -Real.sin β * p 1) +
    Real.sin θ * (Real.sin β * p 0 + Real.cos β * p 1) = _
  rw [along, Real.cos_sub, Real.sin_sub]
  ring

/-- The reflection that exchanges the unit vectors at the angles `θ` and `β - θ`. -/
private noncomputable def mirror (β : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  planeIso (Real.cos β) (Real.sin β) (Real.sin β) (-Real.cos β)
    (by linear_combination Real.sin_sq_add_cos_sq β)
    (by linear_combination Real.sin_sq_add_cos_sq β) (by ring)

private theorem along_mirror (θ β : ℝ) (p : Plane) :
    along θ (mirror β p) = along (β - θ) p := by
  change Real.cos θ * (Real.cos β * p 0 + Real.sin β * p 1) +
    Real.sin θ * (Real.sin β * p 0 + -Real.cos β * p 1) = _
  rw [along, Real.cos_sub, Real.sin_sub]
  ring

/-! ## Sets of width one and their support function -/

/-- The properties of a set of constant width one that the proof uses: it is compact, its points
are at most one apart, and each unit vector joins two of its points. -/
private structure Admissible (K : Set Plane) : Prop where
  compact : IsCompact K
  unit : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 1
  opp : ∀ v : Plane, ‖v‖ = 1 → ∃ p ∈ K, p - v ∈ K

private theorem Admissible.nonempty {K : Set Plane} (h : Admissible K) : K.Nonempty := by
  obtain ⟨p, hp, _⟩ := h.opp (unitVec 0) (norm_unitVec 0)
  exact ⟨p, hp⟩

private theorem admissible_of_constantWidth {K : Set Plane} (h : IsConstantWidthOne K) :
    Admissible K := by
  obtain ⟨hn, hc, _, hw⟩ := h
  have hwidth (u : Plane) (hu : ‖u‖ = 1) : ∃ p ∈ K, ∃ q ∈ K, inner ℝ u p - inner ℝ u q = 1 ∧
      ∀ x ∈ K, inner ℝ u x ≤ inner ℝ u p ∧ inner ℝ u q ≤ inner ℝ u x := by
    have hcont : ContinuousOn (fun x : Plane => inner ℝ u x) K :=
      (continuous_const.inner continuous_id).continuousOn
    obtain ⟨p, hp, hpm⟩ := hc.exists_isMaxOn hn hcont
    obtain ⟨q, hq, hqm⟩ := hc.exists_isMinOn hn hcont
    have hpm' := isMaxOn_iff.1 hpm
    have hqm' := isMinOn_iff.1 hqm
    refine ⟨p, hp, q, hq, ?_, fun x hx => ⟨hpm' x hx, hqm' x hx⟩⟩
    have h₁ : IsGreatest ((fun x => inner ℝ u x) '' K) (inner ℝ u p) :=
      ⟨mem_image_of_mem _ hp, forall_mem_image.2 hpm'⟩
    have h₂ : IsLeast ((fun x => inner ℝ u x) '' K) (inner ℝ u q) :=
      ⟨mem_image_of_mem _ hq, forall_mem_image.2 hqm'⟩
    have := hw u hu
    rwa [directionalWidth, h₁.csSup_eq, h₂.csInf_eq] at this
  have hunit : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 1 := by
    intro x hx y hy
    by_contra! hlt
    have hpos : 0 < ‖x - y‖ := by linarith
    obtain ⟨p, hp, q, hq, hpq, hall⟩ := hwidth (‖x - y‖⁻¹ • (x - y)) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
    have h₁ := (hall x hx).1
    have h₂ := (hall y hy).2
    have h₃ : inner ℝ (‖x - y‖⁻¹ • (x - y)) (x - y) = ‖x - y‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [inner_sub_right] at h₃
    linarith
  refine ⟨hc, hunit, fun v hv => ?_⟩
  obtain ⟨p, hp, q, hq, hpq, _⟩ := hwidth v hv
  have hpqv : p - q = v := by
    have h₁ := norm_sub_sq_real (p - q) v
    rw [real_inner_comm, inner_sub_right, hpq, hv] at h₁
    have h₂ := hunit p hp q hq
    have h₃ : ‖p - q - v‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (p - q)]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h₃ (sq_nonneg _))))
  exact ⟨p, hp, by rw [← hpqv, sub_sub_cancel]; exact hq⟩

private theorem Admissible.map {K : Set Plane} (h : Admissible K) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    Admissible (e '' K) := by
  refine ⟨h.compact.image e.continuous, ?_, fun v hv => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_sub, e.norm_map]
    exact h.unit x hx y hy
  · obtain ⟨p, hp, hq⟩ := h.opp (e.symm v) (by rw [e.symm.norm_map, hv])
    exact ⟨e p, mem_image_of_mem e hp, _, hq, by rw [map_sub, e.apply_symm_apply]⟩

private theorem Admissible.translate {K : Set Plane} (h : Admissible K) (t : Plane) :
    Admissible (IsometryEquiv.subRight t '' K) := by
  refine ⟨h.compact.image (IsometryEquiv.subRight t).continuous, ?_, fun v hv => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change ‖x - t - (y - t)‖ ≤ 1
    rw [sub_sub_sub_cancel_right]
    exact h.unit x hx y hy
  · obtain ⟨p, hp, hq⟩ := h.opp v hv
    refine ⟨p - t, mem_image_of_mem (IsometryEquiv.subRight t) hp, _, hq, ?_⟩
    change p - v - t = p - t - v
    abel

/-- The support function of `K` at the angle `θ`. -/
private noncomputable def supp (K : Set Plane) (θ : ℝ) : ℝ := sSup (along θ '' K)

private theorem continuous_coord (i : Fin 2) : Continuous fun p : Plane => p i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private theorem continuous_along : Continuous fun z : ℝ × Plane => along z.1 z.2 :=
  ((Real.continuous_cos.comp continuous_fst).mul ((continuous_coord 0).comp continuous_snd)).add
    ((Real.continuous_sin.comp continuous_fst).mul ((continuous_coord 1).comp continuous_snd))

private theorem Admissible.continuous_supp {K : Set Plane} (h : Admissible K) :
    Continuous (supp K) :=
  h.compact.continuous_sSup (f := along) continuous_along

private theorem Admissible.along_le {K : Set Plane} (h : Admissible K) {p : Plane} (hp : p ∈ K)
    (θ : ℝ) : along θ p ≤ supp K θ :=
  le_csSup (h.compact.image (continuous_along.comp (Continuous.prodMk_right θ))).bddAbove
    (mem_image_of_mem _ hp)

private theorem Admissible.supp_le {K : Set Plane} (h : Admissible K) {θ a : ℝ}
    (ha : ∀ p ∈ K, along θ p ≤ a) : supp K θ ≤ a :=
  csSup_le (h.nonempty.image _) (forall_mem_image.2 ha)

/-- If `e` turns the coordinate at `θ` into the one at `θ'` plus a constant, then the support
function of the image of `K` at `θ` is that of `K` at `θ'` plus the same constant. -/
private theorem supp_image {K : Set Plane} (h : Admissible K) {e : Plane → Plane}
    (he : Admissible (e '' K)) {θ θ' a : ℝ} (hea : ∀ p, along θ (e p) = along θ' p + a) :
    supp (e '' K) θ = supp K θ' + a := by
  apply le_antisymm
  · apply he.supp_le
    rintro _ ⟨p, hp, rfl⟩
    rw [hea]
    linarith [h.along_le hp θ']
  · rw [← le_sub_iff_add_le]
    apply h.supp_le
    intro p hp
    have := he.along_le (mem_image_of_mem e hp) θ
    rw [hea] at this
    linarith

private theorem along_sub_le_one {p q : Plane} (h : ‖p - q‖ ≤ 1) (θ : ℝ) :
    along θ p - along θ q ≤ 1 := by
  have := unit_form_le h (Real.cos_sq_add_sin_sq θ)
  rw [along, along]
  linarith

/-- For each angle some chord of unit length joins the two supporting lines. -/
private theorem Admissible.exists_chord {K : Set Plane} (h : Admissible K) (θ : ℝ) :
    ∃ p ∈ K, ∃ q ∈ K, along θ p = supp K θ ∧ along θ q = supp K θ - 1 ∧
      supp K (θ + Real.pi) = 1 - supp K θ := by
  obtain ⟨p, hp, hq⟩ := h.opp (unitVec θ) (norm_unitVec θ)
  have hpq : along θ (p - unitVec θ) = along θ p - 1 := by rw [along_sub, along_unitVec]
  have hsupp : supp K θ = along θ p := by
    refine le_antisymm (h.supp_le fun x hx => ?_) (h.along_le hp θ)
    linarith [along_sub_le_one (h.unit x hx _ hq) θ]
  refine ⟨p, hp, _, hq, hsupp.symm, by rw [hpq, hsupp], le_antisymm (h.supp_le fun x hx => ?_) ?_⟩
  · rw [along_add_pi, hsupp]
    linarith [along_sub_le_one (h.unit p hp x hx) θ]
  · have := h.along_le hq (θ + Real.pi)
    rw [along_add_pi, hpq] at this
    linarith

private theorem Admissible.supp_add_pi {K : Set Plane} (h : Admissible K) (θ : ℝ) :
    supp K (θ + Real.pi) = 1 - supp K θ := by
  obtain ⟨_, _, _, _, _, _, h⟩ := h.exists_chord θ
  exact h

private theorem Admissible.supp_add_two_pi {K : Set Plane} (h : Admissible K) (θ : ℝ) :
    supp K (θ + 2 * Real.pi) = supp K θ := by
  rw [two_mul, ← add_assoc, h.supp_add_pi, h.supp_add_pi]
  ring

/-! ## Choosing the circumscribed regular hexagon -/

/-- For a set of constant width one, the supporting lines at `θ`, `θ + 2π/3`, `θ + 4π/3` and their
opposites form a regular hexagon when this number vanishes. -/
private noncomputable def defect (K : Set Plane) (θ : ℝ) : ℝ :=
  supp K θ + supp K (θ + 2 * Real.pi / 3) + supp K (θ + 4 * Real.pi / 3) - 3 / 2

private theorem Admissible.continuous_defect {K : Set Plane} (h : Admissible K) :
    Continuous (defect K) := by
  have := h.continuous_supp
  unfold defect
  fun_prop

private theorem Admissible.defect_add {K : Set Plane} (h : Admissible K) (θ : ℝ) :
    defect K (θ + Real.pi / 3) = -defect K θ := by
  have h₀ := h.supp_add_pi θ
  have h₁ := h.supp_add_pi (θ + 2 * Real.pi / 3)
  have h₂ := h.supp_add_pi (θ + Real.pi / 3)
  rw [show θ + Real.pi / 3 + Real.pi = θ + 4 * Real.pi / 3 by ring] at h₂
  rw [defect, defect, show θ + Real.pi / 3 + 2 * Real.pi / 3 = θ + Real.pi by ring,
    show θ + Real.pi / 3 + 4 * Real.pi / 3 = θ + 2 * Real.pi / 3 + Real.pi by ring, h₀, h₁]
  linarith

/-- At a minimum of an antiderivative of the defect, the defect vanishes and its integrals from
that angle are nonnegative. -/
private theorem Admissible.exists_angle {K : Set Plane} (h : Admissible K) :
    ∃ α, defect K α = 0 ∧ ∀ x, 0 ≤ ∫ t in (0 : ℝ)..x, defect K (t + α) := by
  have hc := h.continuous_defect
  let G (x : ℝ) := ∫ t in (0 : ℝ)..x, defect K t
  have hG (x : ℝ) : HasDerivAt G (defect K x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hdiff (a b : ℝ) : G b - G a = ∫ t in a..b, defect K t :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have hhalf (a : ℝ) : G (a + Real.pi / 3 + Real.pi / 3) - G (a + Real.pi / 3) =
      -(G (a + Real.pi / 3) - G a) := by
    rw [hdiff, hdiff, ← intervalIntegral.integral_comp_add_right (defect K) (Real.pi / 3),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => h.defect_add t
  have hper : Function.Periodic G (2 * Real.pi / 3) := by
    intro a
    have := hhalf a
    rw [show a + Real.pi / 3 + Real.pi / 3 = a + 2 * Real.pi / 3 by ring] at this
    linarith
  have hpos : 0 < 2 * Real.pi / 3 := by positivity
  obtain ⟨α, _, hα⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpos.le)
    (continuous_iff_continuousAt.2 fun x => (hG x).continuousAt).continuousOn (f := G)
  have hmin (x : ℝ) : G α ≤ G x := by
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hpos x
    rw [hxy]
    exact isMinOn_iff.1 hα y (Ico_subset_Icc_self hy)
  have hloc : IsLocalMin G α := Filter.Eventually.of_forall hmin
  refine ⟨α, hloc.hasDerivAt_eq_zero (hG α), fun x => ?_⟩
  rw [intervalIntegral.integral_comp_add_right, ← hdiff, zero_add]
  linarith [hmin (x + α)]

/-! ## Placing the set in the hexagon -/

/-- `K` has width one and touches the six sides of the regular hexagon whose inscribed circle has
radius one half and is centered at the origin. The integrals of the defect from zero all have the
same sign. -/
private structure Placed (K : Set Plane) : Prop where
  adm : Admissible K
  side₀ : supp K 0 = 1 / 2
  side₁ : supp K (2 * Real.pi / 3) = 1 / 2
  side₂ : supp K (4 * Real.pi / 3) = 1 / 2
  sign : (∀ x, 0 ≤ ∫ t in (0 : ℝ)..x, defect K t) ∨ ∀ x, ∫ t in (0 : ℝ)..x, defect K t ≤ 0

/-- The slope of the slanted sides of the hexagon. -/
private noncomputable def r : ℝ := Real.tan (Real.pi / 6)

private theorem r_eq : r = √3 / 3 := by
  rw [r, Real.tan_pi_div_six, div_eq_div_iff (by positivity) three_ne_zero, one_mul,
    Real.mul_self_sqrt (by norm_num)]

private theorem r_pos : 0 < r := by
  rw [r_eq]
  positivity

private theorem r_sq : r ^ 2 = 1 / 3 := by
  rw [r_eq, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem trig_two :
    Real.cos (2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (2 * Real.pi / 3) = 3 * r / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, r_eq]
  constructor <;> ring

private theorem trig_four :
    Real.cos (4 * Real.pi / 3) = -1 / 2 ∧ Real.sin (4 * Real.pi / 3) = -(3 * r) / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three, r_eq]
  constructor <;> ring

private theorem Admissible.exists_placed {K : Set Plane} (h : Admissible K) :
    ∃ e : Plane ≃ᵢ Plane, Placed (e '' K) := by
  obtain ⟨α, hα, hint⟩ := h.exists_angle
  have hr := h.map (rot (-α))
  have hrs (θ : ℝ) : supp (rot (-α) '' K) θ = supp K (θ + α) := by
    rw [supp_image h hr (θ' := θ + α) (a := 0) fun p => by
      rw [along_rot, sub_neg_eq_add, add_zero], add_zero]
  let m₀ := supp K α - 1 / 2
  let m₁ := supp K (α + 2 * Real.pi / 3) - 1 / 2
  let t : Plane := !₂[m₀, r * (2 * m₁ + m₀)]
  have ht := hr.translate t
  have hts (θ : ℝ) : supp (IsometryEquiv.subRight t '' (rot (-α) '' K)) θ =
      supp K (θ + α) - along θ t := by
    rw [supp_image hr ht (θ' := θ) (a := -along θ t) fun p => by
      change along θ (p - t) = _
      rw [along_sub, sub_eq_add_neg], hrs, sub_eq_add_neg]
  have ht₀ : along 0 t = m₀ := by
    change Real.cos 0 * m₀ + Real.sin 0 * _ = m₀
    simp
  have ht₁ : along (2 * Real.pi / 3) t = m₁ := by
    change Real.cos (2 * Real.pi / 3) * m₀ + Real.sin (2 * Real.pi / 3) * (r * (2 * m₁ + m₀)) = m₁
    rw [trig_two.1, trig_two.2]
    linear_combination 3 / 2 * (2 * m₁ + m₀) * r_sq
  have ht₂ : along (4 * Real.pi / 3) t = -m₀ - m₁ := by
    change Real.cos (4 * Real.pi / 3) * m₀ + Real.sin (4 * Real.pi / 3) * (r * (2 * m₁ + m₀)) = _
    rw [trig_four.1, trig_four.2]
    linear_combination -3 / 2 * (2 * m₁ + m₀) * r_sq
  have hdefect (θ : ℝ) : defect (IsometryEquiv.subRight t '' (rot (-α) '' K)) θ =
      defect K (θ + α) := by
    have h₁ : along θ t + along (θ + 2 * Real.pi / 3) t + along (θ + 4 * Real.pi / 3) t = 0 := by
      simp only [along, Real.cos_add, Real.sin_add, trig_two.1, trig_two.2,
        trig_four.1, trig_four.2]
      ring
    rw [defect, defect, hts, hts, hts, show θ + 2 * Real.pi / 3 + α = θ + α + 2 * Real.pi / 3 by
      ring, show θ + 4 * Real.pi / 3 + α = θ + α + 4 * Real.pi / 3 by ring]
    linarith
  refine ⟨(rot (-α)).toIsometryEquiv.trans (IsometryEquiv.subRight t), ?_⟩
  have himage : ((rot (-α)).toIsometryEquiv.trans (IsometryEquiv.subRight t)) '' K =
      IsometryEquiv.subRight t '' (rot (-α) '' K) := by
    rw [image_image]
    rfl
  rw [himage]
  refine ⟨ht, ?_, ?_, ?_, Or.inl fun x => ?_⟩
  · rw [hts, ht₀, zero_add]
    ring
  · rw [hts, ht₁, add_comm]
    ring
  · rw [hts, ht₂, add_comm]
    rw [defect] at hα
    dsimp only [m₀, m₁]
    linarith
  · simp only [hdefect]
    exact hint x

private theorem Placed.rotate {K : Set Plane} (h : Placed K) :
    Placed (rot (-(Real.pi / 3)) '' K) ∧
      ∀ θ, supp (rot (-(Real.pi / 3)) '' K) θ = supp K (θ + Real.pi / 3) := by
  have hr := h.adm.map (rot (-(Real.pi / 3)))
  have hs (θ : ℝ) : supp (rot (-(Real.pi / 3)) '' K) θ = supp K (θ + Real.pi / 3) := by
    rw [supp_image h.adm hr (θ' := θ + Real.pi / 3) (a := 0) fun p => by
      rw [along_rot, sub_neg_eq_add, add_zero], add_zero]
  have hd (θ : ℝ) : defect (rot (-(Real.pi / 3)) '' K) θ = -defect K θ := by
    rw [← h.adm.defect_add, defect, defect, hs, hs, hs]
    ring_nf
  have h₀ := h.adm.supp_add_pi 0
  have h₁ := h.adm.supp_add_pi (2 * Real.pi / 3)
  have h₂ := h.adm.supp_add_pi (Real.pi / 3)
  rw [show Real.pi / 3 + Real.pi = 4 * Real.pi / 3 by ring, h.side₂] at h₂
  refine ⟨⟨hr, ?_, ?_, ?_, ?_⟩, hs⟩
  · rw [hs, zero_add]
    linarith
  · rw [hs, show 2 * Real.pi / 3 + Real.pi / 3 = 0 + Real.pi by ring, h₀, h.side₀]
    norm_num
  · rw [hs, show 4 * Real.pi / 3 + Real.pi / 3 = 2 * Real.pi / 3 + Real.pi by ring, h₁, h.side₁]
    norm_num
  · simp only [hd, intervalIntegral.integral_neg]
    rcases h.sign with hs | hs
    · exact Or.inr fun x => neg_nonpos.2 (hs x)
    · exact Or.inl fun x => neg_nonneg.2 (hs x)

private theorem Placed.exists_rotate {K : Set Plane} (h : Placed K) (n : ℕ) :
    ∃ e : Plane ≃ᵢ Plane, Placed (e '' K) ∧
      ∀ θ, supp (e '' K) θ = supp K (θ + n * (Real.pi / 3)) := by
  induction n with
  | zero =>
    refine ⟨IsometryEquiv.refl _, ?_⟩
    rw [show (IsometryEquiv.refl Plane) '' K = K from image_id K]
    exact ⟨h, fun θ => by simp⟩
  | succ n ih =>
    obtain ⟨e, he, hs⟩ := ih
    obtain ⟨hr, hrs⟩ := he.rotate
    refine ⟨e.trans (rot (-(Real.pi / 3))).toIsometryEquiv, ?_⟩
    have himage : (e.trans (rot (-(Real.pi / 3))).toIsometryEquiv) '' K =
        rot (-(Real.pi / 3)) '' (e '' K) := by
      rw [image_image]
      rfl
    rw [himage]
    refine ⟨hr, fun θ => ?_⟩
    rw [hrs, hs]
    push_cast
    ring_nf

private theorem Placed.reflect {K : Set Plane} (h : Placed K) :
    Placed (mirror (2 * Real.pi / 3) '' K) ∧
      (∀ θ, supp (mirror (2 * Real.pi / 3) '' K) θ = supp K (2 * Real.pi / 3 - θ)) ∧
      ∀ θ, defect (mirror (2 * Real.pi / 3) '' K) θ = defect K (-θ) := by
  have hr := h.adm.map (mirror (2 * Real.pi / 3))
  have hs (θ : ℝ) : supp (mirror (2 * Real.pi / 3) '' K) θ = supp K (2 * Real.pi / 3 - θ) := by
    rw [supp_image h.adm hr (θ' := 2 * Real.pi / 3 - θ) (a := 0) fun p => by
      rw [along_mirror, add_zero], add_zero]
  have hturn (θ : ℝ) : supp K (2 * Real.pi / 3 - (θ + 4 * Real.pi / 3)) =
      supp K (-θ + 4 * Real.pi / 3) := by
    rw [← h.adm.supp_add_two_pi]
    ring_nf
  have hd (θ : ℝ) : defect (mirror (2 * Real.pi / 3) '' K) θ = defect K (-θ) := by
    rw [defect, defect, hs, hs, hs, hturn, show 2 * Real.pi / 3 - θ = -θ + 2 * Real.pi / 3 by ring,
      show 2 * Real.pi / 3 - (θ + 2 * Real.pi / 3) = -θ by ring]
    ring
  have hturn₀ := hturn 0
  rw [zero_add, neg_zero, zero_add, h.side₂] at hturn₀
  refine ⟨⟨hr, by rw [hs, sub_zero, h.side₁], by rw [hs, sub_self, h.side₀],
    by rw [hs, hturn₀], ?_⟩, hs, hd⟩
  have hflip (x : ℝ) : ∫ t in (0 : ℝ)..x, defect (mirror (2 * Real.pi / 3) '' K) t =
      -∫ t in (0 : ℝ)..(-x), defect K t := by
    simp only [hd]
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  simp only [hflip]
  rcases h.sign with hs | hs
  · exact Or.inr fun x => neg_nonpos.2 (hs (-x))
  · exact Or.inl fun x => neg_nonneg.2 (hs (-x))

/-! ## Coordinates in the hexagon -/

private theorem r_bounds : 0.57735026918 ≤ r ∧ r ≤ 0.5773502692 := by
  rw [r_eq, le_div_iff₀ three_pos, div_le_iff₀ three_pos]
  exact ⟨(Real.le_sqrt' (by norm_num)).2 (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- For `|x| ≤ 1`, replacing `r` by its rational lower bound changes `r * x` by at most `2e-11`. -/
private theorem r_mul {x : ℝ} (hx : |x| ≤ 1) :
    0.57735026918 * x - 0.00000000002 ≤ r * x ∧ r * x ≤ 0.57735026918 * x + 0.00000000002 := by
  obtain ⟨h₁, h₂⟩ := r_bounds
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  constructor <;> nlinarith

/-- The inequalities of the six sides of the hexagon. -/
private structure InHexagon (p : Plane) : Prop where
  left : -(1 / 2) ≤ p 0
  right : p 0 ≤ 1 / 2
  upper₀ : p 1 ≤ r * (1 + p 0)
  upper₁ : p 1 ≤ r * (1 - p 0)
  lower₀ : r * (-p 0 - 1) ≤ p 1
  lower₁ : r * (p 0 - 1) ≤ p 1

private theorem InHexagon.abs_le_one {p : Plane} (h : InHexagon p) : |p 0| ≤ 1 ∧ |p 1| ≤ 1 := by
  have hx : |p 0| ≤ 1 := abs_le.2 ⟨by linarith [h.left], by linarith [h.right]⟩
  have hr := r_mul hx
  have hb := r_bounds
  norm_num at hb
  refine ⟨hx, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [h.lower₀, h.lower₁, h.left, h.right]
  · linarith [h.upper₀, h.upper₁, h.left, h.right]

private theorem along_two (p : Plane) : along (2 * Real.pi / 3) p = -p 0 / 2 + 3 * r / 2 * p 1 := by
  rw [along, trig_two.1, trig_two.2]
  ring

private theorem along_four (p : Plane) :
    along (4 * Real.pi / 3) p = -p 0 / 2 - 3 * r / 2 * p 1 := by
  rw [along, trig_four.1, trig_four.2]
  ring

private theorem Admissible.sub_one_le {K : Set Plane} (h : Admissible K) {p : Plane} (hp : p ∈ K)
    (θ : ℝ) : supp K θ - 1 ≤ along θ p := by
  have h₁ := h.along_le hp (θ + Real.pi)
  rw [along_add_pi, h.supp_add_pi] at h₁
  linarith

private theorem Placed.inHexagon {K : Set Plane} (h : Placed K) {p : Plane} (hp : p ∈ K) :
    InHexagon p := by
  have hr := r_pos
  have h₂ := r_sq
  have a₀ := h.adm.along_le hp 0
  have b₀ := h.adm.sub_one_le hp 0
  have a₁ := h.adm.along_le hp (2 * Real.pi / 3)
  have b₁ := h.adm.sub_one_le hp (2 * Real.pi / 3)
  have a₂ := h.adm.along_le hp (4 * Real.pi / 3)
  have b₂ := h.adm.sub_one_le hp (4 * Real.pi / 3)
  rw [h.side₀, along, Real.cos_zero, Real.sin_zero] at a₀ b₀
  rw [h.side₁, along_two] at a₁ b₁
  rw [h.side₂, along_four] at a₂ b₂
  have scale {x y : ℝ} (hxy : x ≤ y) : 2 * r * x ≤ 2 * r * y :=
    mul_le_mul_of_nonneg_left hxy (by positivity)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · linear_combination scale a₁ - 3 * p 1 * h₂
  · linear_combination scale b₂ - 3 * p 1 * h₂
  · linear_combination scale a₂ + 3 * p 1 * h₂
  · linear_combination scale b₁ + 3 * p 1 * h₂

/-- The set touches the two lower slanted sides of the hexagon. -/
private theorem Placed.exists_contacts {K : Set Plane} (h : Placed K) :
    (∃ q ∈ K, q 1 = r * (q 0 - 1)) ∧ ∃ e ∈ K, e 1 = r * (-e 0 - 1) := by
  have h₂ := r_sq
  obtain ⟨_, _, q, hq, _, hqs, _⟩ := h.adm.exists_chord (2 * Real.pi / 3)
  obtain ⟨e, he, _, _, hes, _, _⟩ := h.adm.exists_chord (4 * Real.pi / 3)
  rw [h.side₁, along_two] at hqs
  rw [h.side₂, along_four] at hes
  refine ⟨⟨q, hq, ?_⟩, e, he, ?_⟩
  · linear_combination 2 * r * hqs - 3 * q 1 * h₂
  · linear_combination -2 * r * hes - 3 * e 1 * h₂

/-! ## The slanted corners -/

private noncomputable def s : ℝ := 73 / 2665
private noncomputable def c : ℝ := 2664 / 2665

private noncomputable def slant : ℝ := Real.arcsin s

private theorem sin_slant : Real.sin slant = s :=
  Real.sin_arcsin (by norm_num [s]) (by norm_num [s])

private theorem cos_slant : Real.cos slant = c := by
  rw [slant, Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by norm_num [s, c],
    Real.sqrt_sq (by norm_num [c])]

/-- The coordinates that define the four slanted lines used below, at the lower right and lower
left corners and at the opposite slants of the lower right and top corners. -/
private theorem along_corners (p : Plane) :
    along (slant - Real.pi / 6) p = (3 * r * c + s) / 2 * p 0 + (3 * r * s - c) / 2 * p 1 ∧
      along (slant + 7 * Real.pi / 6) p =
        (-3 * r * c + s) / 2 * p 0 + (-3 * r * s - c) / 2 * p 1 ∧
      along (-Real.pi / 6 - slant) p =
        (3 * r * c - s) / 2 * p 0 + (-3 * r * s - c) / 2 * p 1 ∧
      along (Real.pi / 2 - slant) p = s * p 0 + c * p 1 := by
  have h₁ : Real.cos (Real.pi / 6) = 3 * r / 2 := by
    rw [Real.cos_pi_div_six, r_eq]
    ring
  have h₂ : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [along, Real.cos_sub, Real.sin_sub, sin_slant, cos_slant, h₁, h₂]
    ring
  · rw [along, show slant + 7 * Real.pi / 6 = slant + Real.pi / 6 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add, Real.sin_add, sin_slant, cos_slant, h₁, h₂]
    ring
  · rw [along, show -Real.pi / 6 - slant = -(Real.pi / 6 + slant) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add, sin_slant, cos_slant, h₁, h₂]
    ring
  · rw [along, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, sin_slant, cos_slant]

/-- The set is placed in the hexagon and stays on the inner side of the slanted lines at the lower
right and lower left corners. -/
private structure Trimmed (K : Set Plane) : Prop where
  placed : Placed K
  cornerC : supp K (slant - Real.pi / 6) ≤ 1 / 2
  cornerE : supp K (slant + 7 * Real.pi / 6) ≤ 1 / 2

private theorem Admissible.supp_le_or {K : Set Plane} (h : Admissible K) (θ : ℝ) :
    supp K θ ≤ 1 / 2 ∨ supp K (θ + Real.pi) ≤ 1 / 2 := by
  rw [h.supp_add_pi]
  rcases le_total (supp K θ) (1 / 2) with hle | hle
  · exact Or.inl hle
  · exact Or.inr (by linarith)

/-- Of two opposite slanted corners at least one is not entered, so a rotation by a multiple of
sixty degrees frees the two lower corners. -/
private theorem Placed.exists_trimmed {K : Set Plane} (h : Placed K) :
    ∃ e : Plane ≃ᵢ Plane, Trimmed (e '' K) := by
  let a (n : ℕ) : Prop := supp K (slant - Real.pi / 6 + n * (Real.pi / 3)) ≤ 1 / 2
  have hopp (n : ℕ) : a n ∨ a (n + 3) := by
    have := h.adm.supp_le_or (slant - Real.pi / 6 + n * (Real.pi / 3))
    rwa [show slant - Real.pi / 6 + n * (Real.pi / 3) + Real.pi =
      slant - Real.pi / 6 + (n + 3 : ℕ) * (Real.pi / 3) by push_cast; ring] at this
  have hper (n : ℕ) (hn : a n) : a (n + 6) := by
    change supp K (slant - Real.pi / 6 + (n + 6 : ℕ) * (Real.pi / 3)) ≤ 1 / 2
    rw [show slant - Real.pi / 6 + (n + 6 : ℕ) * (Real.pi / 3) =
      slant - Real.pi / 6 + n * (Real.pi / 3) + 2 * Real.pi by push_cast; ring,
      h.adm.supp_add_two_pi]
    exact hn
  have hplace (n : ℕ) (hC : a n) (hE : a (n + 4)) :
      ∃ e : Plane ≃ᵢ Plane, Trimmed (e '' K) := by
    obtain ⟨e, he, hs⟩ := h.exists_rotate n
    refine ⟨e, he, by rw [hs]; exact hC, ?_⟩
    rw [hs, show slant + 7 * Real.pi / 6 + n * (Real.pi / 3) =
      slant - Real.pi / 6 + (n + 4 : ℕ) * (Real.pi / 3) by push_cast; ring]
    exact hE
  rcases hopp 0 with h₀ | h₃
  · rcases hopp 1 with h₁ | h₄
    · rcases hopp 2 with h₂ | h₅
      · exact hplace 2 h₂ (hper 0 h₀)
      · exact hplace 1 h₁ h₅
    · exact hplace 0 h₀ h₄
  · rcases hopp 1 with h₁ | h₄
    · exact hplace 3 h₃ (hper 1 h₁)
    · rcases hopp 2 with h₂ | h₅
      · exact hplace 4 h₄ (hper 2 h₂)
      · exact hplace 5 h₅ (hper 3 h₃)

private theorem Trimmed.contact_right {K : Set Plane} (h : Trimmed K) {q : Plane} (hq : q ∈ K)
    (hside : q 1 = r * (q 0 - 1)) : q 0 ≤ 0.37240639 := by
  have h₁ := (h.placed.adm.along_le hq _).trans h.cornerC
  rw [(along_corners q).1] at h₁
  have h₂ : (r * c + s) * q 0 + (r * c - s) / 2 ≤ 1 / 2 := by
    rw [hside] at h₁
    linear_combination h₁ - 3 * s * (q 0 - 1) / 2 * r_sq
  have h₃ := r_mul (h.placed.inHexagon hq).abs_le_one.1
  have h₄ := r_bounds
  norm_num [s, c] at h₂ h₄
  linarith

private theorem Trimmed.contact_left {K : Set Plane} (h : Trimmed K) {e : Plane} (he : e ∈ K)
    (hside : e 1 = r * (-e 0 - 1)) : -0.3596911 ≤ e 0 := by
  have h₁ := (h.placed.adm.along_le he _).trans h.cornerE
  rw [(along_corners e).2.1] at h₁
  have h₂ : (-r * c + s) * e 0 + (r * c + s) / 2 ≤ 1 / 2 := by
    rw [hside] at h₁
    linear_combination h₁ - 3 * s * (e 0 + 1) / 2 * r_sq
  have h₃ := r_mul (h.placed.inHexagon he).abs_le_one.1
  have h₄ := r_bounds
  norm_num [s, c] at h₂ h₄
  linarith

/-- With the opposite slant at the lower right corner the contact lies farther from it. -/
private theorem Placed.contact_right' {K : Set Plane} (h : Placed K) {q : Plane} (hq : q ∈ K)
    (hside : q 1 = r * (q 0 - 1)) (hC : supp K (-Real.pi / 6 - slant) ≤ 1 / 2) :
    q 0 ≤ 0.3596911 := by
  have h₁ := (h.adm.along_le hq _).trans hC
  rw [(along_corners q).2.2.1] at h₁
  have h₂ : (r * c - s) * q 0 + (r * c + s) / 2 ≤ 1 / 2 := by
    rw [hside] at h₁
    linear_combination h₁ + 3 * s * (q 0 - 1) / 2 * r_sq
  have h₃ := r_mul (h.inHexagon hq).abs_le_one.1
  have h₄ := r_bounds
  norm_num [s, c] at h₂ h₄
  linarith

/-! ## Tangent lines and the cover -/

/-- For `t ^ 2 < 1`, the slope and intercept of the upper tangent of the unit circle about the
origin whose normal makes an angle with the vertical whose half has tangent `t`. -/
private noncomputable def tangent (t : ℝ) : ℝ × ℝ :=
  (-(2 * t) / (1 - t ^ 2), (1 + t ^ 2) / (1 - t ^ 2))

/-- A point of the set lies below each upper supporting line of the unit disk about another point.
The number `t` is the tangent of half the angle between the line's normal and the vertical. -/
private theorem below_tangent {p q : Plane} (h : ‖p - q‖ ≤ 1) {t : ℝ} (ht : t ^ 2 < 1) :
    p 1 ≤ (tangent t).1 * p 0 + (tangent t).2 + q 1 - (tangent t).1 * q 0 := by
  have hd : 0 < 1 - t ^ 2 := sub_pos.2 ht
  have hn : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h₁ := unit_form_le h (a := 2 * t / (1 + t ^ 2)) (b := (1 - t ^ 2) / (1 + t ^ 2)) (by
    field_simp
    ring)
  have h₂ : 2 * t * (p 0 - q 0) + (1 - t ^ 2) * (p 1 - q 1) ≤ 1 + t ^ 2 := by
    rw [show 2 * t / (1 + t ^ 2) * (p 0 - q 0) + (1 - t ^ 2) / (1 + t ^ 2) * (p 1 - q 1) =
      (2 * t * (p 0 - q 0) + (1 - t ^ 2) * (p 1 - q 1)) / (1 + t ^ 2) by ring,
      div_le_one hn] at h₁
    exact h₁
  have h₃ : p 1 - q 1 ≤ (1 + t ^ 2 - 2 * t * (p 0 - q 0)) / (1 - t ^ 2) := by
    rw [le_div_iff₀ hd]
    linarith
  simp only [tangent]
  linear_combination h₃

/-- The tangents given by a contact on the lower right side with abscissa at most `x₀`. -/
private theorem below_of_right {p q : Plane} (h : ‖p - q‖ ≤ 1) {t x₀ B : ℝ} (ht : t ^ 2 < 1)
    (hside : q 1 = r * (q 0 - 1)) (hq : q 0 ≤ 1 / 2) (hx : q 0 ≤ x₀)
    (ha : (tangent t).1 ≤ 0.57735026918)
    (hB : (tangent t).2 + 0.57735026918 * (x₀ - 1) - (tangent t).1 * x₀ ≤ B) :
    p 1 ≤ (tangent t).1 * p 0 + B := by
  have h₁ := below_tangent h ht
  have h₂ : r * (q 0 - 1) ≤ 0.57735026918 * (q 0 - 1) :=
    mul_le_mul_of_nonpos_right r_bounds.1 (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ha)
  linarith

/-- The tangents given by a contact on the lower left side with abscissa at least `x₀`. -/
private theorem below_of_left {p e : Plane} (h : ‖p - e‖ ≤ 1) {t x₀ B : ℝ} (ht : t ^ 2 < 1)
    (hside : e 1 = r * (-e 0 - 1)) (he : -(1 / 2) ≤ e 0) (hx : x₀ ≤ e 0)
    (ha : -0.57735026918 ≤ (tangent t).1)
    (hB : (tangent t).2 + 0.57735026918 * (-x₀ - 1) - (tangent t).1 * x₀ ≤ B) :
    p 1 ≤ (tangent t).1 * p 0 + B := by
  have h₁ := below_tangent h ht
  have h₂ : r * (-e 0 - 1) ≤ 0.57735026918 * (-e 0 - 1) :=
    mul_le_mul_of_nonpos_right r_bounds.1 (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ (tangent t).1 + 0.57735026918)
  linarith

/-- The upper and lower boundary lines, as slope-intercept pairs. The upper lines are outward
rational bounds for the two upper hexagon sides, five lower-right tangents, two final cuts, and
twelve lower-left tangents; the lower lines are outward rational bounds for the two lower hexagon
sides and two slanted lines. -/
private noncomputable def edges : (Fin 21 → ℝ × ℝ) × (Fin 4 → ℝ × ℝ) :=
  (![(0.5773502692, 0.5773502692),
    ((tangent (-0.2608)).1, 0.575196287), ((tangent (-0.2536)).1, 0.573258281),
    ((tangent (-0.2465)).1, 0.571571187), ((tangent (-0.2395)).1, 0.570122616),
    ((tangent (-0.2324)).1, 0.568868342),
    ((tangent (-0.1956)).1, 0.563571383), ((tangent (-0.1892)).1, 0.563408537),
    ((tangent 0.1893).1, 0.563409812), ((tangent 0.1959).1, 0.563583078),
    ((tangent 0.2025).1, 0.563932907), ((tangent 0.2091).1, 0.56446085),
    ((tangent 0.2156).1, 0.565156501), ((tangent 0.2221).1, 0.566028231),
    ((tangent 0.2286).1, 0.56707786), ((tangent 0.2352).1, 0.568327653),
    ((tangent 0.2417).1, 0.569741824), ((tangent 0.2483).1, 0.571366144),
    ((tangent 0.2548).1, 0.573153736), ((tangent 0.2614).1, 0.575162135),
    (-0.5773502692, 0.5773502692)],
  ![(-0.5773502692, -0.5773502692), (0.5773502692, -0.5773502692),
    (-0.852004381 / 0.523534655, -0.500000002 / 0.523534655),
    (0.879396501 / 0.476090111, -0.500000002 / 0.476090111)])

/-- The part of the vertical strip `|x| ≤ 1 / 2` below the lines `l.1` and above the lines `l.2`. -/
private def polygon {ι κ : Type*} (l : (ι → ℝ × ℝ) × (κ → ℝ × ℝ)) : Set Plane :=
  {p | |p 0| ≤ 1 / 2 ∧ (∀ i, p 1 ≤ (l.1 i).1 * p 0 + (l.1 i).2) ∧
    ∀ i, (l.2 i).1 * p 0 + (l.2 i).2 ≤ p 1}

private theorem convex_halfPlane (a b d : ℝ) : Convex ℝ {p : Plane | a * p 0 + b * p 1 ≤ d} := by
  refine convex_halfSpace_le (f := fun p : Plane => a * p 0 + b * p 1)
    ⟨fun p q => ?_, fun t p => ?_⟩ d
  · change a * (p 0 + q 0) + b * (p 1 + q 1) = a * p 0 + b * p 1 + (a * q 0 + b * q 1)
    ring
  · change a * (t * p 0) + b * (t * p 1) = t * (a * p 0 + b * p 1)
    ring

private theorem convex_polygon {ι κ : Type*} (l : (ι → ℝ × ℝ) × (κ → ℝ × ℝ)) :
    Convex ℝ (polygon l) := by
  have h : polygon l = {p : Plane | 1 * p 0 + 0 * p 1 ≤ 1 / 2} ∩
      {p : Plane | -1 * p 0 + 0 * p 1 ≤ 1 / 2} ∩
      (⋂ i, {p : Plane | -(l.1 i).1 * p 0 + 1 * p 1 ≤ (l.1 i).2}) ∩
      ⋂ i, {p : Plane | (l.2 i).1 * p 0 + -1 * p 1 ≤ -(l.2 i).2} := by
    ext p
    simp only [polygon, abs_le, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, fun i => by linarith [h₃ i]⟩,
        fun i => by linarith [h₄ i]⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨⟨by linarith, by linarith⟩, fun i => by linarith [h₃ i],
        fun i => by linarith [h₄ i]⟩
  rw [h]
  exact (((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)).inter
    (convex_iInter fun _ => convex_halfPlane _ _ _)).inter
    (convex_iInter fun _ => convex_halfPlane _ _ _)

private noncomputable def cover : Set Plane := polygon edges

/-- The point lies below the two final cuts. -/
private def BelowCuts (p : Plane) : Prop :=
  p 1 ≤ (tangent (-0.1956)).1 * p 0 + 0.563571383 ∧ p 1 ≤ (tangent (-0.1892)).1 * p 0 + 0.563408537

private theorem Trimmed.subset_cover {K : Set Plane} (h : Trimmed K)
    (hcut : ∀ p ∈ K, BelowCuts p) : K ⊆ cover := by
  intro p hp
  obtain ⟨⟨q, hq, hqs⟩, e, he, hes⟩ := h.placed.exists_contacts
  have hq₁ := (h.placed.inHexagon hq).right
  have hq₂ := h.contact_right hq hqs
  have he₁ := (h.placed.inHexagon he).left
  have he₂ := h.contact_left he hes
  have hpq := h.placed.adm.unit p hp q hq
  have hpe := h.placed.adm.unit p hp e he
  have hH := h.placed.inHexagon hp
  obtain ⟨hx, hy⟩ := hH.abs_le_one
  have rx := r_mul hx
  have ry := r_mul hy
  have hb := r_bounds
  have hC := (h.placed.adm.along_le hp _).trans h.cornerC
  have hE := (h.placed.adm.along_le hp _).trans h.cornerE
  rw [(along_corners p).1] at hC
  rw [(along_corners p).2.1] at hE
  have m₀ := mul_le_mul_of_nonneg_right hb.2 (by linarith [hH.left] : 0 ≤ 1 + p 0)
  have m₁ := mul_le_mul_of_nonneg_right hb.2 (by linarith [hH.right] : 0 ≤ 1 - p 0)
  have hu₀ : p 1 ≤ 0.5773502692 * p 0 + 0.5773502692 := by linarith [hH.upper₀]
  have hu₁ : p 1 ≤ -0.5773502692 * p 0 + 0.5773502692 := by linarith [hH.upper₁]
  have hl₀ : -0.5773502692 * p 0 + -0.5773502692 ≤ p 1 := by linarith [hH.lower₀]
  have hl₁ : 0.5773502692 * p 0 + -0.5773502692 ≤ p 1 := by linarith [hH.lower₁]
  refine ⟨abs_le.2 ⟨hH.left, hH.right⟩, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact hu₀
    iterate 5
      exact below_of_right hpq (by norm_num) hqs hq₁ hq₂ (by norm_num [tangent])
        (by norm_num [edges, tangent])
    · exact (hcut p hp).1
    · exact (hcut p hp).2
    iterate 12
      exact below_of_left hpe (by norm_num) hes he₁ he₂ (by norm_num [tangent])
        (by norm_num [edges, tangent])
    · exact hu₁
  · norm_num [s, c] at hC hE
    fin_cases i
    · exact hl₀
    · exact hl₁
    · norm_num [edges]
      linarith
    · norm_num [edges]
      linarith

/-! ## Bounding the defect from three points -/

private noncomputable def s₀ : ℝ := 480 / 6409
private noncomputable def c₀ : ℝ := 6391 / 6409

/-- The coordinate of `p` along the unit vector at angle `π/6`. -/
private noncomputable def side (p : Plane) : ℝ := 3 * r / 2 * p 0 + p 1 / 2

private theorem along_neg_add_two (t : ℝ) (p : Plane) :
    along (-t + 2 * Real.pi / 3) p =
      Real.cos t * along (2 * Real.pi / 3) p + Real.sin t * side p := by
  rw [along_two, along, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, trig_two.1,
    trig_two.2, side]
  ring

/-- The contact `q` on the lower right side bounds the support function near angle zero. -/
private theorem Placed.supp_neg_ge {K : Set Plane} (h : Placed K) {q : Plane} (hq : q ∈ K)
    (hside : q 1 = r * (q 0 - 1)) {t : ℝ} (hs : 0 ≤ Real.sin t)
    (hc : 3 * r * Real.sin t ≤ Real.cos t) :
    1 - Real.cos t / 2 + Real.sin t * (3 * r / 2 - 2 + r * (2 * q 0 + 1)) ≤ supp K (-t) := by
  have hbound : supp K (-t + Real.pi) ≤
      Real.cos t / 2 - Real.sin t * (3 * r / 2 - 2 + r * (2 * q 0 + 1)) := by
    apply h.adm.supp_le
    intro x hx
    have h₁ := unit_form_le (h.adm.unit q hq x hx) (a := 3 * r / 2) (b := -1 / 2)
      (by linear_combination 9 / 4 * r_sq)
    have h₂ := (h.inHexagon hx).left
    have h₃ := mul_le_mul_of_nonneg_left h₁ hs
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hc)
    rw [along_add_pi, along, Real.cos_neg, Real.sin_neg]
    rw [hside] at h₃
    linear_combination 2 * h₃ + h₄
  rw [h.adm.supp_add_pi] at hbound
  linarith

private theorem Placed.supp_neg_add_four_ge {K : Set Plane} (h : Placed K) {e : Plane}
    (he : e ∈ K) (hside : e 1 = r * (-e 0 - 1)) (t : ℝ) :
    Real.cos t / 2 - Real.sin t * (r * (2 * e 0 + 1 / 2)) ≤ supp K (-t + 4 * Real.pi / 3) := by
  have h₁ := h.adm.along_le he (-t + 4 * Real.pi / 3)
  rw [along, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, trig_four.1,
    trig_four.2, hside] at h₁
  linear_combination h₁ - 3 / 2 * Real.cos t * (e 0 + 1) * r_sq

/-- A point `p` of the set and the upper left side of the hexagon bound the support function
between their two directions. -/
private theorem Placed.supp_neg_add_two_ge {K : Set Plane} (h : Placed K) {p : Plane}
    (hp : p ∈ K) {t : ℝ} (hs : 0 ≤ Real.sin t) (hc : c₀ / s₀ * Real.sin t ≤ Real.cos t) :
    1 - Real.cos t / 2 + Real.sin t *
      (c₀ / s₀ / 2 - 1 / s₀ + c₀ / s₀ * along (2 * Real.pi / 3) p + side p) ≤
        supp K (-t + 2 * Real.pi / 3) := by
  have hbound : supp K (-t + 2 * Real.pi / 3 + Real.pi) ≤ Real.cos t / 2 - Real.sin t *
      (c₀ / s₀ / 2 - 1 / s₀ + c₀ / s₀ * along (2 * Real.pi / 3) p + side p) := by
    apply h.adm.supp_le
    intro x hx
    have h₁ := unit_form_le (h.adm.unit p hp x hx) (a := -c₀ / 2 + s₀ * (3 * r) / 2)
      (b := c₀ * (3 * r) / 2 + s₀ / 2) (by
        have : c₀ ^ 2 + s₀ ^ 2 = 1 := by norm_num [c₀, s₀]
        linear_combination this + (c₀ ^ 2 + s₀ ^ 2) * (9 / 4) * r_sq)
    have h₂ : c₀ * along (2 * Real.pi / 3) p + s₀ * side p - 1 ≤
        c₀ * along (2 * Real.pi / 3) x + s₀ * side x := by
      rw [along_two, along_two, side, side]
      linarith
    have h₃ : c₀ / s₀ * along (2 * Real.pi / 3) p + side p - 1 / s₀ ≤
        c₀ / s₀ * along (2 * Real.pi / 3) x + side x := by
      norm_num [c₀, s₀] at h₂ ⊢
      linarith
    have h₄ := h.adm.sub_one_le hx (2 * Real.pi / 3)
    rw [h.side₁] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₃ hs
    have h₆ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.2 hc)
    rw [along_add_pi, along_neg_add_two]
    linear_combination h₅ + h₆
  rw [h.adm.supp_add_pi] at hbound
  linarith

private theorem integral_trig (a b A B C : ℝ) :
    ∫ t in a..b, (A + B * Real.cos t + C * Real.sin t) =
      A * (b - a) + B * (Real.sin b - Real.sin a) - C * (Real.cos b - Real.cos a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => A * t + B * Real.sin t - C * Real.cos t)
    (fun t _ => by
      have h : HasDerivAt (fun t => A * t + B * Real.sin t - C * Real.cos t)
          (A * 1 + B * Real.cos t - C * -Real.sin t) t :=
        (((hasDerivAt_id t).const_mul A).add ((Real.hasDerivAt_sin t).const_mul B)).sub
          ((Real.hasDerivAt_cos t).const_mul C)
      exact h.congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private noncomputable def tilt (q e : Plane) : ℝ :=
  3 * r / 2 - 2 + r * (2 * q 0 - 2 * e 0 + 1 / 2)

/-- The integral of the defect from `-0.16` to zero is at least the sum of the integrals of the two
lower bounds, which are used from zero to `0.07` and from `0.07` to `0.16`. -/
private theorem Placed.integral_ge {K : Set Plane} (h : Placed K) {p q e : Plane} (hp : p ∈ K)
    (hq : q ∈ K) (he : e ∈ K) (hqs : q 1 = r * (q 0 - 1)) (hes : e 1 = r * (-e 0 - 1)) :
    -0.01 - Real.sin 0.07 * (1 / 2 + along (2 * Real.pi / 3) p) +
      (1 - Real.cos 0.07) * (c₀ / s₀ / 2 - 1 / s₀ + c₀ / s₀ * along (2 * Real.pi / 3) p) +
      along (2 * Real.pi / 3) p * Real.sin 0.16 +
      (1 - Real.cos 0.16) * (tilt q e + side p) ≤
        ∫ t in (0 : ℝ)..0.16, defect K (-t) := by
  set P := along (2 * Real.pi / 3) p
  set W := tilt q e + side p with hW
  have hcont : Continuous fun t : ℝ => defect K (-t) := h.adm.continuous_defect.comp continuous_neg
  have hr₁ : 3 * r ≤ 1.74 := by linarith [r_bounds.2]
  have hsin {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 0.16) : 0 ≤ Real.sin t ∧ Real.sin t ≤ t :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_gt_three]), Real.sin_le h₀⟩
  have hlow {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 0.16) :
      1 + Real.sin t * tilt q e ≤ supp K (-t) + supp K (-t + 4 * Real.pi / 3) := by
    obtain ⟨hs₀, hs₁⟩ := hsin h₀ h₁
    have h₂ := Real.one_sub_sq_div_two_le_cos (x := t)
    have h₃ := h.supp_neg_ge hq hqs hs₀ (by
      nlinarith [mul_le_mul hr₁ hs₁ hs₀ (by norm_num)])
    have h₄ := h.supp_neg_add_four_ge he hes t
    rw [tilt]
    linarith
  have hfirst : ∫ t in (0 : ℝ)..0.07, (1 / 2 + -1 / 2 * Real.cos t +
      (W + (c₀ / s₀ / 2 - 1 / s₀ + c₀ / s₀ * P)) * Real.sin t) ≤
        ∫ t in (0 : ℝ)..0.07, defect K (-t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hcont.intervalIntegrable _ _)
    rintro t ⟨h₀, h₁⟩
    have h₂ := hlow h₀ (by linarith)
    obtain ⟨hs₀, hs₁⟩ := hsin h₀ (by linarith)
    have h₃ := Real.one_sub_sq_div_two_le_cos (x := t)
    have h₄ := h.supp_neg_add_two_ge hp hs₀ (by norm_num [c₀, s₀]; nlinarith)
    rw [defect]
    linarith
  have hsecond : ∫ t in (0.07 : ℝ)..0.16, (-1 / 2 + P * Real.cos t + W * Real.sin t) ≤
      ∫ t in (0.07 : ℝ)..0.16, defect K (-t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hcont.intervalIntegrable _ _)
    rintro t ⟨h₀, h₁⟩
    have h₂ := hlow (by linarith) h₁
    have h₃ := h.adm.along_le hp (-t + 2 * Real.pi / 3)
    rw [along_neg_add_two] at h₃
    rw [defect]
    linarith
  rw [integral_trig] at hfirst hsecond
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 0.07)
    (hcont.intervalIntegrable 0.07 0.16)]
  rw [Real.sin_zero, Real.cos_zero] at hfirst
  linarith

/-- The numerical bounds for the trigonometric values in `Placed.integral_ge`. -/
private theorem trig_bounds :
    Real.sin 0.07 ≤ 0.07 - 0.07 ^ 3 / 6 + 0.07 ^ 5 / 100 ∧ 1 - Real.cos 0.07 ≤ 0.07 ^ 2 / 2 ∧
      0.16 - 0.16 ^ 3 / 6 ≤ Real.sin 0.16 ∧
      0.16 ^ 2 / 2 - 0.16 ^ 4 * (5 / 96) ≤ 1 - Real.cos 0.16 := by
  have h₁ := (abs_le.1 (Real.sin_bound (x := 0.07) (by norm_num [abs_le]))).2
  have h₂ := Real.one_sub_sq_div_two_le_cos (x := 0.07)
  have h₃ := Real.sin_ge_sub_cube (x := 0.16) (by norm_num)
  have h₄ := (abs_le.1 (Real.cos_bound (x := 0.16) (by norm_num [abs_le]))).2
  rw [abs_of_pos (by norm_num)] at h₁ h₄
  exact ⟨by linarith, by linarith, h₃, by linarith⟩

/-- A point above one of the final cuts makes the integral of the defect from `-0.16` to zero
positive. -/
private theorem Trimmed.integral_neg {K : Set Plane} (h : Trimmed K) {p : Plane} (hp : p ∈ K)
    (hcut : ¬BelowCuts p) : ∫ t in (0 : ℝ)..(-0.16), defect K t < 0 := by
  obtain ⟨⟨q, hq, hqs⟩, e, he, hes⟩ := h.placed.exists_contacts
  have hM := h.placed.integral_ge hp hq he hqs hes
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm] at hM
  suffices 0 < -0.01 - Real.sin 0.07 * (1 / 2 + along (2 * Real.pi / 3) p) +
      (1 - Real.cos 0.07) * (c₀ / s₀ / 2 - 1 / s₀ + c₀ / s₀ * along (2 * Real.pi / 3) p) +
      along (2 * Real.pi / 3) p * Real.sin 0.16 +
      (1 - Real.cos 0.16) * (tilt q e + side p) by linarith
  have hpq := below_tangent (h.placed.adm.unit p hp q hq) (t := -0.2288) (by norm_num)
  have hpe := below_tangent (h.placed.adm.unit p hp e he) (t := 0.0806) (by norm_num)
  have hq₂ := h.contact_right hq hqs
  have he₂ := h.contact_left he hes
  have hH := h.placed.inHexagon hp
  have hP : along (2 * Real.pi / 3) p ≤ 1 / 2 :=
    (h.placed.adm.along_le hp _).trans h.placed.side₁.le
  obtain ⟨hx, hy⟩ := hH.abs_le_one
  have rx := r_mul hx
  have ry := r_mul hy
  have rq := r_mul (h.placed.inHexagon hq).abs_le_one.1
  have re := r_mul (h.placed.inHexagon he).abs_le_one.1
  have hb := r_bounds
  rw [hqs] at hpq
  rw [hes] at hpe
  obtain ⟨t₁, t₂, t₃, t₄⟩ := trig_bounds
  have hPeq : along (2 * Real.pi / 3) p = -p 0 / 2 + 3 / 2 * (r * p 1) := by
    rw [along_two]
    ring
  have hWeq : tilt q e + side p = 2 * r - 2 + 2 * (r * q 0) - 2 * (r * e 0) +
      3 / 2 * (r * p 0) + p 1 / 2 := by
    rw [tilt, side]
    ring
  norm_num [tangent] at hpq hpe
  have hcut' : (tangent (-0.1956)).1 * p 0 + 0.563571383 < p 1 ∨
      (tangent (-0.1892)).1 * p 0 + 0.563408537 < p 1 := by
    rw [BelowCuts, not_and_or, not_le, not_le] at hcut
    exact hcut
  norm_num [tangent] at hcut'
  have hP₀ : 0.4 ≤ along (2 * Real.pi / 3) p := by
    rw [hPeq]
    rcases hcut' with hcut' | hcut' <;> linarith
  have hW₀ : 0 ≤ tilt q e + side p := by
    rw [hWeq]
    rcases hcut' with hcut' | hcut' <;> linarith
  have m₁ := mul_le_mul_of_nonneg_right t₁ (by linarith : 0 ≤ 1 / 2 + along (2 * Real.pi / 3) p)
  have m₂ := mul_le_mul_of_nonpos_right t₂ (by norm_num [c₀, s₀]; linarith :
    c₀ / s₀ / 2 - 1 / s₀ + c₀ / s₀ * along (2 * Real.pi / 3) p ≤ 0)
  have m₃ := mul_le_mul_of_nonneg_left t₃ (by linarith : 0 ≤ along (2 * Real.pi / 3) p)
  have m₄ := mul_le_mul_of_nonneg_right t₄ hW₀
  refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (add_le_add (sub_le_sub_left m₁ _) m₂) m₃) m₄)
  rw [hPeq, hWeq]
  norm_num [c₀, s₀]
  rcases hcut' with hcut' | hcut' <;> linarith

/-! ## Universality of the cover -/

private theorem belowCuts_of_top {K : Set Plane} (h : Placed K)
    (hA : supp K (Real.pi / 2 - slant) ≤ 1 / 2) : ∀ p ∈ K, BelowCuts p := by
  intro p hp
  have h₁ := (h.adm.along_le hp _).trans hA
  have hH := h.inHexagon hp
  rw [(along_corners p).2.2.2] at h₁
  have h₂ := r_mul hH.abs_le_one.1
  have h₃ := r_bounds
  have h₄ := hH.upper₀
  norm_num [s, c] at h₁
  norm_num at h₃
  constructor <;> norm_num [tangent] <;> linarith

private theorem belowCuts_of_right {K : Set Plane} (h : Placed K)
    (hC : supp K (-Real.pi / 6 - slant) ≤ 1 / 2) : ∀ p ∈ K, BelowCuts p := by
  intro p hp
  obtain ⟨⟨q, hq, hqs⟩, _⟩ := h.exists_contacts
  have hpq := h.adm.unit p hp q hq
  have h₁ := (h.inHexagon hq).right
  have h₂ := h.contact_right' hq hqs hC
  constructor <;>
    exact below_of_right hpq (by norm_num) hqs h₁ h₂ (by norm_num [tangent])
      (by norm_num [tangent])

/-- One of the set and its mirror image lies below the final cuts and in the cover. Otherwise both
are trimmed and have a point above a cut, and the integrals of the defect from zero to `-0.16` and
to `0.16` have opposite signs. -/
private theorem Trimmed.exists_subset_cover {K : Set Plane} (h : Trimmed K) :
    ∃ e : Plane ≃ᵢ Plane, e '' K ⊆ cover := by
  have hid (hcut : ∀ p ∈ K, BelowCuts p) : ∃ e : Plane ≃ᵢ Plane, e '' K ⊆ cover :=
    ⟨IsometryEquiv.refl _, by
      rw [show (IsometryEquiv.refl Plane) '' K = K from image_id K]
      exact h.subset_cover hcut⟩
  obtain ⟨hm, hs, hd⟩ := h.placed.reflect
  rcases h.placed.adm.supp_le_or (-Real.pi / 2 - slant) with hE | hA
  swap
  · rw [show -Real.pi / 2 - slant + Real.pi = Real.pi / 2 - slant by ring] at hA
    exact hid (belowCuts_of_top h.placed hA)
  rcases h.placed.adm.supp_le_or (-Real.pi / 6 - slant) with hC | hC
  · exact hid (belowCuts_of_right h.placed hC)
  rw [show -Real.pi / 6 - slant + Real.pi = 2 * Real.pi / 3 - (slant - Real.pi / 6) by ring,
    ← hs] at hC
  rw [show -Real.pi / 2 - slant = 2 * Real.pi / 3 - (slant + 7 * Real.pi / 6) by ring, ← hs] at hE
  have hm' : Trimmed (mirror (2 * Real.pi / 3) '' K) := ⟨hm, hC, hE⟩
  by_cases hcut : ∀ p ∈ K, BelowCuts p
  · exact hid hcut
  by_cases hcut' : ∀ p ∈ mirror (2 * Real.pi / 3) '' K, BelowCuts p
  · exact ⟨(mirror (2 * Real.pi / 3)).toIsometryEquiv, hm'.subset_cover hcut'⟩
  push Not at hcut hcut'
  obtain ⟨p, hp, hpc⟩ := hcut
  obtain ⟨p', hp', hpc'⟩ := hcut'
  have h₁ := h.integral_neg hp hpc
  have h₂ := hm'.integral_neg hp' hpc'
  simp only [hd] at h₂
  rw [intervalIntegral.integral_comp_neg, neg_zero, neg_neg, intervalIntegral.integral_symm] at h₂
  rcases h.placed.sign with hsign | hsign
  · linarith [hsign (-0.16)]
  · linarith [hsign 0.16]

private theorem area_cover_mem : planarArea cover ∈ admissibleCoverAreas := by
  have h₀ : (0 : Plane) ∈ cover := by
    refine ⟨by norm_num, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> norm_num [edges, tangent]
  refine ⟨cover, vrecica1981ConstantWidthOneSuffices_holds cover ⟨0, h₀⟩ (convex_polygon edges)
    fun K hK => ?_, rfl⟩
  obtain ⟨e₁, h₁⟩ := (admissible_of_constantWidth hK).exists_placed
  obtain ⟨e₂, h₂⟩ := h₁.exists_trimmed
  obtain ⟨e₃, h₃⟩ := h₂.exists_subset_cover
  refine ⟨(e₁.trans e₂).trans e₃, ?_⟩
  rw [image_image, image_image] at h₃
  exact h₃

/-! ## The area of the cover -/

/-- The abscissas that separate the vertical strips, near the vertices of the cover. -/
private noncomputable def cutPoint : Fin 24 → ℝ :=
  ![-0.5, -0.359691, -0.121807, -0.110082, -0.09827, -0.086501, -0.074613, -0.062631, -0.011377,
    0, 0.011735, 0.023508, 0.035189, 0.046688, 0.058007, 0.069232, 0.080444, 0.091556, 0.102567,
    0.113473, 0.124275, 0.135008, 0.372406, 0.5]

/-- The indices of the upper and the lower boundary line used in each strip. -/
private def stripSides : Fin 23 → Fin 21 × Fin 4 :=
  ![(0, 2), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 1), (9, 1),
    (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1),
    (20, 1), (20, 3)]

/-- The open region between two lines over a closed interval. -/
private def trapezoid (a b : ℝ) (lo hi : ℝ × ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => lo.1 * x + lo.2) (fun x => hi.1 * x + hi.2) (Icc a b)

private theorem volume_trapezoid_le {a b A : ℝ} {lo hi : ℝ × ℝ} (hab : a ≤ b)
    (ha : lo.1 * a + lo.2 ≤ hi.1 * a + hi.2) (hb : lo.1 * b + lo.2 ≤ hi.1 * b + hi.2)
    (hA : (b - a) * ((hi.1 - lo.1) * (a + b) / 2 + (hi.2 - lo.2)) ≤ A) :
    volume (trapezoid a b lo hi) ≤ ENNReal.ofReal A := by
  have hle : ∀ x ∈ Icc a b, lo.1 * x + lo.2 ≤ hi.1 * x + hi.2 := by
    rintro x ⟨hx₁, hx₂⟩
    rcases le_total lo.1 hi.1 with h | h
    · linarith [mul_le_mul_of_nonneg_left hx₁ (sub_nonneg.2 h)]
    · linarith [mul_le_mul_of_nonneg_left hx₂ (sub_nonneg.2 h)]
  have hc (l : ℝ × ℝ) : Continuous fun x : ℝ => l.1 * x + l.2 := by fun_prop
  rw [trapezoid, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (hc lo).integrableOn_Icc (hc hi).integrableOn_Icc measurableSet_Icc hle,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_eq_of_le ?_ hA
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (hi.1 - lo.1) * (x ^ 2 / 2) + (hi.2 - lo.2) * x)
    (fun x _ => by
      have h : HasDerivAt (fun x => (hi.1 - lo.1) * (x ^ 2 / 2) + (hi.2 - lo.2) * x)
          ((hi.1 - lo.1) * ((2 : ℕ) * x ^ (2 - 1) / 2) + (hi.2 - lo.2) * 1) x :=
        (((hasDerivAt_pow 2 x).div_const 2).const_mul _).add ((hasDerivAt_id x).const_mul _)
      exact h.congr_deriv (by simp only [Pi.sub_apply]; norm_num; ring))
    (((hc hi).sub (hc lo)).intervalIntegrable _ _)]
  ring

/-- The strips over the closed intervals between consecutive separating abscissas. The bounding
lines are moved apart by `1e-8`, so that the open regions contain the boundary of the cover. -/
private noncomputable def strip (i : Fin 23) : Set (ℝ × ℝ) :=
  trapezoid (cutPoint i.castSucc) (cutPoint i.succ)
    ((edges.2 (stripSides i).2).1, (edges.2 (stripSides i).2).2 - 0.00000001)
    ((edges.1 (stripSides i).1).1, (edges.1 (stripSides i).1).2 + 0.00000001)

private noncomputable def stripArea : Fin 23 → ℝ :=
  ![0.08203749, 0.208554701, 0.011967892, 0.012213523, 0.012323204, 0.012601619, 0.012855287,
    0.056610329, 0.01291565, 0.013320029, 0.013227907, 0.012988624, 0.012652028, 0.012321992,
    0.012088446, 0.011942102, 0.011703186, 0.011464908, 0.011224279, 0.010986584, 0.010785769,
    0.204576528, 0.072729803]

private theorem strip_left (i : Fin 23) :
    (edges.2 (stripSides i).2).1 * cutPoint i.castSucc + (edges.2 (stripSides i).2).2 ≤
      (edges.1 (stripSides i).1).1 * cutPoint i.castSucc + (edges.1 (stripSides i).1).2 := by
  fin_cases i <;> norm_num [cutPoint, stripSides, edges, tangent, Fin.castSucc,
    Fin.castAdd, Fin.castLE, Fin.succ]

private theorem strip_right (i : Fin 23) :
    (edges.2 (stripSides i).2).1 * cutPoint i.succ + (edges.2 (stripSides i).2).2 ≤
      (edges.1 (stripSides i).1).1 * cutPoint i.succ + (edges.1 (stripSides i).1).2 := by
  fin_cases i <;> norm_num [cutPoint, stripSides, edges, tangent, Fin.castSucc,
    Fin.castAdd, Fin.castLE, Fin.succ]

private theorem strip_area (i : Fin 23) :
    (cutPoint i.succ - cutPoint i.castSucc) *
      (((edges.1 (stripSides i).1).1 - (edges.2 (stripSides i).2).1) *
        (cutPoint i.castSucc + cutPoint i.succ) / 2 +
        ((edges.1 (stripSides i).1).2 - (edges.2 (stripSides i).2).2 + 0.00000002)) ≤
      stripArea i := by
  fin_cases i <;> norm_num [cutPoint, stripSides, stripArea, edges, tangent,
    Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]

private theorem volume_strip_le (i : Fin 23) :
    volume (strip i) ≤ ENNReal.ofReal (stripArea i) := by
  have h₁ := strip_left i
  have h₂ := strip_right i
  have h₃ := strip_area i
  have h₀ : cutPoint i.castSucc ≤ cutPoint i.succ := by
    fin_cases i <;> norm_num [cutPoint, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
  refine volume_trapezoid_le h₀ ?_ ?_ (le_of_eq_of_le ?_ h₃)
  · linarith
  · linarith
  · ring

/-- If no strip contained the point, then by induction all separating abscissas would be at most its
abscissa, and the last strip would contain it. -/
private theorem cover_subset_strips : cover ⊆ {p | (p 0, p 1) ∈ ⋃ i, strip i} := by
  rintro p ⟨hx, hu, hl⟩
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  have hstrip : ∃ i : Fin 23, p 0 ∈ Icc (cutPoint i.castSucc) (cutPoint i.succ) := by
    by_contra! hnone
    have hall (j : Fin 24) : cutPoint j ≤ p 0 := by
      induction j using Fin.induction with
      | zero =>
        change (-0.5 : ℝ) ≤ p 0
        linarith
      | succ i hi => exact (lt_of_not_ge fun hle => hnone i ⟨hi, hle⟩).le
    refine hnone (Fin.last 22) ⟨hall _, ?_⟩
    change p 0 ≤ (0.5 : ℝ)
    linarith
  obtain ⟨i, hi⟩ := hstrip
  refine mem_iUnion.2 ⟨i, hi, ?_, ?_⟩
  · change (edges.2 (stripSides i).2).1 * p 0 + ((edges.2 (stripSides i).2).2 - 0.00000001) < p 1
    linarith [hl (stripSides i).2]
  · change p 1 < (edges.1 (stripSides i).1).1 * p 0 + ((edges.1 (stripSides i).1).2 + 0.00000001)
    linarith [hu (stripSides i).1]

private theorem area_cover_le : planarArea cover ≤ ENNReal.ofReal 0.8440935944 := by
  have hmeasure := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)
  calc
    planarArea cover ≤ volume {p : Plane | (p 0, p 1) ∈ ⋃ i, strip i} :=
      measure_mono cover_subset_strips
    _ = volume (⋃ i, strip i) := hmeasure.measure_preimage_equiv _
    _ ≤ ∑ i, volume (strip i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ENNReal.ofReal (stripArea i) := Finset.sum_le_sum fun i _ => volume_strip_le i
    _ = ENNReal.ofReal (∑ i, stripArea i) := (ENNReal.ofReal_sum_of_nonneg fun i _ => by
      fin_cases i <;> norm_num [stripArea]).symm
    _ ≤ ENNReal.ofReal 0.8440935944 := by
      apply ENNReal.ofReal_le_ofReal
      norm_num [stripArea, Fin.sum_univ_succ]

@[expose] public noncomputable section

/-- **Statement of Gibbs's upper bound.** This proposition states that the Lebesgue universal
covering constant, the infimum of the areas of the nonempty convex sets in the Euclidean plane that
contain a congruent copy of every nonempty convex planar set of diameter $1$, is at most
$0.8440935944$. -/
def gibbs2018UpperBound : Prop :=
  lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal 0.8440935944

/-- **Gibbs's upper bound for Lebesgue's covering problem.** The Lebesgue universal covering
constant, the infimum of the areas of the nonempty convex sets in the Euclidean plane that contain a
congruent copy of every nonempty convex planar set of diameter $1$, is at most $0.8440935944$.

Source: Gibbs, An Upper Bound for Lebesgue's Covering Problem (2018). -/
theorem gibbs2018UpperBound_holds : gibbs2018UpperBound :=
  (sInf_le area_cover_mem).trans area_cover_le

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
