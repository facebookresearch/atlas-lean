/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Closure
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed

/-!
# The Mach cone of a supersonic point source

For a point source moving at speed `v` in a medium with wave speed `c`, the wavefronts are
spheres centred on the x-axis. When `c < v`, they lie in a closed solid cone with half-angle
`α` satisfying `sin α = c / v`, meet its boundary in contact circles, and the boundary minus
its vertex is the union of those circles. When `v ≤ c`, the spheres are nested, strictly
inside for `v < c` and meeting only at the origin for `v = c`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 51-1 and 51-2,
https://www.feynmanlectures.caltech.edu/I_51.html. Figure 51–1 and Eq. (51.1) give the supersonic
cone and its half-angle. The source does not prove the contact-circle coordinate formulas or the
nesting and single-point intersection for `v ≤ c`.
-/

open Set

private lemma rho_continuous :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt (p 1 ^ 2 + p 2 ^ 2)) := by
  fun_prop

private lemma dist_sq_centre (p : EuclideanSpace ℝ (Fin 3)) (v s : ℝ) :
    dist p (WithLp.toLp 2 ![-v * s, 0, 0]) ^ 2 =
      (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [dist_eq_norm, Real.norm_eq_abs, sq_abs, sub_eq_add_neg, add_assoc]

private lemma sphere_eq (p : EuclideanSpace ℝ (Fin 3)) (c v s : ℝ) (hcs : 0 ≤ c * s) :
    p ∈ Metric.sphere (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s) ↔
    (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = (c * s) ^ 2 := by
  rw [Metric.mem_sphere, ← pow_left_inj₀ dist_nonneg hcs two_ne_zero, dist_sq_centre]

private lemma dist_centres (v s' s : ℝ) (hv : 0 < v) (hle : s' ≤ s) :
    dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) = v * (s - s') := by
  have hr := mul_nonneg hv.le (sub_nonneg.mpr hle)
  rw [← pow_left_inj₀ dist_nonneg hr two_ne_zero, dist_sq_centre]
  simp [sub_eq_neg_add, mul_add]

private lemma eq_zero_of_rho (p : EuclideanSpace ℝ (Fin 3)) (h0 : p 0 = 0)
    (hρ : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = 0) : p = 0 := by
  rw [Real.sqrt_eq_zero (by positivity), sq_add_sq_eq_zero] at hρ
  ext i
  fin_cases i <;> simp [h0, hρ.1, hρ.2]

private lemma tan_vals (α c v : ℝ) (hv : 0 < v) (hvc : 0 < v ^ 2 - c ^ 2)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hsin : Real.sin α = c / v) :
    0 < Real.tan α ∧ Real.tan α = c / Real.sqrt (v ^ 2 - c ^ 2) ∧
    Real.tan α ^ 2 * (v ^ 2 - c ^ 2) = c ^ 2 := by
  have hlo : -(Real.pi / 2) ≤ α := (neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hα.1.le
  have htan : Real.tan α = c / Real.sqrt (v ^ 2 - c ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_eq_sqrt_one_sub_sin_sq hlo hα.2.le, hsin,
      div_pow, one_sub_div (pow_ne_zero 2 hv.ne'), Real.sqrt_div hvc.le, Real.sqrt_sq hv.le,
      div_div_div_cancel_right₀ hv.ne']
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2, htan, ?_⟩
  rw [htan, div_pow, Real.sq_sqrt hvc.le, div_mul_cancel₀ _ hvc.ne']

private lemma isClosed_cone (t : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} := by
  rw [ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le rho_continuous (by fun_prop))

private lemma exists_outside_of_cone (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ht : 0 < t)
    (hρ : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * t) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : EuclideanSpace ℝ (Fin 3),
      -q 0 * t < Real.sqrt (q 1 ^ 2 + q 2 ^ 2) ∧ dist q p < ε := by
  -- Increasing only the x-coordinate keeps the radius fixed, even at the vertex.
  refine ⟨p + PiLp.single 2 0 (ε / 2), ?_, ?_⟩
  · simpa [PiLp.single_apply, hρ] using
      mul_lt_mul_of_pos_right (neg_lt_neg (lt_add_of_pos_right (p 0) (half_pos hε))) ht
  · rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε

private lemma frontier_cone (t : ℝ) (ht : 0 < t) :
    frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t}
    = {p | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * t} := by
  -- For positive slope the radial bound already implies `p 0 ≤ 0`.
  have hside : {p : EuclideanSpace ℝ (Fin 3) | Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t}
      ⊆ {p | p 0 ≤ 0} := fun p hp =>
    neg_nonneg.mp (nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans hp) ht)
  rw [ofPred_and, inter_eq_self_of_subset_right hside, ofPred_and,
    inter_eq_self_of_subset_right (fun p hp => hside (le_of_eq hp))]
  refine Subset.antisymm (frontier_le_subset_eq rho_continuous (by fun_prop)) ?_
  intro p hp
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (le_of_eq hp), Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨q, hqlt, hqdist⟩ := exists_outside_of_cone p t ht hp ε hε
  exact ⟨q, hqlt.not_ge, (dist_comm p q).trans_lt hqdist⟩

-- On the wavefront, completing the square shows that the gap between the squared radii
-- is nonnegative and vanishes precisely in the contact plane.
private lemma sphere_eq_gap {x rSq c v s t : ℝ} (hvc : 0 < v ^ 2 - c ^ 2)
    (ht : t ^ 2 * (v ^ 2 - c ^ 2) = c ^ 2) :
    (x + v * s) ^ 2 + rSq = (c * s) ^ 2 ↔
      ((-x * t) ^ 2 - rSq) * (v ^ 2 - c ^ 2) = (x * v + s * (v ^ 2 - c ^ 2)) ^ 2 := by
  constructor
  · intro h
    linear_combination x ^ 2 * ht - (v ^ 2 - c ^ 2) * h
  · intro h
    apply mul_right_cancel₀ hvc.ne'
    linear_combination x ^ 2 * ht - h

private lemma sphere_subset_cone {c v s t : ℝ} (hcs : 0 ≤ c * s) (hlen : c * s ≤ v * s)
    (hvc : 0 < v ^ 2 - c ^ 2) (ht : 0 < t) (ht2 : t ^ 2 * (v ^ 2 - c ^ 2) = c ^ 2) :
    Metric.sphere (WithLp.toLp 2 ![-v * s, 0, 0] : EuclideanSpace ℝ (Fin 3)) (c * s) ⊆
      {p | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} := by
  intro p hp
  have hsph := (sphere_eq p c v s hcs).mp hp
  have hsq : (p 0 + v * s) ^ 2 ≤ (c * s) ^ 2 :=
    (le_add_of_nonneg_right (by positivity)).trans_eq hsph
  have hx := (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hcs)
  have hp0 := nonpos_of_add_le_left (hx.trans hlen)
  refine ⟨hp0, (Real.sqrt_le_left (mul_nonneg (neg_nonneg.mpr hp0) ht.le)).mpr ?_⟩
  have hgap := (sphere_eq_gap hvc ht2).mp hsph
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((sq_nonneg _).trans_eq hgap.symm) hvc)

private lemma cone_circle_eq {x c v s t : ℝ} (hx : x = -(v ^ 2 - c ^ 2) * s / v)
    (ht : t = c / Real.sqrt (v ^ 2 - c ^ 2)) :
    -x * t = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := by
  rw [hx, ht]
  calc
    _ = c * s * ((v ^ 2 - c ^ 2) / Real.sqrt (v ^ 2 - c ^ 2)) / v := by ring
    _ = _ := by rw [Real.div_sqrt]

private lemma sonic_inter (c v s' s : ℝ) (hc : 0 < c)
    (hs' : 0 < s') (hss : s' < s) (hv_eq : v = c) :
    Metric.sphere (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3)) (c * s') ∩
      Metric.sphere (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s) = ({0} : Set _) := by
  subst v
  ext p
  rw [mem_inter_iff, sphere_eq p c c s' (mul_pos hc hs').le,
    sphere_eq p c c s (mul_pos hc (hs'.trans hss)).le, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hlin : p 0 * (2 * c * (s - s')) = 0 := by linear_combination h₂ - h₁
    have hp0 := (mul_eq_zero.mp hlin).resolve_right
      (mul_pos (mul_pos zero_lt_two hc) (sub_pos.mpr hss)).ne'
    apply eq_zero_of_rho p hp0
    rw [Real.sqrt_eq_zero (by positivity)]
    simpa [hp0] using h₁
  · rintro rfl
    simp

namespace MathlibExt.Physics

/-- A point source moves at constant speed `v > 0` in a medium with wave speed `c > 0`.
At time `-s`, for `s > 0`, its position is `(-v * s, 0, 0)`, so its wavefront at time zero
is the Euclidean sphere `S s` with that centre and radius `c * s`.
For a point `p = (x, y, z)`, write `ρ p = sqrt (y² + z²)` for its distance from the x-axis.

If `c < v` and `0 < α < π / 2` with `sin α = c / v`, every wavefront lies in the closed
solid cone `K = {p | p 0 ≤ 0 ∧ ρ p ≤ -p 0 * tan α}`. Each wavefront meets its boundary
in precisely the circle `C s`, in the plane `x = -(v² - c²) * s / v` and with positive
radius `c * s * sqrt (v² - c²) / v`. The boundary of `K` excluding its vertex is the
envelope of the family: exactly the union of these contact circles for `s > 0`.

If `v ≤ c`, then for `0 < s' < s` the sphere `S s'` lies in the closed ball bounded by
`S s`. It lies in the open ball when `v < c`; when `v = c`, the two spheres intersect
exactly at the origin.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 51-1 and 51-2,
https://www.feynmanlectures.caltech.edu/I_51.html. Figure 51–1 and Eq. (51.1) give the supersonic
cone and its half-angle. The source does not prove the contact-circle coordinate formulas or the
nesting and single-point intersection for `v ≤ c`. -/
public theorem machCone_of_pointSource {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    let centre : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s => WithLp.toLp 2 ![-v * s, 0, 0]
    let S : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun s => Metric.sphere (centre s) (c * s)
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p => Real.sqrt (p 1 ^ 2 + p 2 ^ 2)
    (c < v → ∀ α : ℝ, α ∈ Ioo 0 (Real.pi / 2) → Real.sin α = c / v →
      let K : Set (EuclideanSpace ℝ (Fin 3)) :=
        {p | p 0 ≤ 0 ∧ ρ p ≤ -p 0 * Real.tan α}
      let R : ℝ → ℝ := fun s => c * s * Real.sqrt (v ^ 2 - c ^ 2) / v
      let C : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
        fun s => {p | p 0 = -(v ^ 2 - c ^ 2) * s / v ∧ ρ p = R s}
      IsClosed K ∧
      frontier K = {p | p 0 ≤ 0 ∧ ρ p = -p 0 * Real.tan α} ∧
      (∀ s : ℝ, 0 < s → S s ⊆ K ∧ 0 < R s ∧ S s ∩ frontier K = C s) ∧
      frontier K \ {0} = ⋃ (s : ℝ) (_hs : 0 < s), C s) ∧
    (v ≤ c → ∀ s' s : ℝ, 0 < s' → s' < s →
      S s' ⊆ Metric.closedBall (centre s) (c * s) ∧
      (v < c → S s' ⊆ Metric.ball (centre s) (c * s)) ∧
      (v = c → S s' ∩ S s = {0}))
    := by
  intro centre S ρ
  constructor
  · intro hcv α hα hsin K R C
    have hvc := sub_pos.mpr ((sq_lt_sq₀ hc.le hv.le).mpr hcv)
    obtain ⟨htan_pos, htan_eq, htan_sq⟩ := tan_vals α c v hv hvc hα hsin
    have hfront : frontier K = {p | p 0 ≤ 0 ∧ ρ p = -p 0 * Real.tan α} :=
      frontier_cone (Real.tan α) htan_pos
    have circle_subset (s : ℝ) (hs : 0 < s) : C s ⊆ frontier K \ {0} := by
      rw [hfront]
      rintro p ⟨hp0, hpρ⟩
      have hx : p 0 < 0 := by
        rw [hp0]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hvc) hs) hv
      refine ⟨⟨hx.le, hpρ.trans (cone_circle_eq hp0 htan_eq).symm⟩, ?_⟩
      rintro rfl
      exact hx.ne rfl
    refine ⟨isClosed_cone _, hfront, ?_, ?_⟩
    · intro s hs
      have hcs := mul_pos hc hs
      refine ⟨sphere_subset_cone hcs.le (mul_le_mul_of_nonneg_right hcv.le hs.le) hvc
        htan_pos htan_sq, div_pos (mul_pos hcs (Real.sqrt_pos.mpr hvc)) hv, ?_⟩
      ext p
      have contact_iff (hpF : p ∈ frontier K) : p ∈ S s ↔ p 0 = -(v ^ 2 - c ^ 2) * s / v := by
        rw [hfront] at hpF
        have hρ : ρ p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
        rw [sphere_eq p c v s hcs.le, ← hρ, sphere_eq_gap hvc htan_sq, hpF.2,
          sub_self, zero_mul, eq_comm, sq_eq_zero_iff, add_eq_zero_iff_eq_neg,
          eq_div_iff hv.ne', neg_mul, mul_comm s]
      constructor
      · rintro ⟨hpS, hpF⟩
        have hp0 := (contact_iff hpF).mp hpS
        rw [hfront] at hpF
        exact ⟨hp0, hpF.2.trans (cone_circle_eq hp0 htan_eq)⟩
      · intro hp
        have hpF := (circle_subset s hs hp).1
        exact ⟨(contact_iff hpF).mpr hp.1, hpF⟩
    · refine Subset.antisymm ?_ (iUnion₂_subset circle_subset)
      rintro p ⟨hpF, hpne⟩
      rw [hfront] at hpF
      obtain ⟨hp0, hpρ⟩ := hpF
      have hx : p 0 < 0 := by
        refine lt_of_le_of_ne hp0 fun heq => hpne (eq_zero_of_rho p heq ?_)
        simpa [heq] using hpρ
      let s := -p 0 * v / (v ^ 2 - c ^ 2)
      have hs : 0 < s := div_pos (mul_pos (neg_pos.mpr hx) hv) hvc
      have hp0eq : p 0 = -(v ^ 2 - c ^ 2) * s / v := by
        dsimp only [s]
        field_simp
      exact mem_iUnion₂.mpr ⟨s, hs, hp0eq, hpρ.trans (cone_circle_eq hp0eq htan_eq)⟩
  · intro hvc s' s hs' hss
    have hdist : dist (centre s') (centre s) = v * (s - s') := dist_centres v s' s hv hss.le
    refine ⟨?_, ?_, sonic_inter c v s' s hc hs' hss⟩
    · refine Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall' ?_)
      rw [hdist, ← le_sub_iff_add_le', ← mul_sub]
      exact mul_le_mul_of_nonneg_right hvc (sub_nonneg.mpr hss.le)
    · intro hlt
      refine Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball' ?_)
      rw [hdist, ← lt_sub_iff_add_lt', ← mul_sub]
      exact mul_lt_mul_of_pos_right hlt (sub_pos.mpr hss)

end MathlibExt.Physics
