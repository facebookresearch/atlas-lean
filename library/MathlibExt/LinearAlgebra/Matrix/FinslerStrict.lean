/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Finsler's strict lemma

A real symmetric pencil has a positive-definite member precisely when its constant form is
positive on every nonzero null vector of the direction form. There is no sign or nonsingularity
hypothesis on the direction form.

## Main results

* `Matrix.exists_posDef_add_smul_iff`: the strict form of Finsler's lemma.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n]

private def quad (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ A *ᵥ x

private theorem quad_continuous (A : Matrix n n ℝ) : Continuous (quad A) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private theorem quad_scale (A : Matrix n n ℝ) (s : ℝ) (x : n → ℝ) :
    quad A (s • x) = s ^ 2 * quad A x := by
  simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

private theorem quad_shift (A : Matrix n n ℝ) (x y : n → ℝ) (s : ℝ) :
    quad A (x + s • y) = quad A x + s * (x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x) + s ^ 2 * quad A y := by
  simp only [quad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]; ring

private theorem quad_zero (A : Matrix n n ℝ) : quad A 0 = 0 := by simp [quad]

private theorem quad_neg (B : Matrix n n ℝ) (x : n → ℝ) : quad (-B) x = -quad B x := by
  rw [quad, neg_mulVec, dotProduct_neg]; rfl

-- A minimum of A/B on B > 0 cannot escape through a null direction: after normalization, the
-- sublevel set of the ratio through any feasible point is compact and stays away from B = 0.
private theorem best_positive_direction (A B : Matrix n n ℝ)
    (h : ∀ x ≠ 0, quad B x = 0 → 0 < quad A x) (hp : ∃ p, 0 < quad B p) :
    ∃ u, quad B u = 1 ∧ ∀ x, 0 < quad B x → quad A u * quad B x ≤ quad A x := by
  let a := quad A
  let b := quad B
  have normed (x) (hx : 0 < b x) : ∃ z : n → ℝ,
      ‖z‖ = 1 ∧ 0 < b z ∧ a z / b z = a x / b x := by
    have hx0 : x ≠ 0 := by intro e; simp only [e, b, quad_zero, lt_self_iff_false] at hx
    have hn := norm_pos_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx0, ?_, ?_⟩
    · change 0 < quad B _
      rw [quad_scale]; exact mul_pos (sq_pos_of_pos (inv_pos.mpr hn)) hx
    · change quad A _ / quad B _ = _
      rw [quad_scale, quad_scale, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn.ne'))]
  obtain ⟨p, hp⟩ := hp
  obtain ⟨s, hs, hbs, -⟩ := normed p hp
  let k := a s / b s
  let C := Metric.sphere (0 : n → ℝ) 1 ∩ {x | 0 ≤ b x} ∩ {x | a x ≤ k * b x}
  have hco : IsCompact C := ((isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (quad_continuous B))).inter_right
      (isClosed_le (quad_continuous A) (continuous_const.mul (quad_continuous B)))
  have hsc : s ∈ C := ⟨⟨by simpa [Metric.mem_sphere] using hs, hbs.le⟩,
    by dsimp [k]; rw [div_mul_cancel₀ _ hbs.ne']⟩
  have hbpos (x) (hx : x ∈ C) : 0 < b x := by
    refine hx.1.2.lt_of_ne fun hz ↦ ?_
    have hx0 : x ≠ 0 := by intro he; simpa [he, Metric.mem_sphere] using hx.1.1
    have hn := h x hx0 hz.symm
    have hle : a x ≤ k * b x := hx.2
    rw [← hz, mul_zero] at hle
    exact (not_lt_of_ge hle) hn
  obtain ⟨w, hw, hmin⟩ := hco.exists_isMinOn ⟨s, hsc⟩
    ((quad_continuous A).continuousOn.div (quad_continuous B).continuousOn
      (fun x hx ↦ (hbpos x hx).ne'))
  have hwpos := hbpos w hw
  let u := (Real.sqrt (b w))⁻¹ • w
  have hsquare : (Real.sqrt (b w))⁻¹ ^ 2 = (b w)⁻¹ := by rw [inv_pow, Real.sq_sqrt hwpos.le]
  have hau : quad A u = a w / b w := by
    dsimp only [u]; rw [quad_scale, hsquare]; exact inv_mul_eq_div _ _
  refine ⟨u, ?_, fun x hx ↦ ?_⟩
  · dsimp only [u]; rw [quad_scale, hsquare]; exact inv_mul_cancel₀ hwpos.ne'
  · rw [hau, ← le_div_iff₀ hx]
    obtain ⟨z, hzn, hbz, heq⟩ := normed x hx
    change a w / b w ≤ a x / b x
    rw [← heq]
    by_cases hlow : a z ≤ k * b z
    · exact hmin ⟨⟨by simpa [Metric.mem_sphere] using hzn, hbz.le⟩, hlow⟩
    · exact (hmin hsc).trans ((le_div_iff₀ hbz).mpr (le_of_not_ge hlow))

-- Rotate a pair with B-values +1 and -1 to two null directions. The sum of their A-values
-- scales by the same positive factor under that rotation.
private theorem opposite_directions (A B : Matrix n n ℝ)
    (h : ∀ x ≠ 0, quad B x = 0 → 0 < quad A x) {u v : n → ℝ}
    (hu : quad B u = 1) (hv : quad B v = -1) : 0 < quad A u + quad A v := by
  let m := (u ⬝ᵥ B *ᵥ v + v ⬝ᵥ B *ᵥ u) / 2
  let r := Real.sqrt (m ^ 2 + 1)
  let s := m + r
  have hr : r ^ 2 = m ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs : s ^ 2 = 1 + s * (2 * m) := by dsimp only [s]; nlinarith only [hr]
  have hm : u ⬝ᵥ B *ᵥ v + v ⬝ᵥ B *ᵥ u = 2 * m := by dsimp [m]; ring
  have hz : quad B (u + s • v) = 0 := by rw [quad_shift, hu, hv, hm, hs]; ring
  have hz' : quad B (v + (-s) • u) = 0 := by
    rw [quad_shift, hv, hu, add_comm (v ⬝ᵥ _) _, hm]; nlinarith only [hs]
  have hn : u + s • v ≠ 0 := by
    intro he
    have e : u = (-s) • v := by simpa using eq_neg_of_add_eq_zero_left he
    rw [e, quad_scale, hv] at hu; nlinarith [sq_nonneg s]
  have hp := h _ hn hz
  have hp' : 0 ≤ quad A (v + (-s) • u) := by
    by_cases he : v + (-s) • u = 0
    · rw [he, quad_zero]
    · exact (h _ he hz').le
  have ht : 0 < (1 + s ^ 2) * (quad A u + quad A v) := by
    rw [quad_shift] at hp hp'
    nlinarith only [hp, hp']
  exact pos_of_mul_pos_right ht (by positivity)

/-- **Finsler’s strict lemma for real symmetric pencils.** For real symmetric matrices $A$ and
$B$ of the same finite size, some $A+tB$ with real $t$ is positive definite if and only if
$x^{\mathsf T}Ax>0$ for every nonzero $x$ satisfying $x^{\mathsf T}Bx=0$. There is no sign or
invertibility assumption on $B$.

Source: T. J. Meijer et al., *A Unified Non-Strict Finsler Lemma*, IEEE Control Systems Letters
8 (2024), 1955–1960, [DOI](https://doi.org/10.1109/LCSYS.2024.3415473), Lemma 1 (S1)–(S2),
p. 1955; read in [arXiv:2403.10306v2](https://arxiv.org/pdf/2403.10306v2), Lemma 1, p. 1.
The empty-index case is included here by vacuity. -/
theorem exists_posDef_add_smul_iff {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∃ t : ℝ, (A + t • B).PosDef) ↔ ∀ x : n → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x := by
  change (∃ t : ℝ, (A + t • B).PosDef) ↔ ∀ x ≠ 0, quad B x = 0 → 0 < quad A x
  have eval (t : ℝ) (x : n → ℝ) : star x ⬝ᵥ (A + t • B) *ᵥ x = quad A x + t * quad B x := by
    simp [quad, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  constructor
  · rintro ⟨t, ht⟩ x hx hz
    simpa only [eval, hz, mul_zero, add_zero] using ht.dotProduct_mulVec_pos hx
  · intro h
    have finish (t : ℝ) (hp : ∀ x, 0 < quad B x → 0 < quad A x + t * quad B x)
        (hn : ∀ x, quad B x < 0 → 0 < quad A x + t * quad B x) : (A + t • B).PosDef := by
      apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hA.add (hB.smul t)))
      intro x hx; rw [eval]
      rcases lt_trichotomy (quad B x) 0 with hb | hb | hb
      · exact hn _ hb
      · simpa [hb] using h x hx hb
      · exact hp _ hb
    let best (B' : Matrix n n ℝ) (u : n → ℝ) :=
      ∀ x, 0 < quad B' x → quad A u * quad B' x ≤ quad A x
    have positive {u t} (hu : best B u) (ht : -quad A u < t) :
        ∀ x, 0 < quad B x → 0 < quad A x + t * quad B x := by
      intro x hx; nlinarith only [hu x hx, mul_pos (by linarith : 0 < quad A u + t) hx]
    have negative {v t} (hv : best (-B) v) (ht : t < quad A v) :
        ∀ x, quad B x < 0 → 0 < quad A x + t * quad B x := by
      intro x hx
      have he := hv x (by rw [quad_neg]; linarith)
      rw [quad_neg] at he
      nlinarith only [he, mul_pos (sub_pos.mpr ht) (neg_pos.mpr hx)]
    have hm : ∀ x ≠ 0, quad (-B) x = 0 → 0 < quad A x := by
      intro x hx he; exact h x hx (by simpa [quad_neg] using he)
    by_cases hp : ∃ u, 0 < quad B u
    · obtain ⟨u, hu, hmin⟩ := best_positive_direction A B h hp
      by_cases hn : ∃ v, 0 < quad (-B) v
      · obtain ⟨v, hv, hmin'⟩ := best_positive_direction A (-B) hm hn
        rw [quad_neg] at hv
        have gap := opposite_directions A B h hu (show quad B v = -1 by linarith)
        exact ⟨_, finish ((quad A v - quad A u) / 2) (positive hmin (by linarith))
          (negative hmin' (by linarith))⟩
      · exact ⟨_, finish (-quad A u + 1) (positive hmin (by linarith))
          (fun x hx ↦ (hn ⟨x, by rw [quad_neg]; linarith⟩).elim)⟩
    · have none (x) (hx : 0 < quad B x) : False := hp ⟨x, hx⟩
      by_cases hn : ∃ v, 0 < quad (-B) v
      · obtain ⟨v, _, hmin⟩ := best_positive_direction A (-B) hm hn
        exact ⟨_, finish (quad A v - 1) (fun x hx ↦ (none x hx).elim) (negative hmin (by linarith))⟩
      · exact ⟨0, finish 0 (fun x hx ↦ (none x hx).elim)
          (fun x hx ↦ (hn ⟨x, by rw [quad_neg]; linarith⟩).elim)⟩

end Matrix
