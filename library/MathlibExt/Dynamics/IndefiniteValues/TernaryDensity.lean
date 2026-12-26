/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.RationalShear
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Dense values in a ternary frame

At a null limit, round the divergent shear parameters to the discrete
subgroup acting integrally in the limiting frame. The normalized parameters
have the same limit. The resulting ray of forms violates the omission
property.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private theorem round_parameters {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hl : Filter.Tendsto t Filter.atTop Filter.atTop) {u : ℝ} (hu : u ≠ 0) (s : ℝ) :
    ∃ m : ℕ → ℤ, Filter.Tendsto (fun n => m n * u / t n) Filter.atTop (nhds s) := by
  let m (n : ℕ) := round (s * t n / u)
  refine ⟨m, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h0 : Filter.Tendsto (fun n => |u| / t n) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hl.inv_tendsto_atTop.const_mul |u|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => dist_nonneg) (fun n => ?_)
  rw [dist_comm, Real.dist_eq]
  have h := ht n
  have he : s - m n * u / t n = (s * t n / u - m n) * u / t n := by
    field_simp
  rw [he, abs_div, abs_of_pos h, abs_mul]
  apply div_le_div_of_nonneg_right _ h.le
  exact mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))

private theorem first_preserved {g : M3} (hd : g.det ≠ 0) (hc : g.col 0 = ![1, 0, 0])
    (A : M3) : pull A g⁻¹ 0 0 = A 0 0 := by
  let e : V3 := Pi.single 0 1
  have he : g.mulVec e = e := by
    unfold e
    rw [Matrix.mulVec_single_one, hc]
    funext i
    fin_cases i <;> simp
  have he' : g⁻¹.mulVec e = e := by
    conv => lhs; arg 2; rw [← he]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  have h := quadForm_congr A g⁻¹ e
  rw [he'] at h
  simpa [e, quadForm, pull] using h

private theorem discrete_obstruction {g : M3} {τ : ℝ} (hτ : τ ≠ 0) (hd : g.det ≠ 0)
    (hc : g.col 0 = ![1, 0, 0]) (ha : Approached τ g)
    {u : ℝ} (hu : u ≠ 0)
    (h : ∀ n : ℤ, ∃ γ : M3, Change γ ∧ shear (n * u) * g = g * γ) : False := by
  obtain ⟨f, hf, h'⟩ := ha
  let A (n : ℕ) := pull (gram (f n)) g⁻¹
  have hc' : Continuous (fun x => pull (gram x) g⁻¹) := by unfold gram pull; fun_prop
  have hl : Filter.Tendsto A Filter.atTop (nhds J) := by
    have ht := (hc'.tendsto g).comp hf
    rw [gram, pull_cancel _ hd] at ht
    exact ht
  have hs (n : ℕ) : (A n).IsSymm := IsSymm_congr _ _ (gram_symm _)
  have hdet (n : ℕ) : (A n).det = 1 := by
    have he := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (h' n).1
    rw [show A n = pull (gram (f n)) g⁻¹ from rfl, det_pull, gram_det, he,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← mul_pow, mul_inv_cancel₀ hd, one_pow]
  have hn (n : ℕ) : A n ≠ pencil (A n 2 2) := by
    intro he
    have h0 : A n 0 0 = 0 := by rw [he]; rfl
    exact (h' n).2.1 ((first_preserved hd hc _).symm.trans h0)
  obtain ⟨φ, t, σ, -, ht, ht', hσ, hh⟩ := shear_limits hl hs hdet hn
  apply not_omits_ray hσ hτ hd
  intro b hb
  obtain ⟨s, hlim⟩ := hh b hb
  obtain ⟨m, hm⟩ := round_parameters ht ht' hu s
  have hp : Continuous (fun X => pull X g) := by unfold pull; fun_prop
  apply (isClosed_omits τ).mem_of_tendsto
    ((hp.tendsto _).comp (hlim (fun n => m n * u) hm))
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨γ, hγ, he⟩ := h (m n)
  change Omits τ (pull (pull (A (φ n)) (shear (m n * u))) g)
  rw [← pull_mul, he, pull_mul]
  have he' : pull (A (φ n)) g = gram (f (φ n)) := by
    dsimp [A]
    rw [← pull_mul, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hd), pull_one]
  rw [he']
  exact (h' _).2.2.change hγ

/-- If the real frame `g` is invertible and its Gram matrix admits an
independent rational-linear image, then the values of `2xz - y²` on the
integer combinations of its columns are dense in the real line. -/
theorem dense_ternary {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g)) :
    Dense (Set.range fun z : Z3 => quadForm (gram g) (realCol z)) := by
  by_contra h
  obtain ⟨τ, hτ, ho⟩ := omits_of_not_dense h
  obtain ⟨f, hd, hc, ha⟩ := null_limit hg hi hτ ho
  obtain ⟨y, hy, hyc, hya, u, hu, he⟩ := discrete_shear hτ hd hc ha
  exact discrete_obstruction hτ hy hyc hya hu he

end MathlibExt.Dynamics.IndefiniteValues
