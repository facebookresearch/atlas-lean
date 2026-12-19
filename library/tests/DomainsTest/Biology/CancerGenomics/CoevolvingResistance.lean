/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CoevolvingResistance
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-! Tests for the cancer therapy models with co-evolving resistance.

Under the hypotheses of the model:

* the equilibria of the reduced field `f̃(·, a)` are, for `ε ≠ 0`, exactly the points
  `(u, h⋆(u))` with `a = a⋆(u)` (`reducedField_eq_zero_iff`), as the module's conventions state;
* the full field is `k(n)` times the reduced field off the cemetery line, and vanishes on it, which
  is a line of equilibria of the full system;
* the cemetery line consists of curable states, and curable states lie in `n ≥ 0`.

The models `b₀(u) = K - 2 cosh u`, `b₁(u) = e^{-u}`, `c ≡ 1`, `k(n) = n` satisfy the hypotheses
H1–H4 for every `K`. Their critical dose is `a⋆(u) = e^{2u} - 1`, increasing, so the dose range
`[0, 1]` is hyperbolic, its feasible traits form the single interval `[0, log 2 / 2]`, and both
endpoints are stable nodes, at the doses `0` and `1`: a component of node type, with equilibria at
the tumour sizes `h⋆(u) = K - 2 e^u`. With `K = 4` they are positive, so the hypotheses of the
wanted controllable-sets theorem can all hold together, with a component to which its node-type
part applies. With `K = -1` they are below the cemetery line, which is why the theorem's
full-system clauses ask the curve `Ω` to lie in `n > 0`.
-/

open Set Filter Topology
open scoped ContDiff
open Domains.Biology.CancerGenomics.CoevolvingResistance

namespace DomainsTest.Biology.CancerGenomics.CoevolvingResistance

namespace Model

variable {M : Model}

/-- The selection gradient is `b₀'(u) - a b₁'(u) - c'(u) n`. -/
theorem selectionGradient_eq (hM : M.Hypotheses) (a : ℝ) (x : ℝ × ℝ) :
    M.selectionGradient a x =
      deriv M.b₀ x.1 - a * deriv M.b₁ x.1 - deriv M.c x.1 * x.2 := by
  have h₀ := (hM.contDiff_b₀.differentiable (by simp)) x.1
  have h₁ := (hM.contDiff_b₁.differentiable (by simp)) x.1
  have hc := (hM.contDiff_c.differentiable (by simp)) x.1
  unfold Model.selectionGradient Model.growth
  exact ((h₀.hasDerivAt.sub (h₁.hasDerivAt.const_mul a)).sub
    (hc.hasDerivAt.mul_const x.2)).deriv

/-- Under H1, `k(0) = 0`. -/
theorem k_zero (hM : M.Hypotheses) : M.k 0 = 0 := by
  have : (0 : ℝ) ∈ M.k ⁻¹' {0} := by rw [hM.k_preimage_zero]; rfl
  simpa using this

/-- Under H1, `k̃` does not vanish. -/
theorem kTilde_ne_zero (hM : M.Hypotheses) (n : ℝ) : M.kTilde n ≠ 0 := by
  unfold Model.kTilde
  rcases eq_or_ne n 0 with rfl | hn
  · rw [dslope_same]; exact hM.deriv_k_zero_pos.ne'
  · rw [dslope_of_ne _ hn, slope_def_field, k_zero hM, sub_zero, sub_zero]
    refine div_ne_zero (fun hk => hn ?_) hn
    have : n ∈ M.k ⁻¹' {0} := hk
    rwa [hM.k_preimage_zero] at this

/-- Under H2 and H3, the denominator of `a⋆` is negative. -/
theorem criticalDose_denom_neg (hM : M.Hypotheses) (u : ℝ) :
    deriv M.b₁ u * M.c u - M.b₁ u * deriv M.c u < 0 := by
  have h := hM.deriv_b₁_div_lt u
  have hb := hM.b₁_pos u
  have hc := hM.c_pos u
  rw [div_lt_div_iff₀ hb hc] at h
  linarith

/-- **Equilibria of the reduced system.** With `ε ≠ 0`, `f̃(x, a) = 0` exactly when `a = a⋆(u)`
and `x = (u, h⋆(u))`, for `x = (u, n)`. -/
theorem reducedField_eq_zero_iff (hM : M.Hypotheses) {ε : ℝ} (hε : ε ≠ 0) (a : ℝ)
    (x : ℝ × ℝ) :
    M.reducedField ε a x = 0 ↔ a = M.criticalDose x.1 ∧ x = M.equilibrium x.1 := by
  obtain ⟨u, n⟩ := x
  have hc := (hM.c_pos u).ne'
  have hden := (criticalDose_denom_neg hM u).ne
  have hk := kTilde_ne_zero hM n
  simp only [Model.reducedField, selectionGradient_eq hM, Model.equilibrium, Model.criticalLevel,
    Model.landscape, Model.growth, Model.criticalDose, Prod.mk_eq_zero, Prod.mk.injEq,
    true_and, mul_eq_zero, hε, false_or, div_eq_zero_iff, hk, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    have hn : n = (M.b₀ u - a * M.b₁ u) / M.c u := by field_simp; linarith
    subst hn
    have ha : a = (deriv M.b₀ u * M.c u - M.b₀ u * deriv M.c u) /
        (deriv M.b₁ u * M.c u - M.b₁ u * deriv M.c u) := by
      rw [eq_div_iff hden]
      field_simp at h1
      linear_combination -h1
    exact ⟨ha, by rw [← ha]⟩
  · rintro ⟨ha, hn⟩
    subst hn
    rw [← ha]
    have haD : a * (deriv M.b₁ u * M.c u - M.b₁ u * deriv M.c u) =
        deriv M.b₀ u * M.c u - M.b₀ u * deriv M.c u := by
      rw [ha, div_mul_cancel₀ _ hden]
    constructor
    · field_simp
      linear_combination -haD
    · field_simp
      ring

/-- The equilibrium with trait `u` is an equilibrium of `f̃(·, a⋆(u))`. -/
theorem reducedField_equilibrium (hM : M.Hypotheses) (ε u : ℝ) :
    M.reducedField ε (M.criticalDose u) (M.equilibrium u) = 0 := by
  rcases eq_or_ne ε 0 with rfl | hε
  · have hc := (hM.c_pos u).ne'
    simp [Model.reducedField, Model.equilibrium, Model.criticalLevel, Model.landscape,
      Model.growth, mul_div_cancel₀ _ hc]
  · exact (reducedField_eq_zero_iff hM hε _ _).2 ⟨rfl, rfl⟩

/-- Off the cemetery line the full field is `k(n)` times the reduced field (proof of Lemma 1 of
the source). -/
theorem field_eq_smul_reducedField (hM : M.Hypotheses) (ε a : ℝ) {x : ℝ × ℝ} (hn : x.2 ≠ 0) :
    M.field ε a x = M.k x.2 • M.reducedField ε a x := by
  have hk : M.k x.2 ≠ 0 := fun hk => hn (by
    have : x.2 ∈ M.k ⁻¹' {0} := hk
    rwa [hM.k_preimage_zero] at this)
  simp only [Model.field, Model.reducedField, Model.kTilde, dslope_of_ne _ hn, slope_def_field,
    k_zero hM, sub_zero, Prod.smul_mk, smul_eq_mul]
  ext
  · simp only; ring
  · simp only; field_simp

/-- The cemetery line is a line of equilibria of the full system. -/
theorem field_of_mem_cemetery (hM : M.Hypotheses) (ε a : ℝ) {x : ℝ × ℝ} (hx : x ∈ cemetery) :
    M.field ε a x = 0 := by
  obtain ⟨u, n⟩ := x
  change n = 0 at hx
  subst hx
  simp [Model.field, k_zero hM]

end Model

/-- Every state of the cemetery line is curable. -/
example (M : Model) (ε aMin aMax : ℝ) {x : ℝ × ℝ} (hx : x ∈ cemetery) :
    x ∈ M.curableSet ε aMin aMax :=
  ⟨(show x.2 = 0 from hx).symm.le, x, MathlibExt.Analysis.Control.self_mem_reachableSet _ _ x, hx⟩

/-- Curable states belong to the state space `n ≥ 0` of the full system, although the reduced
system runs on the whole plane: a state with `n < 0` is not curable, even when the reduced system
reaches the cemetery line from it. -/
example (M : Model) (ε aMin aMax : ℝ) {x : ℝ × ℝ} (hx : x.2 < 0) :
    x ∉ M.curableSet ε aMin aMax :=
  fun h => absurd h.1 (not_le.2 hx)

/-- The model `b₀(u) = K - 2 cosh u`, `b₁(u) = e^{-u}`, `c ≡ 1`, `k(n) = n`. -/
noncomputable def coshModel (K : ℝ) : Model where
  b₀ u := K - 2 * Real.cosh u
  b₁ u := Real.exp (-u)
  c _ := 1
  k n := n

variable (K : ℝ)

theorem coshModel_hasDerivAt_b₀ (u : ℝ) :
    HasDerivAt (coshModel K).b₀ (-(2 * Real.sinh u)) u := by
  show HasDerivAt (fun u => K - 2 * Real.cosh u) _ u
  simpa using ((Real.hasDerivAt_cosh u).const_mul 2).const_sub K

theorem coshModel_hasDerivAt_b₁ (u : ℝ) :
    HasDerivAt (coshModel K).b₁ (-Real.exp (-u)) u := by
  show HasDerivAt (fun u => Real.exp (-u)) _ u
  simpa using (hasDerivAt_neg u).exp

theorem coshModel_deriv_c (u : ℝ) : deriv (coshModel K).c u = 0 := deriv_const u 1

/-- The landscape of `coshModel K`: `h(u, a) = K - 2 cosh u - a e^{-u}`, with derivative
`-2 sinh u + a e^{-u}` in `u`. -/
theorem coshModel_hasDerivAt_landscape (a u : ℝ) :
    HasDerivAt (fun v => (coshModel K).landscape v a)
      (-(2 * Real.sinh u) - a * -Real.exp (-u)) u := by
  have : (fun v => (coshModel K).landscape v a) =
      fun v => (coshModel K).b₀ v - a * (coshModel K).b₁ v := by
    funext v; simp [Model.landscape, Model.growth, coshModel]
  rw [this]
  exact (coshModel_hasDerivAt_b₀ K u).sub ((coshModel_hasDerivAt_b₁ K u).const_mul a)

/-- The critical dose of `coshModel K` is `a⋆(u) = e^{2u} - 1`, whatever `K`. -/
theorem coshModel_criticalDose :
    (coshModel K).criticalDose = fun u => Real.exp (2 * u) - 1 := by
  funext u
  rw [Model.criticalDose, (coshModel_hasDerivAt_b₀ K u).deriv,
    (coshModel_hasDerivAt_b₁ K u).deriv, coshModel_deriv_c]
  have he : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hneg : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
  simp only [coshModel, Real.sinh_eq, hneg, he]
  have := Real.exp_pos u
  field_simp
  ring

/-- `coshModel K` satisfies the hypotheses H1–H4, for every `K`. -/
theorem coshModel_hypotheses : (coshModel K).Hypotheses where
  contDiff_b₀ := contDiff_const.sub (contDiff_const.mul Real.contDiff_cosh)
  contDiff_b₁ := Real.contDiff_exp.comp contDiff_neg
  contDiff_c := contDiff_const
  c_pos _ := one_pos
  contDiff_k := contDiff_id
  k_preimage_zero := by ext n; simp [coshModel]
  deriv_k_zero_pos := by
    have : deriv (coshModel K).k 0 = 1 := deriv_id 0
    rw [this]; exact one_pos
  b₁_pos _ := Real.exp_pos _
  deriv_b₁_neg u := by
    rw [(coshModel_hasDerivAt_b₁ K u).deriv]; exact neg_neg_of_pos (Real.exp_pos _)
  deriv_b₁_div_lt u := by
    rw [(coshModel_hasDerivAt_b₁ K u).deriv, coshModel_deriv_c]
    have := Real.exp_pos (-u)
    simp only [coshModel, neg_div, div_self this.ne', zero_div]
    norm_num
  finite_critical a := by
    refine Set.Subsingleton.finite fun u hu v hv => ?_
    change deriv (fun v => (coshModel K).landscape v a) u = 0 at hu
    change deriv (fun v => (coshModel K).landscape v a) v = 0 at hv
    rw [(coshModel_hasDerivAt_landscape K a _).deriv] at hu hv
    -- a critical point `u` has `a = e^{2u} - 1`
    have key : ∀ w, -(2 * Real.sinh w) - a * -Real.exp (-w) = 0 → Real.exp (2 * w) = a + 1 := by
      intro w hw
      have he : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [← Real.exp_add]; ring_nf
      rw [Real.sinh_eq, Real.exp_neg] at hw
      have := Real.exp_pos w
      rw [he]
      field_simp at hw
      linarith
    have := Real.exp_injective ((key u hu).trans (key v hv).symm)
    linarith
  tendsto_landscape a ha := by
    refine tendsto_atBot_mono (fun u => ?_)
      (tendsto_atBot_add_const_left _ (K - 1) (tendsto_neg_atTop_atBot.comp
        tendsto_norm_cocompact_atTop))
    have hcosh : |u| + 1 ≤ 2 * Real.cosh u := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.add_one_le_exp |u|, Real.exp_pos (-|u|)]
    have := Real.exp_pos (-u)
    simp only [Model.landscape, Model.growth, coshModel, div_one, Function.comp_apply,
      Real.norm_eq_abs]
    nlinarith

/-- `a⋆(u) = e^{2u} - 1` has derivative `2 e^{2u}`. -/
theorem coshModel_deriv_criticalDose (u : ℝ) :
    deriv (coshModel K).criticalDose u = 2 * Real.exp (2 * u) := by
  rw [coshModel_criticalDose]
  simp [mul_comm]

/-- The dose range `[0, 1]` is hyperbolic for `coshModel K`: `a⋆` is strictly increasing. -/
theorem coshModel_isHyperbolicRange : (coshModel K).IsHyperbolicRange 0 1 := fun u _ => by
  rw [coshModel_deriv_criticalDose]; positivity

/-- The feasible traits of `[0, 1]` form the interval `[0, log 2 / 2]`. -/
theorem coshModel_feasibleTraits :
    (coshModel K).feasibleTraits 0 1 = Icc 0 (Real.log 2 / 2) := by
  ext u
  simp only [Model.feasibleTraits, coshModel_criticalDose, mem_preimage, mem_Icc,
    sub_nonneg, tsub_le_iff_right]
  rw [Real.one_le_exp_iff, show (1 : ℝ) + 1 = 2 by norm_num, ← Real.le_log_iff_exp_le two_pos]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The feasible traits of `[0, 1]` form one connected component, whose endpoints are stable
nodes at the doses `0` and `1`: a component of node type, as in the node-type part of the wanted
controllable-sets theorem. -/
example : connectedComponentIn ((coshModel K).feasibleTraits 0 1) 0 = Icc 0 (Real.log 2 / 2) ∧
    (coshModel K).criticalDose 0 = 0 ∧ (coshModel K).criticalDose (Real.log 2 / 2) = 1 ∧
    0 < deriv (coshModel K).criticalDose 0 ∧
    0 < deriv (coshModel K).criticalDose (Real.log 2 / 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coshModel_feasibleTraits]
    exact isPreconnected_Icc.connectedComponentIn ⟨le_rfl, by positivity⟩
  · simp [coshModel_criticalDose]
  · rw [coshModel_criticalDose]
    simp only
    rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log two_pos]
    norm_num
  · rw [coshModel_deriv_criticalDose]; positivity
  · rw [coshModel_deriv_criticalDose]; positivity

/-- The equilibria of `coshModel K` have tumour size `h⋆(u) = K - 2 e^u`. -/
theorem coshModel_criticalLevel (u : ℝ) :
    (coshModel K).criticalLevel u = K - 2 * Real.exp u := by
  rw [Model.criticalLevel, coshModel_criticalDose]
  have he : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  simp only [Model.landscape, Model.growth, coshModel, div_one, Real.cosh_eq, Real.exp_neg, he]
  have := Real.exp_pos u
  field_simp
  ring

/-- On the feasible traits `[0, log 2 / 2]` of `[0, 1]`, `2 ≤ 2 e^u < 4`. -/
theorem coshModel_exp_bounds {u : ℝ} (hu : u ∈ (coshModel K).feasibleTraits 0 1) :
    2 ≤ 2 * Real.exp u ∧ 2 * Real.exp u < 4 := by
  rw [coshModel_feasibleTraits] at hu
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp_iff.2 hu.1
  have h2 : Real.exp u < Real.exp (Real.log 2) :=
    Real.exp_lt_exp.2 (hu.2.trans_lt (by linarith [Real.log_pos one_lt_two]))
  rw [Real.exp_log two_pos] at h2
  constructor <;> linarith

/-- With `K = 4`, the equilibria of the node-type component lie above the cemetery line, at the
positive tumour sizes `h⋆(u) = 4 - 2 e^u`. -/
example (u : ℝ) (hu : u ∈ (coshModel 4).feasibleTraits 0 1) :
    0 < (coshModel 4).criticalLevel u := by
  rw [coshModel_criticalLevel]
  linarith [(coshModel_exp_bounds 4 hu).2]

/-- With `K = -1`, the model still satisfies the hypotheses and has the same node-type component,
but its equilibria lie below the cemetery line, at `h⋆(u) = -1 - 2 e^u ≤ -3`. For a small
evolutionary rate its curve `Ω`, which follows the graphs of `h(·, 0)` and `h(·, 1)` over the
component (both at most `-3` there), lies in `n < 0`, where `k(n) < 0` reverses the full fields
relative to the reduced ones. So the full-system clauses of the wanted theorem need `Ω` to lie in
`n > 0`, not only to avoid the cemetery line. -/
example (u : ℝ) (hu : u ∈ (coshModel (-1)).feasibleTraits 0 1) :
    (coshModel (-1)).criticalLevel u ≤ -3 ∧ (coshModel (-1)).k (-1) < 0 := by
  rw [coshModel_criticalLevel]
  exact ⟨by linarith [(coshModel_exp_bounds (-1) hu).1], by norm_num [coshModel]⟩

end DomainsTest.Biology.CancerGenomics.CoevolvingResistance
