/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariant
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldPullback
import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
import MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphism
import MathlibExt.NumberTheory.EvenEllipticFunctionIsPolynomialInWeierstrassP
import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective

/-!
# Multipliers of a complex torus on abscissas

Internal helpers for `MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces`, on complex
numbers `α` that map the lattice of a period pair into itself: the pairs of polynomials that give
the abscissa of `α z` from that of `z` on an elliptic curve over `ℂ` parametrized by the lattice,
their coefficients and reductions at a valuation subring of `ℂ`, and the pairs of polynomials that
compose to multiplication by a power of the characteristic.
-/

noncomputable section

namespace MetaMathlibExt.OrdinaryTraces.Internal

/-! ### Multiplication on a complex torus -/

section CM

open Filter Complex Polynomial
open scoped Topology

variable {L : PeriodPair} {α : ℂ} {n : ℕ}

private lemma analytic_fill (f : ℂ → ℂ) (hf : Meromorphic f) (z : ℂ)
    (ho : 0 ≤ meromorphicOrderAt f z) : AnalyticAt ℂ (toMeromorphicNFOn f Set.univ) z := by
  have hm : MeromorphicOn f Set.univ := fun x _ => hf x
  exact ((hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 ho).congr
    (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm (Set.mem_univ z)).symm

private lemma fill_comp (f : ℂ → ℂ) (hf : Meromorphic f) {g : ℂ → ℂ} {z : ℂ}
    (hg : ContinuousAt g z) (hinj : Function.Injective g) (he : ∀ u, f (g u) = f u)
    (h₁ : 0 ≤ meromorphicOrderAt f z) (h₂ : 0 ≤ meromorphicOrderAt f (g z)) :
    toMeromorphicNFOn f Set.univ (g z) = toMeromorphicNFOn f Set.univ z := by
  have hm : MeromorphicOn f Set.univ := fun x _ => hf x
  have ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hg.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (hinj h)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((analytic_fill f hf _ h₂).continuousAt.continuousWithinAt.tendsto.comp ht)
    (analytic_fill f hf _ h₁).continuousAt.continuousWithinAt.tendsto ?_
  filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z),
    ht.eventually (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (g z)))] with w h h'
  exact h'.trans ((he w).trans h.symm)

private lemma polynomial_of_poles (L : PeriodPair) (f : ℂ → ℂ) (hf : L.IsEllipticFunction f)
    (he : ∀ z, f (-z) = f z) (hord : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) :
    ∃ P : ℂ[X], ∀ z ∉ L.lattice, AnalyticAt ℂ f z → f z = P.eval (L.weierstrassP z) := by
  let g := toMeromorphicNFOn f Set.univ
  have hm : MeromorphicOn f Set.univ := fun x _ => hf.meromorphic x
  have h₀ (z : ℂ) (hz : z ∈ L.lattice) : g z = g 0 := by
    have hh := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (x := (0 : ℂ))
      (g := fun x => x + z) (by fun_prop) (by simp)
    have hcomp : f ∘ (fun x => x + z) = f := funext (hf.periodic ⟨z, hz⟩)
    rw [hcomp, zero_add] at hh
    by_cases h : 0 ≤ meromorphicOrderAt f 0
    · simpa [g] using fill_comp f hf.meromorphic (g := fun x => x + z) (z := 0)
        (by fun_prop) (add_left_injective z) (hf.periodic ⟨z, hz⟩) h (by simpa [← hh])
    · have hne : meromorphicOrderAt f 0 ≠ 0 := ne_of_lt (not_le.mp h)
      have hh' : meromorphicOrderAt f z ≠ 0 := hh ▸ hne
      simp only [g, toMeromorphicNFOn_eq_toMeromorphicNFAt hm (Set.mem_univ _),
        toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hne,
        toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hh']
  have hg : L.IsEllipticFunction g := by
    refine ⟨fun x => (meromorphicNFOn_toMeromorphicNFOn f Set.univ).meromorphicOn x
      (Set.mem_univ x), ?_⟩
    intro l z
    by_cases hz : z ∈ L.lattice
    · rw [h₀ z hz, h₀ _ (L.lattice.add_mem hz l.property)]
    · exact fill_comp f hf.meromorphic (g := fun x => x + l) (by fun_prop)
        (add_left_injective _) (hf.periodic l) (hord z hz)
        (hord _ (by simpa [L.lattice.add_mem_iff_left l.property] using hz))
  have hge : ∀ z, g (-z) = g z := by
    intro z
    by_cases hz : z ∈ L.lattice
    · rw [h₀ z hz, h₀ _ (L.lattice.neg_mem hz)]
    · exact fill_comp f hf.meromorphic (g := fun x => -x) (by fun_prop)
        neg_injective he (hord z hz) (hord _ (by simpa using hz))
  have ha (z : ℂ) (hz : z ∉ L.lattice) := analytic_fill f hf.meromorphic z (hord z hz)
  obtain ⟨P, hP⟩ := MathlibExt.NumberTheory.even_elliptic_function_is_polynomial_in_weierstrass_p
    L g hg hge ha
  refine ⟨P, fun z hz h => Eq.trans ?_ (hP z hz)⟩
  exact tendsto_nhds_unique_of_eventuallyEq h.continuousAt.continuousWithinAt.tendsto
    (ha z hz).continuousAt.continuousWithinAt.tendsto
    (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm

private lemma mul_punctured_zero (hα : α ≠ 0) :
    Tendsto (fun z : ℂ => α * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have h : Continuous fun z : ℂ => α * z := by fun_prop
  refine tendsto_nhdsWithin_iff.2 ⟨(h.tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_ne_zero hα hz

private lemma scaled_pole (L : PeriodPair) :
    Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1) 0 :=
    (continuousAt_id.pow _ |>.mul (L.analyticAt_weierstrassPExcept 0).continuousAt).add
      continuousAt_const
  have hh := hc.continuousWithinAt (s := ({0} : Set ℂ)ᶜ) |>.tendsto
  simp only [zero_pow two_ne_zero, zero_mul, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 (L.lattice.zero_mem) z
  simpa [show z ≠ 0 from hz] using h.symm

private lemma scaled_eval (L : PeriodPair) (P : ℂ[X]) (hd : P.natDegree ≤ n) :
    Tendsto (fun z : ℂ => (z ^ 2) ^ n * P.eval (L.weierstrassP z)) (𝓝[≠] 0) (𝓝 (P.coeff n)) := by
  have h (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      Tendsto (fun z : ℂ => (z ^ 2) ^ n * (P.coeff i * L.weierstrassP z ^ i)) (𝓝[≠] 0)
        (𝓝 (if i = n then P.coeff n else 0)) := by
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h0 : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0)).pow 2)
    have hlim := (tendsto_const_nhds (x := P.coeff i)).mul
      (((scaled_pole L).pow i).mul (h0.pow (n - i)))
    have hval : P.coeff i * (1 ^ i * (0 : ℂ) ^ (n - i)) = if i = n then P.coeff n else 0 := by
      split
      · subst i; simp
      · simp [zero_pow (show n - i ≠ 0 by omega)]
    rw [hval] at hlim
    refine hlim.congr' (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mul_pow, show (z ^ 2) ^ n = (z ^ 2) ^ i * (z ^ 2) ^ (n - i) by
      rw [← pow_add, Nat.add_sub_of_le hle]]
    ring
  have hsum := tendsto_finsetSum (Finset.range (n + 1)) h
  simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_one, ↓reduceIte] at hsum
  refine hsum.congr' (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]

private lemma scaled_eval_degree (L : PeriodPair) (P : ℂ[X])
    (hl : Tendsto (fun z : ℂ => (z ^ 2) ^ n * P.eval (L.weierstrassP z)) (𝓝[≠] 0) (𝓝 1)) :
    P.Monic ∧ P.natDegree = n := by
  have hle : P.natDegree ≤ n := by
    by_contra! h
    have h0 : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0)).pow 2)
    have hh := (h0.pow (P.natDegree - n)).mul hl
    simp only [zero_pow (Nat.sub_ne_zero_of_lt h), zero_mul, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel h.le] at hh
    have he := tendsto_nhds_unique (scaled_eval L P le_rfl) hh
    have hz := leadingCoeff_eq_zero.mp he
    simp [hz] at h
  have hc := tendsto_nhds_unique (scaled_eval L P hle) hl
  have he := le_antisymm hle (le_natDegree_of_ne_zero (show P.coeff n ≠ 0 by rw [hc]; norm_num))
  exact ⟨show P.leadingCoeff = 1 by rw [leadingCoeff, he, hc], he⟩

/-- Multiplication by `α ≠ 0` preserves the lattice of `L`; modulo the lattice, its kernel is
generated by `1 / α`, of order `n`. -/
public structure TorusScalar (L : PeriodPair) (α : ℂ) (n : ℕ) : Prop where
  ne : α ≠ 0
  pos : 0 < n
  stable : ∀ z ∈ L.lattice, α * z ∈ L.lattice
  preimage : ∀ z : ℂ, α * z ∈ L.lattice ↔
    ∃ i ∈ Finset.range n, z - i / α ∈ L.lattice
  period : ∀ i : ℤ, i / α ∈ L.lattice ↔ (n : ℤ) ∣ i

namespace TorusScalar

private def den (L : PeriodPair) (α : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.Ico 1 n, (X - C (L.weierstrassP (i / α)))

private lemma monic_den : (den L α n).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

private lemma degree_den : (den L α n).natDegree = n - 1 := by
  rw [den, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private lemma abscissa_period (L : PeriodPair) {x y : ℂ} (h : x - y ∈ L.lattice) :
    L.weierstrassP x = L.weierstrassP y := by
  have he := L.weierstrassP_add_coe y ⟨_, h⟩
  simpa using he

private lemma double_zero_at_preimage (h : TorusScalar L α n) {z : ℂ} (hz : z ∉ L.lattice)
    (hz' : α * z ∈ L.lattice) :
    (den L α n).eval (L.weierstrassP z) = 0 ∧
      (deriv (fun w => (den L α n).eval (L.weierstrassP w)) z) = 0 := by
  obtain ⟨i, hi, hzi⟩ := (h.preimage z).1 hz'
  have hi0 : i ≠ 0 := fun e => hz (by simpa [e] using hzi)
  have hin := Finset.mem_range.1 hi
  have hi' : i ∈ Finset.Ico 1 n := Finset.mem_Ico.2 ⟨by omega, hin⟩
  have hxi := abscissa_period L hzi
  let f (j : ℕ) : ℂ[X] := X - C (L.weierstrassP (j / α))
  have hei : (f i).eval (L.weierstrassP z) = 0 := by simp [f, hxi]
  have hdiv : f i ∣ den L α n := Finset.dvd_prod_of_mem f hi'
  have hzero : (den L α n).eval (L.weierstrassP z) = 0 := by
    obtain ⟨g, hg⟩ := hdiv
    rw [hg, eval_mul, hei, zero_mul]
  refine ⟨hzero, ?_⟩
  have hdiff : DifferentiableAt ℂ L.weierstrassP z :=
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt
  have hp := (den L α n).hasDerivAt (L.weierstrassP z)
  refine (hp.comp z hdiff.hasDerivAt).deriv.trans ?_
  by_cases h2 : 2 * z ∈ L.lattice
  · rw [L.deriv_weierstrassP, (L.derivWeierstrassP_eq_zero_iff hz).2 h2, mul_zero]
  have hni : (n : ℂ) / α ∈ L.lattice := by
    simpa using (h.period n).2 (dvd_refl _)
  have hj : n - i ∈ (Finset.Ico 1 n).erase i := by
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    intro he
    apply h2
    have hni' : n = i + i := by omega
    rw [show 2 * z = (z - i / α) + (z - i / α) + (n : ℂ) / α by
      rw [hni']; push_cast; ring]
    exact L.lattice.add_mem (L.lattice.add_mem hzi hzi) hni
  have hxj : L.weierstrassP z = L.weierstrassP (↑(n - i) / α) := by
    rw [← L.weierstrassP_neg (↑(n - i) / α)]
    apply abscissa_period
    rw [Nat.cast_sub hin.le, show z - -(((n : ℂ) - i) / α) = z - i / α + n / α by ring]
    exact L.lattice.add_mem hzi hni
  have he : (∏ j ∈ (Finset.Ico 1 n).erase i, f j).eval (L.weierstrassP z) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero hj (by simp [f, hxj])
  have hfac : den L α n = f i * ∏ j ∈ (Finset.Ico 1 n).erase i, f j :=
    (Finset.mul_prod_erase _ f hi').symm
  rw [hfac, derivative_mul, eval_add, eval_mul, eval_mul, hei, he]
  ring

end TorusScalar

namespace TorusScalar

private lemma order_two {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z = 0) (hd : deriv f z = 0) : 2 ≤ meromorphicOrderAt f z := by
  have hn : analyticOrderAt f z ≠ 0 := fun h => (hf.analyticOrderAt_eq_zero.mp h) hz
  have hn' : analyticOrderAt f z ≠ (↑(0 : ℕ) + 1) := fun h =>
    (hf.deriv.analyticOrderAt_eq_zero.mp ((analyticOrderAt_deriv_eq_iff hf hz).mp h)) hd
  rw [hf.meromorphicOrderAt_eq]
  cases h : analyticOrderAt f z with
  | top => simp
  | coe a =>
    rw [h] at hn hn'
    norm_cast at hn hn'
    have h2 : (2 : ℤ) ≤ (a : ℤ) := by omega
    simpa using (WithTop.coe_le_coe.mpr h2)

private lemma eval_analytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (P : ℂ[X]) :
    AnalyticAt ℂ (fun x => P.eval (f x)) z := by
  induction P using Polynomial.induction_on' with
  | add p q ih ig => simp only [eval_add]; exact ih.add ig
  | monomial i a => simp only [eval_monomial]; exact analyticAt_const.mul (hf.pow _)

private lemma eval_mero {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (P : ℂ[X]) :
    MeromorphicAt (fun x => P.eval (f x)) z := by
  induction P using Polynomial.induction_on' with
  | add p q ih ig => simp only [eval_add]; exact ih.add ig
  | monomial i a => simp only [eval_monomial]; exact MeromorphicAt.const a z |>.mul (hf.pow _)

private lemma pole_order (h : TorusScalar L α n) {z : ℂ} (hz : z ∉ L.lattice) :
    0 ≤ meromorphicOrderAt (fun w => α ^ 2 * L.weierstrassP (α * w) *
      (den L α n).eval (L.weierstrassP w)) z := by
  have hd := eval_analytic (L.analyticOnNhd_weierstrassP z hz) (den L α n)
  have han : AnalyticAt ℂ (fun w => α * w) z := by fun_prop
  have hm : MeromorphicAt (L.weierstrassP ∘ (fun w => α * w)) z :=
    (L.meromorphic_weierstrassP _).comp_analyticAt han
  have hc : MeromorphicAt (fun _ => α ^ 2) z := MeromorphicAt.const _ z
  change 0 ≤ meromorphicOrderAt (((fun _ => α ^ 2) * (L.weierstrassP ∘ (fun w => α * w))) *
    (fun w => (den L α n).eval (L.weierstrassP w))) z
  rw [meromorphicOrderAt_mul (hc.mul hm) hd.meromorphicAt, meromorphicOrderAt_mul hc hm,
    meromorphicOrderAt_comp_of_deriv_ne_zero han (by simpa using h.ne)]
  have hc' : 0 ≤ meromorphicOrderAt (fun _ => α ^ 2) z := analyticAt_const.meromorphicOrderAt_nonneg
  by_cases hz' : α * z ∈ L.lattice
  · obtain ⟨he, hd'⟩ := h.double_zero_at_preimage hz hz'
    rw [L.order_weierstrassP _ hz']
    exact le_trans (by norm_num : (0 : WithTop ℤ) ≤ 0 + -2 + 2)
      (add_le_add (add_le_add hc' le_rfl) (order_two hd he hd'))
  · exact add_nonneg (add_nonneg hc' (L.analyticOnNhd_weierstrassP _ hz').meromorphicOrderAt_nonneg)
      hd.meromorphicOrderAt_nonneg

private lemma mul_formula_exists (h : TorusScalar L α n) :
    ∃ P : ℂ[X], ∀ z ∉ L.lattice, α * z ∉ L.lattice →
      α ^ 2 * L.weierstrassP (α * z) * (den L α n).eval (L.weierstrassP z) =
        P.eval (L.weierstrassP z) := by
  let f (z : ℂ) := α ^ 2 * L.weierstrassP (α * z) * (den L α n).eval (L.weierstrassP z)
  have hf : L.IsEllipticFunction f := by
    constructor
    · intro z
      have hm : MeromorphicAt (L.weierstrassP ∘ (fun w => α * w)) z :=
        (L.meromorphic_weierstrassP _).comp_analyticAt (by fun_prop)
      exact ((MeromorphicAt.const (α ^ 2) z).mul hm).mul
        (eval_mero (L.meromorphic_weierstrassP z) _)
    · intro l z
      simp only [f, mul_add, L.weierstrassP_add_coe z l]
      rw [show L.weierstrassP (α * z + α * l) = L.weierstrassP (α * z) from
        L.weierstrassP_add_coe _ ⟨_, h.stable _ l.property⟩]
  have he : ∀ z, f (-z) = f z := by intro z; simp [f, L.weierstrassP_neg]
  obtain ⟨P, hP⟩ := polynomial_of_poles L f hf he (fun _ hz => h.pole_order hz)
  refine ⟨P, fun z hz hz' => hP z hz ?_⟩
  have han : AnalyticAt ℂ (fun w => α * w) z := by fun_prop
  exact (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP _ hz').comp han)).mul
    (eval_analytic (L.analyticOnNhd_weierstrassP _ hz) _)

private lemma near_zero (L : PeriodPair) : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun e => hz' ⟨e, hz⟩

private theorem rational_x (h : TorusScalar L α n) :
    ∃ P D : ℂ[X], P.Monic ∧ P.natDegree = n ∧ D.Monic ∧ D.natDegree = n - 1 ∧
      ∀ z ∉ L.lattice, α * z ∉ L.lattice → P.eval (L.weierstrassP z) =
        L.weierstrassP (α * z) * (C (α ^ 2) * D).eval (L.weierstrassP z) := by
  obtain ⟨P, he⟩ := h.mul_formula_exists
  have hl : Tendsto (fun z : ℂ => (z ^ 2) ^ n * P.eval (L.weierstrassP z)) (𝓝[≠] 0) (𝓝 1) := by
    have hD := scaled_eval L (den L α n) (le_of_eq degree_den)
    have hd : (den L α n).coeff (n - 1) = 1 := degree_den ▸ (show
      (den L α n).coeff (den L α n).natDegree = 1 from monic_den.leadingCoeff)
    have hh := ((scaled_pole L).comp (mul_punctured_zero h.ne)).mul hD
    rw [hd, one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [near_zero L, (mul_punctured_zero h.ne).eventually (near_zero L)] with z hz hz'
    simp only [Function.comp_apply, ← he z hz hz']
    rw [show (z ^ 2) ^ n = (z ^ 2) ^ (n - 1) * z ^ 2 by
      rw [← pow_succ, Nat.sub_add_cancel h.pos]]
    ring
  have hp := scaled_eval_degree L P hl
  refine ⟨P, den L α n, hp.1, hp.2, monic_den, degree_den, fun z hz hz' => ?_⟩
  rw [← he z hz hz', eval_mul, eval_C]
  ring

end TorusScalar

/-- The lattice of `L` is `ℤ + ℤ α` for a complex number `α` that is not real. -/
public structure QuadraticBasis (L : PeriodPair) (α : ℂ) : Prop where
  im_ne : α.im ≠ 0
  mem : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a b : ℤ, (a : ℂ) + b * α = z

namespace QuadraticBasis

/-- A lattice `ℤ + ℤ α` is also `ℤ + ℤ (α - t)` for each integer `t`. -/
public lemma sub_int (h : QuadraticBasis L α) (t : ℤ) : QuadraticBasis L (α - t) where
  im_ne := by simpa using h.im_ne
  mem z := by
    rw [h.mem]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨a + b * t, b, by push_cast; ring⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨a - b * t, b, by push_cast; ring⟩

/-- A lattice `ℤ + ℤ α` is also `ℤ + ℤ (t - α)` for each integer `t`. -/
public lemma int_sub (h : QuadraticBasis L α) (t : ℤ) : QuadraticBasis L (t - α) where
  im_ne := by simpa using h.im_ne
  mem z := by
    rw [h.mem]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨a + b * t, -b, by push_cast; ring⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨a + b * t, -b, by push_cast; ring⟩

private lemma relation (h : QuadraticBasis L α) {a b : ℤ}
    (he : (a : ℂ) + b * α = 0) : a = 0 ∧ b = 0 := by
  have hi := congrArg Complex.im he
  simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add, zero_im] at hi
  have hb : b = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right h.im_ne
  exact ⟨by simpa [hb] using he, hb⟩

/-- A root `α` of `X ^ 2 - t X + n`, `0 < n`, with lattice `ℤ + ℤ α` gives `TorusScalar L α n`. -/
public lemma torusScalar (h : QuadraticBasis L α) {t : ℤ} (hn : 0 < n)
    (he : α ^ 2 - (t : ℂ) * α + n = 0) : TorusScalar L α n := by
  have ha : α ≠ 0 := fun e => h.im_ne (by rw [e]; rfl)
  have hper (i : ℤ) : (i : ℂ) / α ∈ L.lattice ↔ (n : ℤ) ∣ i := by
    rw [h.mem]
    constructor
    · rintro ⟨a, b, h₁⟩
      rw [eq_div_iff ha] at h₁
      have e : ((i + b * n : ℤ) : ℂ) + ((-(a + b * t) : ℤ) : ℂ) * α = 0 := by
        push_cast
        linear_combination b * he - h₁
      have h0 := (h.relation e).1
      exact ⟨-b, by linear_combination h0⟩
    · rintro ⟨m, rfl⟩
      refine ⟨m * t, -m, ?_⟩
      rw [eq_div_iff ha]
      push_cast
      linear_combination -m * he
  have hstable (z : ℂ) (hz : z ∈ L.lattice) : α * z ∈ L.lattice := by
    obtain ⟨a, b, rfl⟩ := (h.mem _).1 hz
    refine (h.mem _).2 ⟨-b * n, a + b * t, ?_⟩
    push_cast
    linear_combination -b * he
  refine ⟨ha, hn, hstable, fun z => ?_, hper⟩
  constructor
  · intro hz
    obtain ⟨a, b, hab⟩ := (h.mem _).1 hz
    let i := a % (n : ℤ)
    have hi : 0 ≤ i := Int.emod_nonneg _ (by omega)
    have hi' : i < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨i.toNat, Finset.mem_range.2 (by omega), ?_⟩
    have hd : (n : ℤ) ∣ a - i := by
      refine ⟨a / n, ?_⟩
      unfold i
      have := Int.emod_add_mul_ediv a n
      omega
    have hb : (b : ℂ) ∈ L.lattice := (h.mem _).2 ⟨b, 0, by simp⟩
    have hr : z - (i.toNat : ℂ) / α = (b : ℂ) + ((a - i : ℤ) : ℂ) / α := by
      rw [show (i.toNat : ℂ) = i by exact_mod_cast Int.toNat_of_nonneg hi]
      push_cast
      field_simp
      linear_combination -hab
    rw [hr]
    exact L.lattice.add_mem hb ((hper _).2 hd)
  · rintro ⟨i, -, hi⟩
    have hm : (i : ℂ) ∈ L.lattice := (h.mem _).2 ⟨i, 0, by simp⟩
    have hi' := L.lattice.add_mem (hstable _ hi) hm
    rwa [mul_sub, mul_div_cancel₀ _ ha, sub_add_cancel] at hi'

end QuadraticBasis

open WeierstrassCurve WeierstrassCurve.Affine

/-- An additive map `ℂ → W(ℂ)` killing the lattice of `L`, with abscissa `c ℘(z) + d` off it. -/
public structure TorusParam (L : PeriodPair) (W : WeierstrassCurve ℂ) where
  Φ : ℂ →+ W.toAffine.Point
  c : ℂ
  hc : c ≠ 0
  d : ℂ
  zero : ∀ z ∈ L.lattice, Φ z = 0
  some : ∀ z ∉ L.lattice, ∃ (y : ℂ) (h : W.toAffine.Nonsingular (c * L.weierstrassP z + d) y),
    Φ z = Point.some _ y h

namespace TorusParam

variable {W : WeierstrassCurve ℂ}

private lemma curve_j (L : PeriodPair) : L.weierstrassCurve.j = L.jInvariant := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', L.weierstrassCurve_Δ, PeriodPair.jInvariant]
  simp only [c₄, b₂, b₄, PeriodPair.weierstrassCurve]
  ring

open MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted in
/-- An elliptic curve over `ℂ` with the `j`-invariant of `L` has a parametrization by `L`. -/
public lemma nonempty_of_j_eq [W.IsElliptic] (he : W.j = L.jInvariant) :
    Nonempty (TorusParam L W) := by
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq L.weierstrassCurve W ((curve_j L).trans he.symm)
  subst W
  obtain ⟨-, f, h0, hs, hadd, -⟩ := weierstrass_parametrization_group_isomorphism L
  let φ : ℂ →+ L.weierstrassCurve.toAffine.Point := ⟨⟨f, h0 _ L.lattice.zero_mem⟩, hadd⟩
  let e := (Point.variableChangeAddEquiv C L.weierstrassCurve).symm
  refine ⟨⟨e.toAddMonoidHom.comp φ, (↑(C⁻¹).u : ℂ) ^ 2, pow_ne_zero _ (Units.ne_zero _),
    (C⁻¹).r, ?_, ?_⟩⟩
  · intro z hz
    change e (f z) = 0
    rw [h0 z hz, map_zero]
  · intro z hz
    obtain ⟨h, h'⟩ := hs z hz
    change ∃ y h, e (f z) = Point.some _ y h
    rw [h']
    exact ⟨_, _, Point.variableChangeAddEquiv_symm_some (C := C) h⟩

/-- The abscissa `c ℘(z) + d` that a parametrization attaches to `z`. -/
@[expose] public def x (T : TorusParam L W) (z : ℂ) : ℂ := T.c * L.weierstrassP z + T.d

private lemma onto (T : TorusParam L W) (x : ℂ) : ∃ z ∉ L.lattice, T.x z = x := by
  obtain ⟨z, hz, hx⟩ := L.exists_weierstrassP_eq ((x - T.d) / T.c)
  exact ⟨z, hz, by rw [TorusParam.x, hx, mul_div_cancel₀ _ T.hc, sub_add_cancel]⟩

/-- A parametrization vanishes exactly on the lattice. -/
public lemma eq_zero (T : TorusParam L W) {z : ℂ} : T.Φ z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, T.zero z⟩
  by_contra hz
  obtain ⟨y, h', he⟩ := T.some z hz
  exact Point.some_ne_zero h' (he.symm.trans h)

/-- Off the lattice, abscissas agree exactly when the difference or the sum is in the lattice. -/
public lemma x_eq (T : TorusParam L W) {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    T.x z = T.x w ↔ w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  rw [x, x, add_left_inj, mul_right_inj' T.hc, L.weierstrassP_eq_weierstrassP_iff hz hw]

private def conjugate (T : TorusParam L W) (P : ℂ[X]) : ℂ[X] :=
  C (T.c ^ P.natDegree) * P.comp (C T.c⁻¹ * (X - C T.d))

private lemma conjugate_monic (T : TorusParam L W) {P : ℂ[X]} (hP : P.Monic) :
    (T.conjugate P).Monic ∧ (T.conjugate P).natDegree = P.natDegree := by
  have he : (C T.c⁻¹ * (X - C T.d)).natDegree = 1 := by
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (inv_ne_zero T.hc)), natDegree_X_sub_C]
  unfold conjugate
  constructor
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by omega), hP.leadingCoeff,
      leadingCoeff_mul, leadingCoeff_C, (monic_X_sub_C _).leadingCoeff, mul_one, one_mul,
      ← mul_pow, mul_inv_cancel₀ T.hc, one_pow]
  · rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (pow_ne_zero _ T.hc)), natDegree_comp,
      he, mul_one]

private lemma conjugate_eval (T : TorusParam L W) (P : ℂ[X]) (z : ℂ) :
    (T.conjugate P).eval (T.x z) = T.c ^ P.natDegree * P.eval (L.weierstrassP z) := by
  rw [conjugate, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C, x,
    add_sub_cancel_right, inv_mul_cancel_left₀ T.hc]

private theorem pair (T : TorusParam L W) (h : TorusScalar L α n) :
    ∃ P Q : ℂ[X], P.Monic ∧ P.natDegree = n ∧ Q.natDegree = n - 1 ∧
      Q.leadingCoeff = α ^ 2 ∧ ∀ z ∉ L.lattice, α * z ∉ L.lattice →
        P.eval (T.x z) = T.x (α * z) * Q.eval (T.x z) := by
  obtain ⟨P, D, hp, hpn, hd, hdn, he⟩ := h.rational_x
  obtain ⟨hp', hpn'⟩ := T.conjugate_monic hp
  obtain ⟨hd', hdn'⟩ := T.conjugate_monic hd
  let Q := C (α ^ 2) * T.conjugate D
  have hq : Q.natDegree = n - 1 := by
    unfold Q
    rw [natDegree_C_mul_of_isUnit
      (isUnit_iff_ne_zero.2 (pow_ne_zero 2 h.ne)), hdn', hdn]
  have hlt : (C T.d * Q).natDegree < (T.conjugate P).natDegree :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [hq, hpn', hpn]; exact Nat.sub_lt h.pos one_pos)
  refine ⟨T.conjugate P + C T.d * Q, Q, ?_, ?_, hq, ?_, ?_⟩
  · rw [Monic, add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), hp'.leadingCoeff]
  · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpn', hpn]
  · simp only [Q, leadingCoeff_mul, leadingCoeff_C, hd'.leadingCoeff, mul_one]
  · intro z hz hz'
    simp only [Q, eval_add, eval_mul, eval_C, T.conjugate_eval, hpn, hdn, he z hz hz']
    rw [x, show T.c ^ n = T.c ^ (n - 1) * T.c by rw [← pow_succ, Nat.sub_add_cancel h.pos]]
    ring

end TorusParam

end CM

/-! ### Substituting homogeneous coordinates for the abscissa of a multiple -/

section Pairs

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter

variable {K : Type*} [Field K] {n m : ℕ}

section Homogeneous

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The value at `(x, y)` of the degree-`n` homogenisation of `P`. -/
@[expose] public def homEval (n : ℕ) (P : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), P.coeff i * x ^ i * y ^ (n - i)

/-- The degree-`n` homogenisation of `P` evaluated at the polynomials `A` and `B`. -/
public def homComp (n : ℕ) (P A B : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * A ^ i * B ^ (n - i)

private lemma homComp_map (f : R →+* S) (P A B : R[X]) :
    homComp n (P.map f) (A.map f) (B.map f) = (homComp n P A B).map f := by
  simp only [homComp, coeff_map, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C]

/-- Evaluating `homComp n P A B` at `x` gives `homEval n P` at the values of `A` and `B`. -/
public lemma eval_homComp (P A B : R[X]) (x : R) :
    (homComp n P A B).eval x = homEval n P (A.eval x) (B.eval x) := by
  simp only [homComp, homEval, eval_finsetSum, eval_mul, eval_C, eval_pow]

private lemma homComp_scale (P A B : R[X]) (c : R) :
    homComp n P (C c * A) (C c * B) = C (c ^ n) * homComp n P A B := by
  rw [homComp, homComp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_pow, mul_pow, mul_pow, show C c ^ n = C c ^ i * C c ^ (n - i) by
    rw [← pow_add, Nat.add_sub_of_le h]]
  ring

private lemma homComp_const_mul (P A B : R[X]) (c : R) :
    homComp n (C c * P) A B = C c * homComp n P A B := by
  simp only [homComp, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- For `P` of degree at most `n`, `homEval n P (x * y) y = P(x) * y ^ n`. -/
public lemma homEval_mul (P : R[X]) (h : P.natDegree ≤ n) (x y : R) :
    homEval n P (x * y) y = P.eval x * y ^ n := by
  rw [homEval, eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le h']
  ring

private lemma homEval_zero (P : R[X]) (x : R) : homEval n P x 0 = P.coeff n * x ^ n := by
  rw [homEval, Finset.sum_eq_single_of_mem n (by simp), Nat.sub_self, pow_zero, mul_one]
  intro i hi hne
  rw [Finset.mem_range] at hi
  rw [zero_pow (show n - i ≠ 0 by omega), mul_zero]

end Homogeneous

/-- `A` is monic of degree `n` and `B` has degree less than `n`. -/
public structure XPair (n : ℕ) (A B : K[X]) : Prop where
  monic : A.Monic
  num : A.natDegree = n
  den : B.natDegree < n

namespace XPair

variable {A B P Q : K[X]}

/-- The degree of an `XPair` is positive. -/
public lemma pos (h : XPair n A B) : 0 < n := Nat.zero_le _ |>.trans_lt h.den

private lemma comp_aux (h : XPair m A B) (P : K[X]) (i : ℕ) (hi : i < n) :
    (C (P.coeff i) * A ^ i * B ^ (n - i)).natDegree < n * m := by
  refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_right
    (natDegree_C_mul_le _ _) _)) ?_
  rw [natDegree_pow, natDegree_pow, h.num]
  have := Nat.mul_lt_mul_of_pos_left h.den (Nat.sub_pos_of_lt hi)
  exact (Nat.add_lt_add_left this (i * m)).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le hi.le])

private lemma comp_small (h : XPair m A B) (P : K[X]) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, C (P.coeff i) * A ^ i * B ^ (n - i)).natDegree < n * m := by
  refine Nat.lt_of_le_pred (Nat.mul_pos hn h.pos) (natDegree_sum_le_of_forall_le _ _ ?_)
  intro i hi
  exact Nat.le_pred_of_lt (h.comp_aux P i (Finset.mem_range.1 hi))

private lemma comp (h : XPair m A B) (g : XPair n P Q) :
    XPair (n * m) (homComp n P A B) (homComp n Q A B) := by
  have hp : homComp n P A B = (∑ i ∈ Finset.range n, C (P.coeff i) * A ^ i * B ^ (n - i)) +
      A ^ n := by
    rw [homComp, Finset.sum_range_succ, ← g.num, g.monic.coeff_natDegree]
    simp
  have hlt := h.comp_small P g.pos
  have hdeg : (A ^ n).natDegree = n * m := by rw [natDegree_pow, h.num]
  have hlt' := hlt.trans_eq hdeg.symm
  constructor
  · rw [hp, Monic, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt')]
    exact (h.monic.pow n).leadingCoeff
  · rw [hp, add_comm, natDegree_add_eq_left_of_natDegree_lt hlt', hdeg]
  · rw [homComp, Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt g.den, C_0, zero_mul,
      zero_mul, add_zero]
    exact h.comp_small Q g.pos

end XPair

namespace XPair

variable {P Q A B : K[X]}

private lemma eq_of_cross (h : XPair n P Q) (h' : XPair n A B) (hc : IsCoprime P Q)
    (he : P * B = A * Q) : P = A ∧ Q = B := by
  have hd : P ∣ A := hc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ B)
  obtain ⟨g, hg⟩ := hd
  have hg0 : g ≠ 0 := fun hz => h'.monic.ne_zero (by rw [hg, hz, mul_zero])
  have hm : g.leadingCoeff = 1 := by
    have := h'.monic.leadingCoeff
    rwa [hg, leadingCoeff_mul, h.monic.leadingCoeff, one_mul] at this
  have hn := h'.num
  rw [hg, natDegree_mul h.monic.ne_zero hg0, h.num] at hn
  have he1 : g = 1 := by
    rw [eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)]
    rw [leadingCoeff, show g.natDegree = 0 by omega] at hm
    rw [hm, C_1]
  rw [he1, mul_one] at hg
  rw [hg] at he
  exact ⟨hg.symm, (mul_left_cancel₀ h.monic.ne_zero he).symm⟩

/-- For `0 < n`, `Φ n` and `ΨSq n` of a Weierstrass curve form an `XPair` of degree `n ^ 2`. -/
public lemma mulBy (W : WeierstrassCurve K) (hn : 0 < n) :
    XPair (n ^ 2) (W.Φ n) (W.ΨSq n) := by
  refine ⟨W.leadingCoeff_Φ _, by rw [natDegree_Φ, Int.natAbs_natCast], ?_⟩
  have h := W.natDegree_ΨSq_le n
  rw [Int.natAbs_natCast] at h
  exact h.trans_lt (Nat.sub_lt (pow_pos hn 2) one_pos)

private lemma coprime_mulBy [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hn : 0 < n) : IsCoprime (W.Φ n) (W.ΨSq n) := by
  classical
  exact W.isCoprime_Φ_ΨSq (K := K) hn

private lemma not_both (h : IsCoprime P Q) (x : K) (hp : P.eval x = 0) : Q.eval x ≠ 0 :=
  (Polynomial.aeval_ne_zero_of_isCoprime h x).resolve_left (fun hn => hn hp)

private lemma hom_ne (h : XPair n P Q) (hc : IsCoprime P Q) {x y : K}
    (hne : x = 0 → y ≠ 0) (hp : homEval n P x y = 0) : homEval n Q x y ≠ 0 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hz => hne hz hy
    rw [hy, homEval_zero, ← h.num, h.monic.coeff_natDegree, one_mul] at hp
    exact (pow_ne_zero _ hx hp).elim
  have he : ∀ R : K[X], R.natDegree ≤ n → homEval n R x y = R.eval (x / y) * y ^ n := by
    intro R hR
    simpa only [div_mul_cancel₀ _ hy] using homEval_mul R hR (x / y) y
  rw [he _ h.num.le] at hp
  rw [he _ h.den.le]
  exact mul_ne_zero (not_both hc _ ((mul_eq_zero.1 hp).resolve_right (pow_ne_zero _ hy)))
    (pow_ne_zero _ hy)

private lemma coprime_iff [IsAlgClosed K] :
    IsCoprime P Q ↔ ∀ x : K, P.eval x = 0 → Q.eval x ≠ 0 := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  simp only [coe_aeval_eq_eval]
  apply forall_congr'
  intro x
  tauto

private lemma comp_coprime [IsAlgClosed K] (g : XPair n P Q) (hc : IsCoprime A B)
    (hg : IsCoprime P Q) : IsCoprime (homComp n P A B) (homComp n Q A B) := by
  rw [coprime_iff]
  intro x
  rw [eval_homComp, eval_homComp]
  exact g.hom_ne hg (not_both hc x)

private lemma coprime_of_comp [IsAlgClosed K] (hn : 0 < n)
    (hc : IsCoprime (homComp n P A B) (homComp n Q A B)) : IsCoprime A B := by
  rw [coprime_iff]
  intro x hx hy
  have hh (R : K[X]) : (homComp n R A B).eval x = 0 := by
    rw [eval_homComp, hx, hy, homEval_zero, zero_pow hn.ne', mul_zero]
  exact not_both hc x (hh P) (hh Q)

end XPair

/-- For `α` mapping the lattice into itself, an `XPair` `P / Q` with
`P(x(z)) = x(α z) Q(x(z))` whenever `z` and `α z` are both off the lattice. Only this
cross-multiplied identity is recorded: `Q` may vanish there and `P / Q` need not be reduced. -/
public structure Represents {L : PeriodPair} {W : WeierstrassCurve ℂ} (T : TorusParam L W)
    (α : ℂ) (n : ℕ) (P Q : ℂ[X]) : Prop extends XPair n P Q where
  stable : ∀ z ∈ L.lattice, α * z ∈ L.lattice
  formula : ∀ z ∉ L.lattice, α * z ∉ L.lattice →
    P.eval (T.x z) = T.x (α * z) * Q.eval (T.x z)

namespace Represents

variable {L : PeriodPair} {W : WeierstrassCurve ℂ} {T : TorusParam L W}
  {α γ : ℂ} {P Q A B : ℂ[X]}

/-- A `TorusScalar L α n` is represented by a pair whose denominator has degree `n - 1` and
leading coefficient `α ^ 2`. -/
public lemma exists_pair (T : TorusParam L W) (h : TorusScalar L α n) :
    ∃ P Q : ℂ[X], Represents T α n P Q ∧ Q.leadingCoeff = α ^ 2 ∧ Q.natDegree = n - 1 := by
  obtain ⟨P, Q, hp, hn, hq, hl, he⟩ := T.pair h
  exact ⟨P, Q, ⟨⟨hp, hn, hq.trans_lt (Nat.sub_lt h.pos one_pos)⟩, h.stable, he⟩, hl, hq⟩

private lemma comp (h : Represents T α m A B) (g : Represents T γ n P Q) :
    Represents T (γ * α) (n * m) (homComp n P A B) (homComp n Q A B) := by
  refine ⟨h.toXPair.comp g.toXPair, ?_, ?_⟩
  · intro z hz
    rw [mul_assoc]
    exact g.stable _ (h.stable z hz)
  intro z hz hγ
  rw [mul_assoc] at hγ ⊢
  have ha : α * z ∉ L.lattice := fun hu => hγ (g.stable _ hu)
  rw [eval_homComp, eval_homComp, h.formula _ hz ha, homEval_mul _ g.num.le,
    homEval_mul _ g.den.le, g.formula _ ha hγ, mul_assoc]

private lemma lattice_iff (T : TorusParam L W) {z : ℂ} (hz : z ∉ L.lattice) (m : ℕ) :
    (m : ℂ) * z ∈ L.lattice ↔ (W.ΨSq m).eval (T.x z) = 0 := by
  obtain ⟨y, hy, he⟩ := T.some z hz
  rw [← T.eq_zero, ← nsmul_eq_mul, map_nsmul, he]
  rw [TorusParam.x, ← W.evalEval_ψ_sq hy.1 (m : ℤ), pow_eq_zero_iff two_ne_zero,
    ← Point.smul_some_eq_zero_iff W hy, natCast_zsmul]

/-- Multiplication by `n`, for `0 < n`, is represented by `Φ n / ΨSq n`. -/
public lemma mulBy (T : TorusParam L W) (hn : 0 < n) :
    Represents T n (n ^ 2) (W.Φ n) (W.ΨSq n) := by
  refine ⟨XPair.mulBy W hn, ?_, ?_⟩
  · intro z hz
    rw [← nsmul_eq_mul]
    exact L.lattice.toAddSubgroup.nsmul_mem hz _
  intro z hz hnz
  have hne := mt (lattice_iff T hz n).2 hnz
  obtain ⟨y, hy, he⟩ := T.some z hz
  obtain ⟨v, hv, he'⟩ := T.some _ hnz
  have hψ : (W.ψ (n : ℤ)).evalEval (T.x z) y ≠ 0 := by
    intro h0
    apply hne
    unfold TorusParam.x at h0 ⊢
    rw [← W.evalEval_ψ_sq hy.1 (n : ℤ), h0, zero_pow two_ne_zero]
  obtain ⟨w, hw, hw'⟩ := Point.zsmul_some_eq_some_div W hy hψ
  rw [natCast_zsmul, ← he, ← map_nsmul, nsmul_eq_mul, he'] at hw'
  exact ((eq_div_iff hne).1 (Point.some.inj hw').1).symm

private lemma cross (h : Represents T α n P Q) (g : Represents T α n A B) {m : ℕ}
    (hm : 0 < m) (hm' : ∀ z : ℂ, α * z ∈ L.lattice → (m : ℂ) * z ∈ L.lattice) :
    P * B = A * Q := by
  have hh : (W.ΨSq m) ≠ 0 := by
    intro he
    have hl := W.coeff_ΨSq (m : ℤ)
    rw [he, coeff_zero] at hl
    exact (pow_ne_zero 2 (by exact_mod_cast hm.ne' : ((m : ℤ) : ℂ) ≠ 0)) hl.symm
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Polynomial.finite_setOfPred_isRoot hh).infinite_compl.mono
  intro x hx
  obtain ⟨z, hz, rfl⟩ := T.onto x
  have hα : α * z ∉ L.lattice := fun ha => hx ((lattice_iff T hz m).1 (hm' z ha))
  change eval _ _ = eval _ _
  rw [eval_mul, eval_mul, h.formula _ hz hα, g.formula _ hz hα]
  ring

private lemma composite_eq [W.IsElliptic] (h : Represents T α n A B)
    (g : Represents T γ n P Q) (he : γ * α = n) :
    homComp n P A B = W.Φ n ∧ homComp n Q A B = W.ΨSq n := by
  have hh := h.comp g
  rw [he, ← sq] at hh
  have ht := mulBy T h.pos
  obtain ⟨hp, hq⟩ := ht.toXPair.eq_of_cross hh.toXPair (XPair.coprime_mulBy W h.pos)
    (ht.cross hh h.pos (fun _ e => e))
  exact ⟨hp.symm, hq.symm⟩

private lemma commute [W.IsElliptic] (h : Represents T α n A B) (g : Represents T γ n P Q)
    (he : γ * α = n) (hm : 0 < m) :
    homComp (m ^ 2) (W.Φ m) A B = homComp n A (W.Φ m) (W.ΨSq m) ∧
      homComp (m ^ 2) (W.ΨSq m) A B = homComp n B (W.Φ m) (W.ΨSq m) := by
  have hc : IsCoprime A B := by
    apply XPair.coprime_of_comp (P := P) (Q := Q) h.pos
    rw [(h.composite_eq g he).1, (h.composite_eq g he).2]
    exact XPair.coprime_mulBy W h.pos
  have ht := mulBy T hm
  have hh := h.comp ht
  have hh' := ht.comp h
  rw [mul_comm α, Nat.mul_comm n] at hh'
  apply hh.toXPair.eq_of_cross hh'.toXPair (XPair.comp_coprime ht.toXPair hc
    (XPair.coprime_mulBy W hm))
  apply hh.cross hh' (Nat.mul_pos hm h.pos)
  intro z hz
  rw [Nat.cast_mul, ← he, show (m : ℂ) * (γ * α) * z = γ * (m * α * z) by ring]
  exact g.stable _ hz

end Represents

end Pairs

/-! ### Reduction of rational pairs acting on the abscissa -/

section Reduction

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {O : ValuationSubring ℂ} {K : Type*} [Field K] [IsAlgClosed K]
  {n : ℕ} {A B : ℂ[X]} {L : PeriodPair} {W : WeierstrassCurve O}

private lemma exists_lift (h : ∀ i, A.coeff i ∈ O) : ∃ a : O[X], a.map O.subtype = A := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun i => ⟨⟨A.coeff i, h i⟩, rfl⟩

private lemma max_coeff (O : ValuationSubring ℂ) (A B : ℂ[X]) :
    ∃ w : ℂ, 1 ≤ O.valuation w ∧ (w = 1 ∨ (∃ i, w = A.coeff i) ∨ ∃ i, w = B.coeff i) ∧
      ∀ i, O.valuation (A.coeff i) ≤ O.valuation w ∧ O.valuation (B.coeff i) ≤ O.valuation w := by
  classical
  let E (P : ℂ[X]) := P.support.image P.coeff
  let S := insert 1 (E A ∪ E B)
  obtain ⟨w, hw, hm⟩ := Finset.exists_max_image S O.valuation (by simp [S])
  have hone : 1 ≤ O.valuation w := by simpa using hm 1 (by simp [S])
  refine ⟨w, hone, ?_, fun i => ?_⟩
  · simp only [S, E, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with rfl | ⟨i, -, e⟩ | ⟨i, -, e⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, e.symm⟩)
    · exact Or.inr (Or.inr ⟨i, e.symm⟩)
  have step (P : ℂ[X]) (hP : E P ⊆ S) : O.valuation (P.coeff i) ≤ O.valuation w := by
    by_cases hz : P.coeff i = 0
    · rw [hz, map_zero]; exact zero_le
    · exact hm _ (hP (Finset.mem_image_of_mem _ (mem_support_iff.2 hz)))
  exact ⟨step A (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)),
    step B (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))⟩

private lemma scale_lift {w : ℂ} (P : ℂ[X])
    (hP : ∀ i, O.valuation (P.coeff i) ≤ O.valuation w) :
    ∃ a : O[X], a.map O.subtype = C w⁻¹ * P := by
  apply exists_lift
  intro i
  rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv, ← O.valuation_le_one_iff, Valuation.map_div]
  exact div_le_one_of_le₀ (hP i) (zero_le)

omit [IsAlgClosed K] in
private lemma reduced_nonzero (r : O →+* K) {w : ℂ} (hw : w ≠ 0) {a : O[X]}
    (ha : a.map O.subtype = C w⁻¹ * A) (he : ∃ i, w = A.coeff i) : a.map r ≠ 0 := by
  obtain ⟨i, hi⟩ := he
  have hu : a.coeff i = 1 := by
    apply O.subtype_injective
    rw [← coeff_map, ha, coeff_C_mul, ← hi, inv_mul_cancel₀ hw, map_one]
  intro h
  have hh := congrArg (fun P : K[X] => P.coeff i) h
  simp only [coeff_map, hu, map_one, coeff_zero] at hh
  exact one_ne_zero hh

private lemma scaled_conjugation (P : O[X]) (Q : ℂ[X]) (h :
    homComp 4 (P.map O.subtype) A B = homComp n Q ((W.Φ 2).map O.subtype) ((W.ΨSq 2).map O.subtype))
    {a b : O[X]} {c : O} (ha : a.map O.subtype = C (O.subtype c) * A)
    (hb : b.map O.subtype = C (O.subtype c) * B)
    (q : O[X]) (hq : q.map O.subtype = C (O.subtype c) * Q) :
    homComp 4 P a b = C (c ^ 3) * homComp n q (W.Φ 2) (W.ΨSq 2) := by
  apply Polynomial.map_injective O.subtype O.subtype_injective
  rw [← homComp_map, Polynomial.map_mul, map_C, map_pow, ← homComp_map, ha, hb, hq, homComp_scale,
    h, homComp_const_mul, ← mul_assoc, ← C_mul, ← pow_succ]

private lemma zero_of_homComp (r : O →+* K) [W.IsElliptic] {a b : O[X]} {c : O}
    (hc : r c = 0) (ha : homComp 4 (W.Φ 2) a b = C (c ^ 3) * homComp n a (W.Φ 2) (W.ΨSq 2))
    (hb : homComp 4 (W.ΨSq 2) a b = C (c ^ 3) * homComp n b (W.Φ 2) (W.ΨSq 2)) :
    a.map r = 0 ∧ b.map r = 0 := by
  have h0 (P F : O[X]) (hP : homComp 4 P a b = C (c ^ 3) * F) :
      homComp 4 (P.map r) (a.map r) (b.map r) = 0 := by
    rw [homComp_map, hP, Polynomial.map_mul, map_C, map_pow, hc, zero_pow (by decide), C_0,
      zero_mul]
  have h₁ := h0 _ _ ha
  have h₂ := h0 _ _ hb
  rw [← map_Φ] at h₁
  rw [← map_ΨSq] at h₂
  have hp : XPair 4 ((W.map r).Φ 2) ((W.map r).ΨSq 2) := XPair.mulBy (W.map r) (n := 2) two_pos
  have hcop : IsCoprime ((W.map r).Φ 2) ((W.map r).ΨSq 2) :=
    XPair.coprime_mulBy (W.map r) (n := 2) two_pos
  have h (x : K) : (a.map r).eval x = 0 ∧ (b.map r).eval x = 0 := by
    by_contra hne
    exact hp.hom_ne hcop (x := (a.map r).eval x) (y := (b.map r).eval x)
      (fun h₃ h₄ => hne ⟨h₃, h₄⟩) (by rw [← eval_homComp, h₁, eval_zero])
      (by rw [← eval_homComp, h₂, eval_zero])
  exact ⟨Polynomial.funext fun x => (h x).1.trans eval_zero.symm,
    Polynomial.funext fun x => (h x).2.trans eval_zero.symm⟩

private lemma integral_of_commuting [W.IsElliptic] (r : O →+* K) [IsLocalHom r]
    (h₁ : homComp 4 ((W.map O.subtype).Φ 2) A B = homComp n A ((W.map O.subtype).Φ 2)
      ((W.map O.subtype).ΨSq 2))
    (h₂ : homComp 4 ((W.map O.subtype).ΨSq 2) A B = homComp n B ((W.map O.subtype).Φ 2)
      ((W.map O.subtype).ΨSq 2)) :
    ∃ a b : O[X], a.map O.subtype = A ∧ b.map O.subtype = B := by
  obtain ⟨w, hw, hcases, hm⟩ := max_coeff O A B
  suffices O.valuation w ≤ 1 by
    obtain ⟨a, ha⟩ :=
      exists_lift (A := A) fun i => O.mem_of_valuation_le_one _ ((hm i).1.trans this)
    obtain ⟨b, hb⟩ :=
      exists_lift (A := B) fun i => O.mem_of_valuation_le_one _ ((hm i).2.trans this)
    exact ⟨a, b, ha, hb⟩
  by_contra! hlt
  have hw0 : w ≠ 0 := by intro e; simp [e] at hlt
  have hv : O.valuation w⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
  let c : O := ⟨w⁻¹, O.mem_of_valuation_le_one _ hv.le⟩
  have hc : r c = 0 := by
    by_contra h
    exact hv.ne ((O.valuation_eq_one_iff c).1 ((isUnit_map_iff r _).1 (isUnit_iff_ne_zero.2 h)))
  obtain ⟨a, ha⟩ := scale_lift (O := O) (w := w) A (fun i => (hm i).1)
  obtain ⟨b, hb⟩ := scale_lift (O := O) (w := w) B (fun i => (hm i).2)
  rw [map_Φ, map_ΨSq] at h₁ h₂
  have hzero := zero_of_homComp (W := W) (n := n) (a := a) (b := b) r hc
    (scaled_conjugation (W.Φ 2) A h₁ ha hb _ ha) (scaled_conjugation (W.ΨSq 2) B h₂ ha hb _ hb)
  rcases hcases with rfl | h | h
  · simp at hlt
  · exact reduced_nonzero r hw0 ha h hzero.1
  · exact reduced_nonzero r hw0 hb h hzero.2

omit [IsAlgClosed K] in
/-- An `XPair` over a valuation subring of `ℂ` stays an `XPair` under a ring map out of it. -/
public lemma xPair_map (r : O →+* K) {a b : O[X]}
    (h : XPair n (a.map O.subtype) (b.map O.subtype)) : XPair n (a.map r) (b.map r) := by
  have ha : a.Monic := by
    apply O.subtype_injective
    rw [← leadingCoeff_map_of_injective O.subtype_injective, h.monic.leadingCoeff, map_one]
  have h₁ := h.num
  have h₂ := h.den
  rw [natDegree_map_eq_of_injective O.subtype_injective] at h₁ h₂
  exact ⟨ha.map r, (ha.natDegree_map r).trans h₁, natDegree_map_le.trans_lt h₂⟩

namespace Represents

variable {α γ : ℂ} {T : TorusParam L (W.map O.subtype)} {P Q : ℂ[X]}

/-- On an elliptic curve over `O` with a local map to an algebraically closed field, if `α` and
`γ` with `γ α = n` have representing pairs `A / B` and `P / Q` of the same degree `n`, then `A`
and `B` have coefficients in `O`. -/
public lemma integral [W.IsElliptic] (r : O →+* K) [IsLocalHom r]
    (h : Represents T α n A B) (g : Represents T γ n P Q) (he : γ * α = n) :
    ∃ a b : O[X], a.map O.subtype = A ∧ b.map O.subtype = B := by
  obtain ⟨h₁, h₂⟩ := h.commute g he (m := 2) two_pos
  exact integral_of_commuting (W := W) (n := n) r h₁ h₂

variable {a b u v : O[X]}

omit [IsAlgClosed K] in
/-- If `α` and `γ` with `γ α = n` have representing pairs of the same degree `n`, both with
coefficients in `O`, their reductions compose to `Φ n / ΨSq n` of the reduced curve. -/
public lemma reduce_composite [W.IsElliptic] (r : O →+* K)
    (h : Represents T α n (a.map O.subtype) (b.map O.subtype))
    (g : Represents T γ n (u.map O.subtype) (v.map O.subtype)) (he : γ * α = n) :
    homComp n (u.map r) (a.map r) (b.map r) = (W.map r).Φ n ∧
    homComp n (v.map r) (a.map r) (b.map r) = (W.map r).ΨSq n := by
  obtain ⟨h₁, h₂⟩ := h.composite_eq g he
  rw [homComp_map, map_Φ] at h₁
  rw [homComp_map, map_ΨSq] at h₂
  rw [homComp_map, homComp_map, Polynomial.map_injective _ O.subtype_injective h₁,
    Polynomial.map_injective _ O.subtype_injective h₂, map_Φ, map_ΨSq]
  exact ⟨rfl, rfl⟩

/-- If `α` and `γ` with `γ α = n` have representing pairs of the same degree `n`, both with
coefficients in `O`, then the reduction of the pair of `α` is coprime. -/
public lemma reduce_coprime [W.IsElliptic] (r : O →+* K)
    (h : Represents T α n (a.map O.subtype) (b.map O.subtype))
    (g : Represents T γ n (u.map O.subtype) (v.map O.subtype)) (he : γ * α = n) :
    IsCoprime (a.map r) (b.map r) := by
  obtain ⟨h₁, h₂⟩ := h.reduce_composite r g he
  apply XPair.coprime_of_comp (P := u.map r) (Q := v.map r) h.pos
  rw [h₁, h₂]
  exact XPair.coprime_mulBy _ h.pos

omit [IsAlgClosed K] in
/-- If `α` and `γ` with `γ α = n` have representing pairs of the same degree `n`, that of `α`
with coefficients in `O`, then the reduction of the pair of `α` commutes with doubling. -/
public lemma reduce_commute [W.IsElliptic] (r : O →+* K)
    (h : Represents T α n (a.map O.subtype) (b.map O.subtype)) (g : Represents T γ n P Q)
    (he : γ * α = n) :
    homComp 4 ((W.map r).Φ 2) (a.map r) (b.map r) =
      homComp n (a.map r) ((W.map r).Φ 2) ((W.map r).ΨSq 2) ∧
    homComp 4 ((W.map r).ΨSq 2) (a.map r) (b.map r) =
      homComp n (b.map r) ((W.map r).Φ 2) ((W.map r).ΨSq 2) := by
  obtain ⟨h₁, h₂⟩ := h.commute g he (m := 2) two_pos
  rw [show (2 : ℕ) ^ 2 = 4 by rfl, Nat.cast_ofNat, map_Φ, map_ΨSq, homComp_map,
    homComp_map] at h₁ h₂
  rw [map_Φ, map_ΨSq, homComp_map, homComp_map, homComp_map, homComp_map,
    Polynomial.map_injective _ O.subtype_injective h₁,
    Polynomial.map_injective _ O.subtype_injective h₂]
  exact ⟨rfl, rfl⟩

end Represents

end Reduction

/-! ### Fibres of multiplication by a power of the characteristic -/

section Fibres

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

private lemma exists_equation_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve F) (x : F) : ∃ y : F, W.toAffine.Equation x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (W.a₁ * x + W.a₃) * X + C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)))
    (by rw [degree_quadratic one_ne_zero]; decide)
  refine ⟨y, (W.toAffine.equation_iff x y).2 ?_⟩
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy
  linear_combination hy

variable {K : Type*} [Field K] [IsAlgClosed K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [IsAlgClosed K] in
private lemma sqrt_psi (W : WeierstrassCurve K) : ∃ P : K[X], W.ΨSq p = P ^ 2 := by
  rcases hp.out.eq_two_or_odd with h | h
  · subst p
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    refine ⟨C W.a₁ * X + C W.a₃, ?_⟩
    rw [Nat.cast_ofNat, ΨSq_two, Ψ₂Sq, b₂, b₆, h2, show (4 : K) = 0 by
      rw [show (4 : K) = 2 * 2 by norm_num, h2, mul_zero]]
    have h2' : (2 : K[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg C h2
    simp only [zero_mul, zero_add, add_zero, C_0, map_pow]
    linear_combination -(C W.a₁ * X * C W.a₃) * h2'
  · refine ⟨W.preΨ' p, ?_⟩
    rw [ΨSq_ofNat, ite_eq_right (Nat.not_even_iff_odd.2 (Nat.odd_iff.2 h)), mul_one]

private lemma sqrt_psi_bound (W : WeierstrassCurve K) [W.IsElliptic]
    {P : K[X]} (he : W.ΨSq p = P ^ 2) : P ≠ 0 ∧ 2 * P.natDegree + 1 < p ^ 2 := by
  have hn : W.ΨSq p ≠ 0 := by
    intro h
    have hc := XPair.coprime_mulBy W hp.out.pos
    rw [h, isCoprime_zero_right] at hc
    have hd := natDegree_eq_zero_of_isUnit hc
    rw [natDegree_Φ, Int.natAbs_natCast] at hd
    exact pow_ne_zero 2 hp.out.ne_zero hd
  have hl := W.natDegree_ΨSq_le p
  have hh := W.coeff_ΨSq p
  rw [Int.natAbs_natCast, Int.cast_natCast, CharP.cast_eq_zero K p, zero_pow two_ne_zero] at hh
  rw [Int.natAbs_natCast] at hl
  have hlt : (W.ΨSq p).natDegree < p ^ 2 - 1 := hl.lt_of_ne fun h => by
    rw [← h] at hh
    exact hn (leadingCoeff_eq_zero.1 hh)
  rw [he, natDegree_pow] at hlt
  exact ⟨fun hz => hn (by rw [he, hz, zero_pow two_ne_zero]), by omega⟩

omit [IsAlgClosed K] in
private lemma smul_zero_iff [DecidableEq K] (W : WeierstrassCurve K) {x y : K}
    (h : W.toAffine.Nonsingular x y) (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [← W.evalEval_ψ_sq h.1 (n : ℤ), pow_eq_zero_iff two_ne_zero,
    ← Point.smul_some_eq_zero_iff W h, natCast_zsmul]

private lemma torsion_small [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ s : Finset W.toAffine.Point, s.card ≤ p ∧ ∀ P, p • P = 0 → P ∈ s := by
  classical
  obtain ⟨P, he⟩ := sqrt_psi (p := p) W
  obtain ⟨hne, hd⟩ := sqrt_psi_bound W he
  let S := P.roots.toFinset
  have hS : S.card ≤ P.natDegree := P.roots.toFinset_card_le.trans P.card_roots'
  have hxy (x : K) : ∃ y : K, W.toAffine.Nonsingular x y := by
    obtain ⟨y, hy⟩ := exists_equation_of_isAlgClosed W x
    exact ⟨y, W.toAffine.equation_iff_nonsingular.1 hy⟩
  choose y hy using hxy
  let F (x : K) : W.toAffine.Point := Point.some x (y x) (hy x)
  let U := insert (0 : W.toAffine.Point) (S.image F ∪ S.image (fun x => -F x))
  have hU : U.card < p ^ 2 := by
    have h₁ := Finset.card_insert_le (0 : W.toAffine.Point) (S.image F ∪ S.image (fun x => -F x))
    have h₂ := (Finset.card_union_le (S.image F) (S.image (fun x => -F x))).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    unfold U
    omega
  have hin (Q : W.toAffine.Point) (hQ : p • Q = 0) : Q ∈ U := by
    cases Q with
    | zero => exact Finset.mem_insert_self ..
    | some x v h =>
      rw [smul_zero_iff W h, he, eval_pow, pow_eq_zero_iff two_ne_zero] at hQ
      have hx : x ∈ S := Multiset.mem_toFinset.2 ((mem_roots hne).2 hQ)
      refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
      rcases (Point.X_eq_iff (h₁ := h) (h₂ := hy x)).1 rfl with e | e
      · exact Or.inl (Finset.mem_image.2 ⟨x, hx, e.symm⟩)
      · exact Or.inr (Finset.mem_image.2 ⟨x, hx, e.symm⟩)
  let G := Submodule.torsionBy ℤ W.toAffine.Point (p : ℤ)
  have hu (Q : G) : Q.val ∈ U := hin Q.val (by
    have h : (p : ℤ) • Q.val = 0 := Q.property
    rwa [natCast_zsmul] at h)
  let f : G → U := fun Q => ⟨Q.val, hu Q⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h)
  have : Finite G := Finite.of_injective f hf
  have hg : IsAddPGroup p G := by
    intro Q
    refine ⟨1, ?_⟩
    rw [pow_one, Subtype.ext_iff]
    have h : (p : ℤ) • Q.val = 0 := Q.property
    rw [natCast_zsmul] at h
    exact h
  obtain ⟨k, hk⟩ := IsAddPGroup.iff_card.1 hg
  have hlt : p ^ k < p ^ 2 := by
    have h := Nat.card_le_card_of_injective f hf
    rw [hk, Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h.trans_lt hU
  have hk1 : k ≤ 1 := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right hp.out.pos h)
  let _ := Fintype.ofFinite G
  refine ⟨Finset.univ.image (fun x : G => x.val), Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hk]
    exact (Nat.pow_le_pow_right hp.out.pos hk1).trans (pow_one p).le
  · intro Q hQ
    exact Finset.mem_image.2 ⟨⟨Q, (show (p : ℤ) • Q = 0 by rwa [natCast_zsmul])⟩,
      Finset.mem_univ _, rfl⟩

private lemma fibres_pow [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (a : ℕ) (Q : W.toAffine.Point) :
    ∃ s : Finset W.toAffine.Point, s.card ≤ p ^ a ∧ ∀ P, p ^ a • P = Q → P ∈ s := by
  classical
  induction a generalizing Q with
  | zero => exact ⟨{Q}, by simp, by simp⟩
  | succ a ih =>
    obtain ⟨t, ht, hmem⟩ := torsion_small (p := p) W
    by_cases he : ∃ P : W.toAffine.Point, p • P = Q
    · obtain ⟨U, hU⟩ := he
      choose s hs hm using ih
      refine ⟨t.biUnion fun P => s (P + U), ?_, ?_⟩
      · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun P _ => hs (P + U)).trans ?_)
        rw [Finset.sum_const, smul_eq_mul, pow_succ']
        exact Nat.mul_le_mul_right _ ht
      · intro P hP
        rw [pow_succ, mul_nsmul] at hP
        exact Finset.mem_biUnion.2 ⟨p ^ a • P - U, hmem _ (by rw [smul_sub, hP, hU, sub_self]),
          hm _ P (by rw [sub_add_cancel])⟩
    · refine ⟨∅, by simp, fun P hP => ?_⟩
      rw [pow_succ, mul_nsmul] at hP
      exact (he ⟨_, hP⟩).elim

private lemma x_fibre_le (W : WeierstrassCurve K) [W.IsElliptic]
    (a : ℕ) (t : K) (s : Finset K)
    (h : ∀ x ∈ s, (W.Φ (p ^ a : ℕ)).eval x = t * (W.ΨSq (p ^ a : ℕ)).eval x) :
    s.card ≤ p ^ a := by
  classical
  let n := p ^ a
  have hn : 0 < n := pow_pos hp.out.pos a
  obtain ⟨y, hy⟩ := exists_equation_of_isAlgClosed W t
  let Q : W.toAffine.Point := Point.some t y (W.toAffine.equation_iff_nonsingular.1 hy)
  obtain ⟨u, hu, hmem⟩ := fibres_pow (p := p) W a Q
  let g : W.toAffine.Point → K := fun P => P.xRep 0
  suffices s ⊆ u.image g from (Finset.card_le_card this).trans (Finset.card_image_le.trans hu)
  intro x hx
  obtain ⟨v, hv⟩ := exists_equation_of_isAlgClosed W x
  have h' := W.toAffine.equation_iff_nonsingular.1 hv
  have hx' : (W.Φ n).eval x = t * (W.ΨSq n).eval x := h x hx
  have hd : (W.ΨSq n).eval x ≠ 0 := by
    intro he
    exact XPair.not_both (XPair.coprime_mulBy W hn) x (by rw [hx', he, mul_zero]) he
  have hψ : (W.ψ n).evalEval x v ≠ 0 := by
    intro he
    exact hd (by rw [← W.evalEval_ψ_sq hv (n : ℤ), he, zero_pow two_ne_zero])
  obtain ⟨w, hw, he⟩ := Point.zsmul_some_eq_some_div W h' hψ
  rw [natCast_zsmul] at he
  have hs : n • Point.some x v h' = Q ∨ n • Point.some x v h' = -Q := by
    rw [he]
    exact Point.X_eq_iff.1 ((div_eq_iff hd).2 hx')
  rcases hs with hs | hs
  · exact Finset.mem_image.2 ⟨_, hmem _ hs, rfl⟩
  · exact Finset.mem_image.2 ⟨-Point.some x v h', hmem _ (by rw [smul_neg, hs, neg_neg]), rfl⟩

namespace XPair

open Filter

variable {n : ℕ} {A B P Q : K[X]}

omit [IsAlgClosed K] in
private lemma pencil (h : XPair n A B) (t : K) :
    (A - C t * B).Monic ∧ (A - C t * B).natDegree = n := by
  have hd := (natDegree_C_mul_le t B).trans_lt (h.den.trans_eq h.num.symm)
  exact ⟨(leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans h.monic.leadingCoeff,
    (natDegree_sub_eq_left_of_natDegree_lt hd).trans h.num⟩

omit [IsAlgClosed K] in
private lemma eval_div (hc : IsCoprime A B) (x t : K) (he : A.eval x = t * B.eval x) :
    A.eval x / B.eval x = t := by
  refine (div_eq_iff ?_).2 he
  intro h
  exact not_both hc x (by rw [he, h, mul_zero]) h

omit [IsAlgClosed K] in
private lemma avoid (hc : IsCoprime A B) {S : Set K} (hs : S.Finite) :
    ∀ᶠ t : K in cofinite, ∀ x, A.eval x = t * B.eval x → x ∉ S := by
  apply eventually_cofinite.2
  apply (hs.image fun x => A.eval x / B.eval x).subset
  intro t ht
  change ¬ ∀ x, A.eval x = t * B.eval x → x ∉ S at ht
  push Not at ht
  obtain ⟨x, he, hx⟩ := ht
  exact ⟨x, hx, eval_div hc x t he⟩

private lemma generic_fibre (h : XPair n A B) (hc : IsCoprime A B)
    (hs : derivative A * B - A * derivative B ≠ 0) :
    ∀ᶠ t : K in cofinite, ∃ s : Finset K, s.card = n ∧ ∀ x ∈ s, A.eval x = t * B.eval x := by
  classical
  filter_upwards [avoid hc (finite_setOfPred_isRoot hs)] with t ht
  have hsep : (A - C t * B).Separable := by
    rw [separable_def, coprime_iff]
    intro x hx hy
    rw [eval_sub, eval_mul, eval_C, sub_eq_zero] at hx
    rw [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, sub_eq_zero] at hy
    apply ht x hx
    rw [IsRoot.def, eval_sub, eval_mul, eval_mul, hx, hy]
    ring
  refine ⟨(A - C t * B).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      (h.pencil t).2]
  · intro x hx
    rw [Multiset.mem_toFinset, mem_roots (h.pencil t).1.ne_zero, IsRoot.def,
      eval_sub, eval_mul, eval_C, sub_eq_zero] at hx
    exact hx

omit [IsAlgClosed K] in
private lemma derivatives (h : XPair n A B) (hc : IsCoprime A B)
    (hs : derivative A * B - A * derivative B = 0) : derivative A = 0 ∧ derivative B = 0 := by
  rw [sub_eq_zero] at hs
  have hd : A ∣ derivative A := hc.dvd_of_dvd_mul_right (by rw [hs]; exact dvd_mul_right ..)
  have ha : derivative A = 0 := by
    by_contra he
    exact (natDegree_derivative_lt (h.num.trans_ne h.pos.ne')).not_ge (natDegree_le_of_dvd hd he)
  rw [ha, zero_mul, eq_comm, mul_eq_zero] at hs
  exact ⟨ha, hs.resolve_left h.monic.ne_zero⟩

omit [IsAlgClosed K] in
private lemma wronskian_ne {a : ℕ} (ha : 0 < a) (h : XPair (p ^ a) A B) (hc : IsCoprime A B)
    (hb : B.coeff (p ^ a - 1) ≠ 0) : derivative A * B - A * derivative B ≠ 0 := by
  intro hz
  have hq : 2 ≤ p ^ a := hp.out.two_le.trans (Nat.le_self_pow ha.ne' p)
  have hd := (h.derivatives hc hz).2
  have he := coeff_derivative B (p ^ a - 2)
  rw [hd, coeff_zero, ← Nat.cast_add_one, show p ^ a - 2 + 1 = p ^ a - 1 by omega,
    eq_comm, mul_eq_zero] at he
  have hh := congrArg (fun x : ℕ => (x : K)) (show p ^ a - 1 + 1 = p ^ a by omega)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow ha.ne',
    he.resolve_left hb, zero_add] at hh
  exact one_ne_zero hh

private lemma one_fibre {a : ℕ} (h : XPair (p ^ a) P Q)
    (ht : ∀ᶠ t : K in cofinite, ∀ x y : K, P.eval x = t * Q.eval x →
      P.eval y = t * Q.eval y → x = y) :
    ∃ b c : K, P = X ^ p ^ a + C b ∧ Q = C c := by
  have he : ∀ᶠ t : K in cofinite, ∃ d : K, P - C t * Q = X ^ p ^ a - C d := by
    filter_upwards [ht] with t ht'
    obtain ⟨hm, hd⟩ := h.pencil t
    have hne : (P - C t * Q).degree ≠ 0 := by
      intro hz
      rw [natDegree, hz] at hd
      exact h.pos.ne' hd.symm
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ hne
    have hroots : (P - C t * Q).roots = Multiset.replicate (p ^ a) u := by
      refine Multiset.eq_replicate.2 ⟨IsAlgClosed.card_roots_eq_natDegree.trans hd, ?_⟩
      intro y hy
      rw [mem_roots hm.ne_zero] at hy
      rw [IsRoot.def, eval_sub, eval_mul, eval_C, sub_eq_zero] at hy hu
      exact ht' y u hy hu
    refine ⟨u ^ p ^ a, ?_⟩
    have hP := (IsAlgClosed.splits _).eq_prod_roots_of_monic hm
    rwa [hroots, Multiset.map_replicate, Multiset.prod_replicate, sub_pow_char_pow,
      ← C_pow] at hP
  obtain ⟨t, d, ht'⟩ := he.exists
  obtain ⟨s, hst, e, hs⟩ := ((eventually_cofinite_ne t).and he).exists
  have hq : Q = C ((d - e) / (t - s)) := by
    have hz := sub_ne_zero.mpr hst.symm
    apply mul_left_cancel₀ (show C (t - s) ≠ 0 from C_ne_zero.2 hz)
    rw [← C_mul, mul_div_cancel₀ _ hz, C_sub, C_sub]
    linear_combination hs - ht'
  refine ⟨t * ((d - e) / (t - s)) - d, _, ?_, hq⟩
  rw [hq] at ht'
  rw [C_sub, C_mul]
  linear_combination ht'

end XPair

namespace XPair

open Filter

variable {a : ℕ} {A B P Q : K[X]}

private lemma at_most_one (h : XPair (p ^ a) A B) (hc : IsCoprime A B)
    (g : XPair (p ^ a) P Q) (gc : IsCoprime P Q) (W : WeierstrassCurve K) [W.IsElliptic]
    (hu : homComp (p ^ a) P A B = W.Φ (p ^ a : ℕ))
    (hv : homComp (p ^ a) Q A B = W.ΨSq (p ^ a : ℕ))
    (hs : derivative A * B - A * derivative B ≠ 0) :
    ∀ᶠ t : K in cofinite, ∀ x y : K, P.eval x = t * Q.eval x →
      P.eval y = t * Q.eval y → x = y := by
  classical
  have he := eventually_cofinite.mp (h.generic_fibre hc hs)
  filter_upwards [avoid gc he] with t ht
  intro x y hx hy
  obtain ⟨s, hs, hx'⟩ := not_not.mp (ht x hx)
  obtain ⟨u, hu', hy'⟩ := not_not.mp (ht y hy)
  by_contra hxy
  have hd : Disjoint s u := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hxy ((eval_div hc z x (hx' z hz)).symm.trans (eval_div hc z y (hy' z hz')))
  have key (z w : K) (hw : P.eval w = t * Q.eval w) (hz : A.eval z = w * B.eval z) :
      (W.Φ (p ^ a : ℕ)).eval z = t * (W.ΨSq (p ^ a : ℕ)).eval z := by
    rw [← hu, ← hv, eval_homComp, eval_homComp, hz, homEval_mul _ g.num.le,
      homEval_mul _ g.den.le, hw, mul_assoc]
  have hf := x_fibre_le (p := p) W a t (s ∪ u) (by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => key z x hx (hx' z h))
      (fun h => key z y hy (hy' z h)))
  rw [Finset.card_union_of_disjoint hd, hs, hu'] at hf
  have := h.pos
  omega

/-- On an elliptic curve over an algebraically closed field of characteristic `p`, let `A / B`
and `P / Q` be coprime `XPair`s of degree `p ^ a`, `0 < a`, such that `P / Q` after `A / B` is
`Φ (p ^ a) / ΨSq (p ^ a)`. If `B` has degree `p ^ a - 1`, then `P / Q` is
`(X ^ p ^ a + b) / c`. -/
public lemma purely_inseparable_of_composite (h : XPair (p ^ a) A B) (hc : IsCoprime A B)
    (g : XPair (p ^ a) P Q) (gc : IsCoprime P Q) (W : WeierstrassCurve K) [W.IsElliptic]
    (hu : homComp (p ^ a) P A B = W.Φ (p ^ a : ℕ))
    (hv : homComp (p ^ a) Q A B = W.ΨSq (p ^ a : ℕ))
    (ha : 0 < a) (hs : B.coeff (p ^ a - 1) ≠ 0) :
    ∃ b c : K, P = X ^ p ^ a + C b ∧ Q = C c :=
  g.one_fibre (h.at_most_one hc g gc W hu hv (wronskian_ne ha h hc hs))

/-- On an elliptic curve over an algebraically closed field of characteristic `p`, if a coprime
`XPair` `A / B` of degree `p` after itself is `Φ p / ΨSq p`, then `A / B` is
`(X ^ p + b) / c`. -/
public lemma purely_inseparable_of_square (h : XPair p A B) (hc : IsCoprime A B)
    (W : WeierstrassCurve K) [W.IsElliptic] (hu : homComp p A A B = W.Φ p)
    (hv : homComp p B A B = W.ΨSq p) :
    ∃ b c : K, A = X ^ p + C b ∧ B = C c := by
  by_cases hs : derivative A * B - A * derivative B = 0
  · obtain ⟨ha, hb⟩ := h.derivatives hc hs
    have he := expand_contract p ha hp.out.ne_zero
    have hf := expand_contract p hb hp.out.ne_zero
    have hd := congrArg natDegree he
    rw [natDegree_expand, h.num] at hd
    have hd' : (contract p A).natDegree = 1 := Nat.eq_of_mul_eq_mul_right hp.out.pos
      (by simpa using hd)
    have hn : (contract p B).natDegree = 0 := by
      have hh := congrArg natDegree hf
      rw [natDegree_expand] at hh
      by_contra! hj
      have h1 := Nat.mul_le_mul_right p (Nat.one_le_iff_ne_zero.2 hj)
      rw [one_mul, hh] at h1
      exact h.den.not_ge h1
    have hm : (contract p A).Monic := by
      have hl := h.monic.leadingCoeff
      rwa [← he, leadingCoeff_expand hp.out.pos] at hl
    refine ⟨(contract p A).coeff 0, (contract p B).coeff 0, ?_, ?_⟩
    · rw [hm.eq_X_add_C hd'] at he
      rwa [map_add, expand_X, expand_C, eq_comm] at he
    · rw [eq_C_of_natDegree_eq_zero hn] at hf
      rwa [expand_C, eq_comm] at hf
  have h₁ : XPair (p ^ 1) A B := by simpa using h
  have ht := h₁.at_most_one hc h₁ hc W (by simpa using hu) (by simpa using hv) hs
  obtain ⟨t, ht', s, hs', he⟩ := (ht.and (h.generic_fibre hc hs)).exists
  have hl : s.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => ht' x y (he x hx) (he y hy)
  exact (hp.out.one_lt.not_ge (hs' ▸ hl)).elim

end XPair

end Fibres

end MetaMathlibExt.OrdinaryTraces.Internal
