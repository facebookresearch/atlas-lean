/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Order.Interval.Set.Infinite
import MathlibExt.FieldTheory.Hilbertian.SeparableModel
import MathlibExt.FieldTheory.Hilbertian.BranchRelation
import MathlibExt.FieldTheory.Hilbertian.ContinuousBranches

/-!
# Real branches at infinity of an algebraic function

For a monic polynomial `G` over `ℤ[t]`, the real roots of `G(c, Y)` for large real `c` are the
values of finitely many smooth real branches. Use the monic radical of `G` and apply the implicit
function theorem away from the zeros of its Bézout coefficient. The derivatives are algebraic, so
each of them is either eventually zero or eventually without zeros, and the branches grow at most
polynomially (Cauchy's bound). For a smooth function of polynomial growth whose derivatives do not
oscillate, either some derivative vanishes eventually, and the function is eventually a
polynomial, or the derivative of order one more than the growth exponent tends to zero without
vanishing: otherwise it is eventually bounded away from zero with a constant sign, and integrating
it gives a growth larger than allowed. This replaces Puiseux expansions at infinity.
-/

open Polynomial Filter
open scoped ContDiff Topology

namespace MathlibExt.Hilbertian.Internal

/- `g` is a chain of successive derivatives on `(T, ∞)`: `g (n + 1)` is the derivative of `g n`
at every point of `(T, ∞)`. -/
def DerivChain (g : ℕ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ n : ℕ, ∀ t : ℝ, T < t → HasDerivAt (g n) (g (n + 1) t) t

/- The monic radical has the same real roots and the Bézout coefficient `d` is nonzero
outside a bounded set of parameters, so the roots there are simple. -/
theorem exists_simple_model (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic) :
    ∃ (H : Polynomial (Polynomial ℝ)) (T : ℝ), ∀ c : ℝ, T < c → ∀ y : ℝ,
      ((((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
          (Polynomial.evalRingHom c)).IsRoot y ↔ (H.map (Polynomial.evalRingHom c)).IsRoot y) ∧
        ((H.map (Polynomial.evalRingHom c)).IsRoot y →
          (H.derivative.map (Polynomial.evalRingHom c)).eval y ≠ 0)) := by
  obtain ⟨H, d, U, V, _, hd, huv, hdiv, hroot⟩ := exists_monic_separable_model G hmon
  obtain ⟨M, hM⟩ := (Polynomial.finite_setOfPred_isRoot hd).bddAbove
  refine ⟨H, M, fun c hc y ↦ ⟨⟨hroot c y, ?_⟩, ?_⟩⟩
  · intro hy
    obtain ⟨Z, hZ⟩ := hdiv
    rw [hZ, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
      show (H.map (Polynomial.evalRingHom c)).eval y = 0 from hy, zero_mul]
  · intro hy he
    have h := congrArg (fun P : Polynomial (Polynomial ℝ) ↦
      (P.map (Polynomial.evalRingHom c)).eval y) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      show (H.map (Polynomial.evalRingHom c)).eval y = 0 from hy, he, mul_zero, add_zero,
      Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom] at h
    exact hc.not_ge (hM (show c ∈ {t | d.IsRoot t} from h.symm))

/- Evaluation of a polynomial over `ℝ[t]` is smooth on the plane. -/
private lemma contDiff_bivariate_eval (H : Polynomial (Polynomial ℝ)) :
    ContDiff ℝ ∞ (fun v : ℝ × ℝ ↦ (H.map (Polynomial.evalRingHom v.1)).eval v.2) := by
  simp_rw [eval_bivariate_sum]
  refine ContDiff.sum fun i _ ↦ ?_
  have h := (Polynomial.contDiff_aeval (𝕜 := ℝ) (H.coeff i) ∞)
  simp only [Polynomial.coe_aeval_eq_eval] at h
  exact (h.comp contDiff_fst).mul (contDiff_snd.pow i)

/- **Smoothness of a branch of simple roots** (implicit function theorem). A continuous function
on `(T, ∞)` whose values are simple roots of `H(t, Y)` starts a chain of derivatives there: it is
locally the implicit function, with derivative `-H_t / H_Y` at the branch, a smooth function of
`t` and the branch, so it is smooth by induction. -/
theorem exists_derivChain_of_simple_root (H : Polynomial (Polynomial ℝ)) {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi T))
    (hroot : ∀ t : ℝ, T < t → (H.map (Polynomial.evalRingHom t)).IsRoot (f t))
    (hs : ∀ t : ℝ, T < t → (H.derivative.map (Polynomial.evalRingHom t)).eval (f t) ≠ 0) :
    ∃ g : ℕ → ℝ → ℝ, (∀ t : ℝ, T < t → g 0 t = f t) ∧ DerivChain g T := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun v ↦ (H.map (Polynomial.evalRingHom v.1)).eval v.2 :=
    ⟨_, rfl⟩
  have hFc : ContDiff ℝ ∞ F := hF ▸ contDiff_bivariate_eval H
  have hloc : ∀ t₀ : ℝ, T < t₀ → ContDiffAt ℝ ∞ f t₀ := by
    intro t₀ ht₀
    have cdf : ContDiffAt ℝ ∞ F (t₀, f t₀) := hFc.contDiffAt
    have hpn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hpartial : HasDerivAt (fun y ↦ F (t₀, y))
        ((H.derivative.map (Polynomial.evalRingHom t₀)).eval (f t₀)) (f t₀) := by
      have := Polynomial.hasDerivAt (H.map (Polynomial.evalRingHom t₀)) (f t₀)
      rw [Polynomial.derivative_map] at this
      rw [hF]
      exact this
    have h1 : HasFDerivAt (fun y : ℝ ↦ ((t₀, y) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) (f t₀) :=
      (hasFDerivAt_const t₀ (f t₀)).prodMk (hasFDerivAt_id (f t₀))
    have hdiff : DifferentiableAt ℝ F (t₀, f t₀) := hFc.differentiable (by simp) _
    have h2 := hdiff.hasFDerivAt.comp (f t₀) h1
    have e : fderiv ℝ F (t₀, f t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((H.derivative.map (Polynomial.evalRingHom t₀)).eval (f t₀))) :=
      h2.unique hpartial.hasFDerivAt
    have hc := hs t₀ ht₀
    have hinv : (fderiv ℝ F (t₀, f t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      rw [e]
      refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((H.derivative.map (Polynomial.evalRingHom t₀)).eval (f t₀))⁻¹) ?_ ?_
      · ext; simp [hc]
      · ext; simp [hc]
    have hψ := cdf.contDiffAt_implicitFunction hpn hinv
    have heq := cdf.eventually_apply_eq_iff_implicitFunction hpn hinv
    -- f agrees with the implicit function near t₀
    have htend : Tendsto (fun t ↦ ((t, f t) : ℝ × ℝ)) (𝓝 t₀) (𝓝 (t₀, f t₀)) :=
      (continuousAt_id.prodMk ((hf t₀ ht₀).continuousAt (Ioi_mem_nhds ht₀))).tendsto
    have hev : ∀ᶠ t in 𝓝 t₀, cdf.implicitFunction hpn hinv t = f t := by
      filter_upwards [htend.eventually heq, Ioi_mem_nhds ht₀] with t h ht
      apply h.mp
      rw [hF]
      have h1 := hroot t ht
      have h2 := hroot t₀ ht₀
      simp only [Polynomial.IsRoot.def] at h1 h2
      simp only [h1, h2]
    exact hψ.congr_of_eventuallyEq (hev.mono fun t ht ↦ ht.symm)
  have hon : ContDiffOn ℝ ∞ f (Set.Ioi T) := fun t ht ↦ (hloc t ht).contDiffWithinAt
  have hU : UniqueDiffOn ℝ (Set.Ioi T) := isOpen_Ioi.uniqueDiffOn
  refine ⟨fun n ↦ iteratedDerivWithin n f (Set.Ioi T), fun t _ ↦ by simp, fun n t ht ↦ ?_⟩
  have hd := hon.differentiableOn_iteratedDerivWithin (m := n)
    (by exact_mod_cast WithTop.coe_lt_top _) hU
  have hdt : DifferentiableAt ℝ (iteratedDerivWithin n f (Set.Ioi T)) t :=
    (hd t ht).differentiableAt (Ioi_mem_nhds ht)
  have := hdt.hasDerivAt
  change HasDerivAt (iteratedDerivWithin n f (Set.Ioi T))
    (iteratedDerivWithin (n + 1) f (Set.Ioi T) t) t
  rw [iteratedDerivWithin_succ, derivWithin_of_isOpen isOpen_Ioi ht]
  exact this

/- **Smooth real branches** (implicit function theorem). For a monic polynomial `G` over `ℤ[t]`
there are `T` and finitely many smooth functions on `(T, ∞)`, given by their chains of
derivatives, whose values at each `c > T` are roots of `G(c, Y)` and include all its real roots.

Far out the real roots are simple roots of a squarefree model (`exists_simple_model`), given by
finitely many continuous branches (`exists_continuous_branches_of_sorted`), each smooth by the
implicit function theorem (`exists_derivChain_of_simple_root`). -/
theorem exists_smooth_real_branches (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic) :
    ∃ (T : ℝ) (s : ℕ) (g : Fin s → ℕ → ℝ → ℝ),
      (∀ c : ℝ, T < c → ∀ y : ℝ,
        ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
          (Polynomial.evalRingHom c)).IsRoot y → ∃ i, g i 0 c = y) ∧
      (∀ i, DerivChain (g i) T) ∧
      ∀ i, ∀ t : ℝ, T < t → ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
        (Polynomial.evalRingHom t)).IsRoot (g i 0 t) := by
  obtain ⟨H, T₀, hH⟩ := exists_simple_model G hmon
  obtain ⟨T', s, f, hT', hcont, hroot, hcover⟩ :=
    exists_continuous_branches_of_sorted H (fun c hc y hy ↦ (hH c hc y).2 hy)
  have hg (i : Fin s) := exists_derivChain_of_simple_root H (hcont i) (hroot i)
    (fun t ht ↦ (hH t (lt_of_le_of_lt hT' ht) (f i t)).2 (hroot i t ht))
  choose g hg0 hgc using hg
  refine ⟨T', s, g, fun c hc y hy ↦ ?_, hgc, fun i t ht ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hcover c hc y ((hH c (lt_of_le_of_lt hT' hc) y).1.mp hy)
    exact ⟨i, (hg0 i c hc).trans hi⟩
  · rw [hg0 i t ht]
    exact (hH t (lt_of_le_of_lt hT' ht) (f i t)).1.mpr (hroot i t ht)

/- **Non-oscillation of continuous algebraic functions.** A continuous function on `(T, ∞)`
satisfying a nonzero polynomial equation over `ℝ[t]` is eventually zero or eventually without
zeros: at the last zero before a point where it does not vanish, the equation divided by the
largest power of the variable would vanish at zero, which happens only at finitely many `t`. -/
theorem eventually_zero_or_ne_of_algebraic {z : ℝ → ℝ} {T : ℝ} (hz : ContinuousOn z (Set.Ioi T))
    {Q : Polynomial (Polynomial ℝ)} (hQ : Q ≠ 0)
    (hrel : ∀ t : ℝ, T < t → (Q.map (Polynomial.evalRingHom t)).eval (z t) = 0) :
    (∃ T' : ℝ, ∀ t : ℝ, T' < t → z t = 0) ∨ ∃ T' : ℝ, ∀ t : ℝ, T' < t → z t ≠ 0 := by
  classical
  obtain ⟨Q₀, hQm, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  rw [map_zero, sub_zero] at hQm hndvd
  have hQ₀ : Q₀.coeff 0 ≠ 0 := fun h ↦ hndvd (Polynomial.X_dvd_iff.mpr h)
  obtain ⟨M, hM⟩ := (Polynomial.finite_setOfPred_isRoot hQ₀).bddAbove
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = max T M := ⟨_, rfl⟩
  have hTT₁ : T ≤ T₁ := hT₁ ▸ le_max_left _ _
  have hr : ∀ t : ℝ, T₁ < t → (Q₀.coeff 0).eval t ≠ 0 := fun t ht h ↦ by
    have := hM (show t ∈ {x | (Q₀.coeff 0).IsRoot x} from h)
    have : M ≤ T₁ := hT₁ ▸ le_max_right _ _
    linarith
  -- the composite is continuous on (T, ∞)
  have hφeq : ∀ t : ℝ, (Q₀.map (Polynomial.evalRingHom t)).eval (z t) =
      ∑ i ∈ Finset.range (Q₀.natDegree + 1), (Q₀.coeff i).eval t * z t ^ i := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  have hφc : ContinuousOn (fun t ↦ (Q₀.map (Polynomial.evalRingHom t)).eval (z t))
      (Set.Ioi T) := by
    simp_rw [hφeq]
    exact continuousOn_finsetSum _ fun i _ ↦
      (Polynomial.continuous (Q₀.coeff i)).continuousOn.mul (hz.pow i)
  by_contra hcon
  push Not at hcon
  obtain ⟨hnz, hz0⟩ := hcon
  obtain ⟨t₁, ht₁, hzt₁⟩ := hz0 T₁
  obtain ⟨t₂, ht₂, hzt₂⟩ := hnz t₁
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ioi T := fun t ht ↦ by
    change T < t; linarith [ht.1]
  have hSc : IsClosed (Set.Icc t₁ t₂ ∩ z ⁻¹' {0}) :=
    (hz.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : (Set.Icc t₁ t₂ ∩ z ⁻¹' {0}).Nonempty := ⟨t₁, ⟨le_rfl, ht₂.le⟩, hzt₁⟩
  have hSbdd : BddAbove (Set.Icc t₁ t₂ ∩ z ⁻¹' {0}) := ⟨t₂, fun t ht ↦ ht.1.2⟩
  have hτS := hSc.csSup_mem hSne hSbdd
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = sSup (Set.Icc t₁ t₂ ∩ z ⁻¹' {0}) := ⟨_, rfl⟩
  rw [← hτ] at hτS
  have hzτ : z τ = 0 := hτS.2
  have hτ2 : τ < t₂ := lt_of_le_of_ne hτS.1.2 (fun h ↦ hzt₂ (h ▸ hzτ))
  have hne : ∀ t : ℝ, τ < t → t ≤ t₂ → z t ≠ 0 := fun t h1 h2 h3 ↦
    (not_le.mpr h1) (hτ ▸ le_csSup hSbdd ⟨⟨by linarith [hτS.1.1], h2⟩, h3⟩)
  have hzero : ∀ t ∈ Set.Ioc τ t₂, (Q₀.map (Polynomial.evalRingHom t)).eval (z t) = 0 := by
    intro t ht
    have h := hrel t (by linarith [hτS.1.1, ht.1])
    rw [hQm, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hne t ht.1 ht.2))
  have hsub2 : Set.Icc τ t₂ ⊆ Set.Ioi T := fun t ht ↦ by
    change T < t; linarith [ht.1, hτS.1.1]
  have hZc : IsClosed (Set.Icc τ t₂ ∩
      (fun t ↦ (Q₀.map (Polynomial.evalRingHom t)).eval (z t)) ⁻¹' {0}) :=
    (hφc.mono hsub2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcl : closure (Set.Ioc τ t₂) ⊆ Set.Icc τ t₂ ∩
      (fun t ↦ (Q₀.map (Polynomial.evalRingHom t)).eval (z t)) ⁻¹' {0} :=
    closure_minimal (fun t ht ↦ ⟨Set.Ioc_subset_Icc_self ht, hzero t ht⟩) hZc
  rw [closure_Ioc hτ2.ne] at hcl
  have hτz := (hcl ⟨le_rfl, hτ2.le⟩).2
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hzτ] at hτz
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hτz
  exact hr τ (by linarith [hτS.1.1]) hτz

/- **Derivatives of algebraic branches do not oscillate.** If a smooth function on `(T, ∞)` takes
values among the roots of `G(t, Y)` for a monic `G` over `ℤ[t]`, each of its derivatives is
eventually zero or eventually without zeros.

Each derivative satisfies a nonzero polynomial equation far out (`exists_relation_of_derivChain`),
and a continuous solution of such an equation does not oscillate
(`eventually_zero_or_ne_of_algebraic`). -/
theorem eventually_zero_or_ne_of_branch (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic) {T : ℝ}
    {g : ℕ → ℝ → ℝ} (hg : DerivChain g T)
    (hroot : ∀ t : ℝ, T < t → ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
      (Polynomial.evalRingHom t)).IsRoot (g 0 t)) (n : ℕ) :
    (∃ T' : ℝ, ∀ t : ℝ, T' < t → g n t = 0) ∨ ∃ T' : ℝ, ∀ t : ℝ, T' < t → g n t ≠ 0 := by
  obtain ⟨Q, T', hQ, hTT', hrel⟩ := exists_relation_of_derivChain G hmon hg hroot n
  exact eventually_zero_or_ne_of_algebraic
    (fun t ht ↦ (hg n t (lt_of_le_of_lt hTT' ht)).continuousAt.continuousWithinAt) hQ hrel

/- **Polynomial growth of the roots** (Cauchy's bound). The real roots of `G(c, Y)` for a monic
`G` over `ℤ[t]` are at most `C * c ^ D` in absolute value for `c ≥ 1`. -/
theorem exists_root_bound (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic) :
    ∃ (C : ℝ) (D : ℕ), ∀ c : ℝ, 1 ≤ c → ∀ y : ℝ,
      ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
        (Polynomial.evalRingHom c)).IsRoot y → |y| ≤ C * c ^ D := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℕ → Polynomial ℝ, q = fun i ↦ (G.coeff i).map (Int.castRingHom ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ i ∈ Finset.range G.natDegree,
      ∑ j ∈ Finset.range ((q i).natDegree + 1), |(q i).coeff j| := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∑ i ∈ Finset.range G.natDegree, (q i).natDegree := ⟨_, rfl⟩
  refine ⟨A + 1, D, fun c hc y hy ↦ ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, p = (G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
      (Polynomial.evalRingHom c) := ⟨_, rfl⟩
  rw [← hp] at hy
  have hpm : p.Monic := by rw [hp]; exact (hmon.map _).map _
  have hpdeg : p.natDegree = G.natDegree := by
    rw [hp, (hmon.map _).natDegree_map, hmon.natDegree_map]
  have hcoeff (i : ℕ) : p.coeff i = (q i).eval c := by
    rw [hp, hq]
    simp [Polynomial.coeff_map]
  have hb := Polynomial.IsRoot.norm_lt_cauchyBound hpm.ne_zero hy
  rw [Polynomial.cauchyBound, hpm.leadingCoeff, nnNorm_one, div_one, hpdeg] at hb
  have hc0 : 0 ≤ c := by linarith
  have hcoef (i : ℕ) (hi : i ∈ Finset.range G.natDegree) :
      |(q i).eval c| ≤ (∑ j ∈ Finset.range ((q i).natDegree + 1), |(q i).coeff j|) * c ^ D := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hc0 j)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc ?_) (abs_nonneg _)
    have hj' : j ≤ (q i).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hD]
    exact hj'.trans (Finset.single_le_sum (f := fun i ↦ (q i).natDegree)
      (fun _ _ ↦ Nat.zero_le _) hi)
  have hsup : (((Finset.range G.natDegree).sup fun i ↦ ‖p.coeff i‖₊ : NNReal) : ℝ) ≤
      A * c ^ D := by
    have h1 : ((Finset.range G.natDegree).sup fun i ↦ ‖p.coeff i‖₊) ≤
        ∑ i ∈ Finset.range G.natDegree, ‖p.coeff i‖₊ :=
      Finset.sup_le fun i hi ↦ Finset.single_le_sum (f := fun i ↦ ‖p.coeff i‖₊)
        (fun _ _ ↦ zero_le) hi
    refine (NNReal.coe_le_coe.mpr h1).trans ?_
    rw [NNReal.coe_sum, hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [coe_nnNorm, Real.norm_eq_abs, hcoeff]
    exact hcoef i hi
  have hy' : |y| < A * c ^ D + 1 := by
    have := NNReal.coe_lt_coe.mpr hb
    rw [NNReal.coe_add, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs] at this
    linarith
  have hcD : 1 ≤ c ^ D := one_le_pow₀ hc
  nlinarith

/- A function with zero derivative on `(a, ∞)` is constant there. -/
private lemma eq_of_hasDerivAt_zero {h : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t : ℝ, a < t → HasDerivAt h 0 t) {s t : ℝ} (hs : a < s) (ht : a < t) :
    h s = h t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  rcases hst.lt_or_eq with hlt | rfl
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hlt
      (fun x hx ↦ (hd x (lt_of_lt_of_le hs hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd x (hs.trans hx.1))
    have hc'' : (h t - h s) / (t - s) = 0 := hc'.symm
    rcases div_eq_zero_iff.mp hc'' with h1 | h1
    · linarith
    · exact absurd h1 (sub_ne_zero.mpr hlt.ne')
  · rfl

/- An antiderivative of a real polynomial. -/
private lemma exists_antiderivative (q : Polynomial ℝ) : ∃ Q : Polynomial ℝ, derivative Q = q := by
  refine ⟨∑ i ∈ q.support, C (q.coeff i / (i + 1)) * X ^ (i + 1), ?_⟩
  rw [map_sum]
  conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
  congr 2
  have : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/- A function whose derivative on `(a, ∞)` is a polynomial is a polynomial there. -/
private lemma exists_poly_of_deriv_poly {h h₁ : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t : ℝ, a < t → HasDerivAt h (h₁ t) t) {q : Polynomial ℝ}
    (hq : ∀ t : ℝ, a < t → h₁ t = q.eval t) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, a < t → h t = P.eval t := by
  obtain ⟨Q, hQ⟩ := exists_antiderivative q
  have hzero : ∀ t : ℝ, a < t → HasDerivAt (fun x ↦ h x - Q.eval x) 0 t := by
    intro t ht
    have := (hd t ht).sub (Polynomial.hasDerivAt Q t)
    rw [hQ, ← hq t ht, sub_self] at this
    exact this
  refine ⟨Q + C (h (a + 1) - Q.eval (a + 1)), fun t ht ↦ ?_⟩
  have := eq_of_hasDerivAt_zero hzero ht (by linarith : a < a + 1)
  rw [Polynomial.eval_add, Polynomial.eval_C]
  linarith

/- If a derivative in a chain vanishes on `(a, ∞)`, the function is a polynomial there. -/
private lemma exists_poly_of_eventually_zero : ∀ (n : ℕ) {g : ℕ → ℝ → ℝ} {a : ℝ},
    (∀ j : ℕ, ∀ t : ℝ, a < t → HasDerivAt (g j) (g (j + 1) t) t) →
    (∀ t : ℝ, a < t → g n t = 0) → ∃ P : Polynomial ℝ, ∀ t : ℝ, a < t → g 0 t = P.eval t
  | 0, g, a, _, hz => ⟨0, fun t ht ↦ by rw [hz t ht, Polynomial.eval_zero]⟩
  | n + 1, g, a, hg, hz => by
    obtain ⟨q, hq⟩ := exists_poly_of_eventually_zero n (g := fun j ↦ g (j + 1))
      (fun j t ht ↦ hg (j + 1) t ht) hz
    exact exists_poly_of_deriv_poly (hg 0) hq

/- A continuous function without zeros on `(a, ∞)` has a constant sign there. -/
private lemma pos_or_neg_of_ne_zero {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Set.Ioi a))
    (hne : ∀ t : ℝ, a < t → f t ≠ 0) :
    (∀ t : ℝ, a < t → 0 < f t) ∨ ∀ t : ℝ, a < t → f t < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨s, hs, hfs⟩, ⟨t, ht, hft⟩⟩ := hcon
  have hfs' : f s < 0 := lt_of_le_of_ne hfs (hne s hs)
  have hft' : 0 < f t := lt_of_le_of_ne hft (hne t ht).symm
  obtain ⟨x, hx, hfx⟩ := isPreconnected_Ioi.intermediate_value (show s ∈ Set.Ioi a from hs)
    (show t ∈ Set.Ioi a from ht) hc ⟨hfs'.le, hft'.le⟩
  exact hne x hx hfx

/- Integrating a lower bound `c t ^ m` on the derivative. -/
private lemma integrate_lower_bound {h h₁ : ℝ → ℝ} {a c : ℝ} {m : ℕ}
    (hd : ∀ t : ℝ, a < t → HasDerivAt h (h₁ t) t) (hc : 0 < c)
    (hb : ∀ t : ℝ, a < t → c * t ^ m ≤ h₁ t) :
    ∃ a' : ℝ, ∀ t : ℝ, a' < t → c / (2 * (m + 1)) * t ^ (m + 1) ≤ h t := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hφ : MonotoneOn (fun x ↦ h x - c / (m + 1) * x ^ (m + 1)) (Set.Ioi a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a)
      (f' := fun x ↦ h₁ x - c / (m + 1) * (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1))) ?_ ?_ ?_
    · intro x hx
      exact ((hd x hx).sub ((hasDerivAt_pow (m + 1) x).const_mul
        (c / (m + 1)))).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact ((hd x hx).sub ((hasDerivAt_pow (m + 1) x).const_mul (c / (m + 1)))).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have h1 := hb x hx
      have e : c / (m + 1) * (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1)) = c * x ^ m := by
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp
      linarith
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = max a 0 + 1 := ⟨_, rfl⟩
  have hab : a < b := by rw [hb']; linarith [le_max_left a 0]
  have hb1 : 1 ≤ b := by rw [hb']; linarith [le_max_right a 0]
  obtain ⟨φb, hφb⟩ : ∃ φb : ℝ, φb = h b - c / (m + 1) * b ^ (m + 1) := ⟨_, rfl⟩
  refine ⟨max b (2 * (m + 1) * |φb| / c), fun t ht ↦ ?_⟩
  have htb : b < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htK : 2 * (m + 1) * |φb| / c < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht1 : 1 ≤ t := hb1.trans htb.le
  have hpow : t ≤ t ^ (m + 1) := le_self_pow₀ ht1 (Nat.succ_ne_zero m)
  have hmon := hφ (show a < b from hab) (show a < t from hab.trans htb) htb.le
  simp only at hmon
  have key : |φb| < c / (2 * (m + 1)) * t := by
    rw [div_lt_iff₀ hc] at htK
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  have habs : -φb ≤ |φb| := neg_le_abs _
  have hK : c / (2 * (m + 1)) * t ≤ c / (2 * (m + 1)) * t ^ (m + 1) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have e : c / (m + 1) * t ^ (m + 1) = 2 * (c / (2 * (m + 1)) * t ^ (m + 1)) := by
    field_simp
  rw [← hφb] at hmon
  linarith

/- A chain whose derivative of order `k` is positive and monotone on `(a, ∞)`, and whose function
grows at most like `t ^ (k - 1)`, has its derivative of order `k` tending to zero. -/
private lemma tendsto_zero_of_pos {g : ℕ → ℝ → ℝ} {a C : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ j : ℕ, ∀ t : ℝ, a < t → HasDerivAt (g j) (g (j + 1) t) t)
    (hgrowth : ∀ t : ℝ, a < t → 1 ≤ t → |g 0 t| ≤ C * t ^ (k - 1))
    (hpos : ∀ t : ℝ, a < t → 0 < g k t)
    (hsign : (∀ t : ℝ, a < t → 0 < g (k + 1) t) ∨ ∀ t : ℝ, a < t → g (k + 1) t < 0) :
    Tendsto (g k) atTop (nhds 0) := by
  by_contra hnot
  have hlow : ∃ ε : ℝ, 0 < ε ∧ ∃ b : ℝ, ∀ t : ℝ, b < t → ε ≤ g k t := by
    rcases hsign with hinc | hdec
    · refine ⟨g k (a + 1), hpos _ (by linarith), a + 1, fun t ht ↦ ?_⟩
      have hm : MonotoneOn (g k) (Set.Ioi a) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a)
          (fun x hx ↦ (hg k x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hg k x hx).hasDerivWithinAt)
          (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hinc x hx).le)
      exact hm (show a < a + 1 by linarith) (show a < t by linarith) ht.le
    · have hm : AntitoneOn (g k) (Set.Ioi a) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi a)
          (fun x hx ↦ (hg k x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hg k x hx).hasDerivWithinAt)
          (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hdec x hx).le)
      by_contra hno
      push Not at hno
      apply hnot
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨t₀, ht₀, hlt⟩ := hno ε hε a
      refine ⟨t₀, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hpos t (by linarith))]
      exact lt_of_le_of_lt (hm (show a < t₀ from ht₀) (show a < t by linarith) ht) hlt
  obtain ⟨ε, hε, b, hb⟩ := hlow
  have hint : ∀ i ≤ k, ∃ c : ℝ, 0 < c ∧ ∃ b' : ℝ, ∀ t : ℝ, b' < t → c * t ^ i ≤ g (k - i) t := by
    intro i
    induction i with
    | zero => intro _; exact ⟨ε, hε, b, fun t ht ↦ by simpa using hb t ht⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, hc, b', hb'⟩ := ih (by omega)
      obtain ⟨a', ha'⟩ := integrate_lower_bound (h := g (k - (i + 1))) (h₁ := g (k - i))
        (a := max a b') (fun t ht ↦ by
          have := hg (k - (i + 1)) t (lt_of_le_of_lt (le_max_left _ _) ht)
          rwa [show k - (i + 1) + 1 = k - i by omega] at this) hc
        (fun t ht ↦ hb' t (lt_of_le_of_lt (le_max_right _ _) ht))
      exact ⟨c / (2 * (i + 1)), by positivity, a', ha'⟩
  obtain ⟨c, hc, b', hb'⟩ := hint k le_rfl
  rw [Nat.sub_self] at hb'
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = max (max a b') (max 1 (C / c)) + 1 := ⟨_, rfl⟩
  have hta : a < t := by
    rw [htdef]; linarith [le_max_left a b', le_max_left (max a b') (max 1 (C / c))]
  have htb : b' < t := by
    rw [htdef]; linarith [le_max_right a b', le_max_left (max a b') (max 1 (C / c))]
  have ht1 : 1 ≤ t := by
    rw [htdef]; linarith [le_max_left 1 (C / c), le_max_right (max a b') (max 1 (C / c))]
  have htC : C / c < t := by
    rw [htdef]; linarith [le_max_right 1 (C / c), le_max_right (max a b') (max 1 (C / c))]
  have h1 := hb' t htb
  have h2 := hgrowth t hta ht1
  have h3 : c * t ^ k ≤ C * t ^ (k - 1) := h1.trans ((le_abs_self _).trans h2)
  have hpk : t ^ k = t * t ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpk] at h3
  have hpos' : 0 < t ^ (k - 1) := by positivity
  have h4 : c * t ≤ C := by
    by_contra h5
    push Not at h5
    have := mul_lt_mul_of_pos_right h5 hpos'
    linarith
  rw [div_lt_iff₀ hc] at htC
  linarith

/- **Polynomial or decaying derivative.** A smooth function of polynomial growth on `(T, ∞)`
whose successive derivatives are each eventually zero or eventually without zeros is eventually a
polynomial, or has a derivative tending to zero at infinity and eventually without zeros. -/
theorem polynomial_or_decaying_of_growth {g : ℕ → ℝ → ℝ} {T : ℝ} (hg : DerivChain g T)
    {C : ℝ} {D : ℕ} (hgrowth : ∀ t : ℝ, 1 ≤ t → T < t → |g 0 t| ≤ C * t ^ D)
    (hosc : ∀ n, (∃ T' : ℝ, ∀ t : ℝ, T' < t → g n t = 0) ∨
      ∃ T' : ℝ, ∀ t : ℝ, T' < t → g n t ≠ 0) :
    ∃ T' : ℝ, T ≤ T' ∧ ((∃ p : Polynomial ℝ, ∀ t : ℝ, T' < t → g 0 t = p.eval t) ∨
      ∃ k : ℕ, Tendsto (g k) atTop (nhds 0) ∧ ∀ t : ℝ, T' < t → g k t ≠ 0) := by
  classical
  by_cases hz : ∃ n ≤ D + 1 + 1, ∃ T' : ℝ, ∀ t : ℝ, T' < t → g n t = 0
  · obtain ⟨n, -, T', hT'⟩ := hz
    obtain ⟨p, hp⟩ := exists_poly_of_eventually_zero n (a := max T T')
      (fun j t ht ↦ hg j t (lt_of_le_of_lt (le_max_left _ _) ht))
      (fun t ht ↦ hT' t (lt_of_le_of_lt (le_max_right _ _) ht))
    exact ⟨max T T', le_max_left _ _, .inl ⟨p, hp⟩⟩
  push Not at hz
  have hne (n : ℕ) (hn : n ≤ D + 1 + 1) : ∃ T' : ℝ, ∀ t : ℝ, T' < t → g n t ≠ 0 := by
    rcases hosc n with ⟨T', hT'⟩ | h
    · obtain ⟨t, ht, hne⟩ := hz n hn T'
      exact absurd (hT' t ht) hne
    · exact h
  obtain ⟨T₁, hT₁⟩ := hne (D + 1) (by omega)
  obtain ⟨T₂, hT₂⟩ := hne (D + 1 + 1) le_rfl
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = max T (max T₁ T₂) := ⟨_, rfl⟩
  have hTa : T ≤ a := ha ▸ le_max_left _ _
  have hT₁a : T₁ ≤ a := ha ▸ le_max_of_le_right (le_max_left _ _)
  have hT₂a : T₂ ≤ a := ha ▸ le_max_of_le_right (le_max_right _ _)
  have hchain : ∀ j : ℕ, ∀ t : ℝ, a < t → HasDerivAt (g j) (g (j + 1) t) t :=
    fun j t ht ↦ hg j t (lt_of_le_of_lt hTa ht)
  have hne1 : ∀ t : ℝ, a < t → g (D + 1) t ≠ 0 := fun t ht ↦ hT₁ t (lt_of_le_of_lt hT₁a ht)
  have hne2 : ∀ t : ℝ, a < t → g (D + 1 + 1) t ≠ 0 := fun t ht ↦ hT₂ t (lt_of_le_of_lt hT₂a ht)
  have hcont (j : ℕ) : ContinuousOn (g j) (Set.Ioi a) :=
    fun t ht ↦ (hchain j t ht).continuousAt.continuousWithinAt
  have hsign2 := pos_or_neg_of_ne_zero (hcont (D + 1 + 1)) hne2
  have hgr : ∀ t : ℝ, a < t → 1 ≤ t → |g 0 t| ≤ C * t ^ (D + 1 - 1) := fun t ht h1 ↦ by
    rw [Nat.add_sub_cancel]
    exact hgrowth t h1 (lt_of_le_of_lt hTa ht)
  refine ⟨a, hTa, .inr ⟨D + 1, ?_, hne1⟩⟩
  rcases pos_or_neg_of_ne_zero (hcont (D + 1)) hne1 with hpos | hneg
  · exact tendsto_zero_of_pos (Nat.succ_pos D) hchain hgr hpos hsign2
  · have h := tendsto_zero_of_pos (g := fun j t ↦ -g j t) (Nat.succ_pos D)
      (fun j t ht ↦ (hchain j t ht).neg)
      (fun t ht h1 ↦ by rw [abs_neg]; exact hgr t ht h1)
      (fun t ht ↦ neg_pos.mpr (hneg t ht))
      (hsign2.symm.imp (fun h t ht ↦ neg_pos.mpr (h t ht)) (fun h t ht ↦ neg_neg_of_pos (h t ht)))
    simpa using h.neg

/- A polynomial over `ℝ[t]` whose evaluation at a polynomial `p` vanishes at infinitely many `t`
has `p` as a root. -/
theorem isRoot_of_eventually_isRoot {Q : Polynomial (Polynomial ℝ)} {p : Polynomial ℝ} {T : ℝ}
    (h : ∀ t : ℝ, T < t → (Q.map (Polynomial.evalRingHom t)).IsRoot (p.eval t)) : Q.IsRoot p := by
  have key (t : ℝ) : (Q.eval p).eval t = (Q.map (Polynomial.evalRingHom t)).eval (p.eval t) := by
    rw [Polynomial.eval_map]
    change (Polynomial.evalRingHom t) (Q.eval₂ (RingHom.id _) p) = _
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.coe_evalRingHom]
  have hinf : {t : ℝ | (Q.eval p).IsRoot t}.Infinite :=
    (Set.Ioi_infinite T).mono fun t ht ↦ by
      change (Q.eval p).eval t = 0
      rw [key]
      exact h t ht
  exact Polynomial.eq_zero_of_infinite_isRoot _ hinf

/- **Real branches at infinity.** For a monic `G` over `ℤ[t]` there are `T` and finitely many real
functions whose values at each `c > T` include all real roots of `G(c, Y)`, each of which is, on
`(T, ∞)`, a polynomial root of `G` or a function with a derivative of some order tending to zero
at infinity and without zeros. -/
public theorem exists_real_branches (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic) :
    ∃ (T : ℝ) (s : ℕ) (f : Fin s → ℝ → ℝ),
      (∀ c : ℝ, T < c → ∀ y : ℝ,
        ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
          (Polynomial.evalRingHom c)).IsRoot y → ∃ i, f i c = y) ∧
      ∀ i, (∃ p : Polynomial ℝ, (∀ t : ℝ, T < t → f i t = p.eval t) ∧
          (G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).IsRoot p) ∨
        ∃ (k : ℕ) (g : ℕ → ℝ → ℝ), g 0 = f i ∧
          (∀ j < k, ∀ t : ℝ, T < t → HasDerivAt (g j) (g (j + 1) t) t) ∧
          Tendsto (g k) atTop (nhds 0) ∧ ∀ t : ℝ, T < t → g k t ≠ 0 := by
  classical
  obtain ⟨T, s, g, hroots, hchain, hbr⟩ := exists_smooth_real_branches G hmon
  obtain ⟨C, D, hC⟩ := exists_root_bound G hmon
  have hdich (i : Fin s) := polynomial_or_decaying_of_growth (hchain i)
    (fun t ht1 hTt ↦ hC t ht1 _ (hbr i t hTt))
    (eventually_zero_or_ne_of_branch G hmon (hchain i) (hbr i))
  choose T' hTT' hT' using hdich
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = T + ∑ i, (T' i - T) := ⟨_, rfl⟩
  have hTS : T ≤ S := by
    rw [hS]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hTT' i))
  have hT'S (i : Fin s) : T' i ≤ S := by
    have := Finset.single_le_sum (f := fun j ↦ T' j - T) (fun j _ ↦ sub_nonneg.mpr (hTT' j))
      (Finset.mem_univ i)
    rw [hS]
    linarith
  refine ⟨S, s, fun i ↦ g i 0, fun c hc y hy ↦ hroots c (lt_of_le_of_lt hTS hc) y hy,
    fun i ↦ ?_⟩
  rcases hT' i with ⟨p, hp⟩ | ⟨k, hk, hne⟩
  · refine .inl ⟨p, fun t ht ↦ hp t (lt_of_le_of_lt (hT'S i) ht),
      isRoot_of_eventually_isRoot (T := T' i) fun t ht ↦ ?_⟩
    rw [← hp t ht]
    exact hbr i t (lt_of_le_of_lt (hTT' i) ht)
  · exact .inr ⟨k, g i, rfl, fun j _ t ht ↦ hchain i j t (lt_of_le_of_lt hTS ht), hk,
      fun t ht ↦ hne t (lt_of_le_of_lt (hT'S i) ht)⟩

end MathlibExt.Hilbertian.Internal
