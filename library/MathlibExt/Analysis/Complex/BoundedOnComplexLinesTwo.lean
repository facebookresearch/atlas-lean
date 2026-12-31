/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BoundedOnComplexLines
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Roots
import MathlibExt.Analysis.Complex.ContDiffOnPi

/-! # Entire functions in two complex variables bounded on infinitely many lines -/

@[expose] public section

open scoped BigOperators ContDiff Nat Topology

namespace MathlibExt.Analysis.ComplexLines

private lemma iteratedFDeriv_slice_eq {f : (Fin 2 → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (x : Fin 2 → ℂ) :
    ∀ (n : ℕ) (z : ℂ),
      iteratedFDeriv ℂ n (fun w : ℂ => f (w • x)) z (fun _ => 1) =
        iteratedFDeriv ℂ n f (z • x) (fun _ => x) := by
  have hsmooth : ContDiff ℂ ∞ f := by
    rw [← contDiffOn_univ]
    exact Complex.contDiffOn_infty_of_differentiableOn_pi isOpen_univ hf.differentiableOn
  intro n
  induction n with
  | zero =>
    intro z
    simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro z
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w : ℂ => f (w • x)) =
        fun w : ℂ => iteratedFDeriv ℂ n f (w • x) (fun _ => x) := by
      ext w
      rw [iteratedDeriv_eq_iteratedFDeriv]
      exact ih w
    rw [hfun]
    have hlt : (n : WithTop ℕ∞) < ∞ :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) le_rfl
    have hd1 : HasFDerivAt (iteratedFDeriv ℂ n f)
        (fderiv ℂ (iteratedFDeriv ℂ n f) (z • x)) (z • x) :=
      ((hsmooth.contDiffAt (x := z • x)).differentiableAt_iteratedFDeriv hlt).hasFDerivAt
    have hd2 : HasDerivAt (fun w : ℂ => w • x) x z := by
      simpa using (hasDerivAt_id z).smul_const x
    have hd3 := hd1.comp_hasDerivAt z hd2
    have hev : HasDerivAt (fun w : ℂ => iteratedFDeriv ℂ n f (w • x) (fun _ => x))
        ((fderiv ℂ (iteratedFDeriv ℂ n f) (z • x) x) (fun _ => x)) z :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin 2 → ℂ) ℂ
        (fun _ => x)).hasFDerivAt.comp_hasDerivAt z hd3
    rw [hev.deriv, iteratedFDeriv_succ_apply_left]
    rfl

private lemma line_slice_const {f : (Fin 2 → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {L : Submodule ℂ (Fin 2 → ℂ)} {v : Fin 2 → ℂ}
    (hspan : L = Submodule.span ℂ {v}) (hb : BoundedOnLine f L) (z : ℂ) :
    f (z • v) = f 0 := by
  obtain ⟨C, hC⟩ := hb
  have hg_diff : Differentiable ℂ (fun w : ℂ => f (w • v)) :=
    hf.comp (differentiable_id.smul_const v)
  have hg_bdd : Bornology.IsBounded (Set.range fun w : ℂ => f (w • v)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hC (w • v) (hspan ▸ Submodule.mem_span_singleton.mpr ⟨w, rfl⟩)
  simpa using hg_diff.apply_eq_apply_of_bounded hg_bdd z 0

private lemma multilinear_diag_eq_zero_of_infinitely_many_slopes {n : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin 2 → ℂ) ℂ)
    {S : Set ℂ} (hS : S.Infinite)
    (hzero : ∀ t ∈ S, M (fun _ => ![1, t]) = 0) :
    ∀ x : Fin 2 → ℂ, M (fun _ => x) = 0 := by
  let a : Fin 2 → ℂ := ![1, 0]
  let b : Fin 2 → ℂ := ![0, 1]
  let P : Polynomial ℂ :=
    ∑ s : Finset (Fin n),
      Polynomial.C (M (fun i => if i ∈ s then b else a)) * Polynomial.X ^ s.card
  have hPeval (t : ℂ) : P.eval t = M (fun _ => ![1, t]) := by
    have hvec : (![1, t] : Fin 2 → ℂ) = a + t • b := by
      ext i; fin_cases i <;> simp [a, b]
    rw [hvec]
    have hexp :
        M (fun _ => a + t • b) =
          ∑ s : Finset (Fin n), t ^ s.card * M (fun i => if i ∈ s then b else a) := by
      have hadd := M.toMultilinearMap.map_add_univ (fun _ => t • b) (fun _ => a)
      have hfn : (fun _ : Fin n => a + t • b) = (fun _ => t • b) + (fun _ => a) := by
        ext i j; simp [add_comm]
      rw [show M (fun _ => a + t • b) = M.toMultilinearMap ((fun _ => t • b) + (fun _ => a))
        from congrArg M hfn, hadd]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsmul :
          s.piecewise (fun _ : Fin n => t • b) (fun _ : Fin n => a) =
            fun i : Fin n => (if i ∈ s then t else (1 : ℂ)) • (if i ∈ s then b else a) := by
        ext i j; by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
      rw [hsmul]
      change M (fun i : Fin n =>
        (if i ∈ s then t else (1 : ℂ)) • (if i ∈ s then b else a)) = _
      rw [M.map_smul_univ]
      simp
    rw [hexp]
    change Polynomial.evalRingHom t P = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    exact hS.mono fun t ht => by
      change P.eval t = 0
      rw [hPeval, hzero t ht]
  have hall (t : ℂ) : M (fun _ => ![1, t]) = 0 := by
    rw [← hPeval, hP0, Polynomial.eval_zero]
  have hnz (x : Fin 2 → ℂ) (hx : x 0 ≠ 0) : M (fun _ => x) = 0 := by
    have hvec : x = x 0 • ![1, x 1 / x 0] := by
      ext i; fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hx]
    rw [hvec]
    have := M.map_smul_univ (fun _ => x 0) (fun _ => ![1, x 1 / x 0])
    simpa [hall (x 1 / x 0)] using this
  intro x
  have htend :
      Filter.Tendsto (fun k : ℕ => M (fun _ => x + ((1 : ℂ) / (k + 1 : ℂ)) • a))
        Filter.atTop (𝓝 (M (fun _ => x))) := by
    have hx_tend :
        Filter.Tendsto (fun k : ℕ => x + ((1 : ℂ) / (k + 1 : ℂ)) • a)
          Filter.atTop (𝓝 (x + (0 : ℂ) • a)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℂ) / (k + 1 : ℂ))
          Filter.atTop (𝓝 (0 : ℂ)) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      exact tendsto_const_nhds.add (h0.smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at hx_tend
    exact (M.cont.comp (continuous_pi fun _ => continuous_id)).continuousAt.tendsto.comp
      hx_tend
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      M (fun _ => x + ((1 : ℂ) / (k + 1 : ℂ)) • a) = 0 := by
    have hbad : {k : ℕ | x 0 + (1 : ℂ) / (k + 1 : ℂ) = 0}.Finite := by
      refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂ => ?_
      simp only [Set.mem_ofPred_eq] at hk₁ hk₂
      have heq : (1 : ℂ) / (k₁ + 1 : ℂ) = (1 : ℂ) / (k₂ + 1 : ℂ) := by
        linear_combination hk₁ - hk₂
      have hk1 : (k₁ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k₁
      have hk2 : (k₂ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k₂
      have hnat : (k₁ + 1 : ℂ) = (k₂ + 1 : ℂ) := by
        field_simp [hk1, hk2] at heq; exact heq.symm
      exact_mod_cast Nat.succ.inj (by exact_mod_cast hnat)
    have hcof :
        ∀ᶠ k : ℕ in Filter.atTop, k ∉ {k : ℕ | x 0 + (1 : ℂ) / (k + 1 : ℂ) = 0} := by
      rw [← Nat.cofinite_eq_atTop]
      exact hbad.compl_mem_cofinite
    refine hcof.mono fun k hk => hnz _ ?_
    simpa [a] using hk
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma infinite_slopes_of_infinite_lines {f : (Fin 2 → ℂ) → ℂ}
    (h : {L : Submodule ℂ (Fin 2 → ℂ) | IsOriginLine L ∧ BoundedOnLine f L}.Infinite) :
    {t : ℂ | BoundedOnLine f (Submodule.span ℂ {![1, t]})}.Infinite := by
  classical
  let good : Set (Submodule ℂ (Fin 2 → ℂ)) :=
    {L | IsOriginLine L ∧ BoundedOnLine f L ∧ L ≠ Submodule.span ℂ {![0, 1]}}
  have hgood_inf : good.Infinite := by
    refine (h.sdiff (Set.finite_singleton (Submodule.span ℂ {![0, 1]}))).mono ?_
    rintro L ⟨⟨hL, hB⟩, hne⟩
    exact ⟨hL, hB, hne⟩
  have hslope_exists (L : Submodule ℂ (Fin 2 → ℂ)) (hL : L ∈ good) :
      ∃ t : ℂ, L = Submodule.span ℂ {![1, t]} ∧ BoundedOnLine f L := by
    rcases hL with ⟨⟨v, hv0, hspan⟩, hB, hne⟩
    have hv_zero : v 0 ≠ 0 := by
      intro hz
      have hv1 : v 1 ≠ 0 := by
        intro h1; apply hv0; ext i; fin_cases i <;> assumption
      apply hne
      rw [hspan]
      have hvec : v = v 1 • ![0, 1] := by ext i; fin_cases i <;> simp [hz]
      conv_lhs => rw [hvec]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (v 1) hv1) (![0, 1] : Fin 2 → ℂ)
    have hvec : v = v 0 • ![1, v 1 / v 0] := by
      ext i; fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hv_zero]
    have hL' : L = Submodule.span ℂ {![1, v 1 / v 0]} := by
      rw [hspan]
      conv_lhs => rw [hvec]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (v 0) hv_zero)
        (![1, v 1 / v 0] : Fin 2 → ℂ)
    exact ⟨v 1 / v 0, hL', hB⟩
  let toSlope : Submodule ℂ (Fin 2 → ℂ) → ℂ :=
    fun L => if hL : L ∈ good then Classical.choose (hslope_exists L hL) else 0
  have hinj : Set.InjOn toSlope good := by
    intro L₁ h₁ L₂ h₂ heq
    dsimp only [toSlope] at heq
    rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    have hs₁ := (Classical.choose_spec (hslope_exists L₁ h₁)).1
    have hs₂ := (Classical.choose_spec (hslope_exists L₂ h₂)).1
    rw [hs₁, hs₂, heq]
  refine (hgood_inf.image hinj).mono ?_
  rintro _ ⟨L, hL, rfl⟩
  dsimp only [toSlope]
  rw [dite_eq_left hL]
  obtain ⟨hs, hB⟩ := Classical.choose_spec (hslope_exists L hL)
  change BoundedOnLine f (Submodule.span ℂ {![1, Classical.choose (hslope_exists L hL)]})
  rwa [← hs]

private lemma complex_eq_at_zero_of_iteratedFDeriv_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h0 : ∀ n : ℕ, 1 ≤ n → iteratedFDeriv ℂ n g 0 (fun _ => 1) = 0) :
    g 1 = g 0 := by
  have hfps := hg.hasFPowerSeriesOnBall (0 : ℂ) (R := (1 : NNReal)) zero_lt_one
  have hsum := hfps.hasSum_iteratedFDeriv (y := (1 : ℂ)) (by simp)
  rw [zero_add] at hsum
  have hsum0 : HasSum (fun n : ℕ =>
      (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)) (g 0) := by
    have hs := hasSum_single (f := fun n : ℕ =>
      (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)) 0 (fun n hn => by
        rw [h0 n (Nat.one_le_iff_ne_zero.mpr hn), smul_zero])
    have hzero : (0! : ℂ)⁻¹ • iteratedFDeriv ℂ 0 g 0 (fun _ => 1) = g 0 := by
      simp [iteratedFDeriv_zero_apply]
    rwa [hzero] at hs
  exact hsum.unique hsum0

/-- **Boundedness on infinitely many complex lines in two variables.** Let
$f:\mathbb C^2\to\mathbb C$ be entire. If there are infinitely many distinct complex lines
through the origin on each of which $f$ is bounded, then $f(x)=f(0)$ for every
$x\in\mathbb C^2$. Each line is the complex span of a nonzero vector, and the bound is allowed
to depend on the line.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables*
(v4.5, §1.2, Exercise 1.2.14(b), p. 26, posed as an exercise)][lebl2026scv]
(not read; unverified). The proof via Liouville's theorem along each line, smoothness of
holomorphic maps of several variables, vanishing of homogeneous Taylor terms on infinitely many
slopes, and power-series expansion on each line through the origin is derived here. -/
theorem eq_at_zero_of_entire_bounded_on_infinitely_many_lines_two
    (f : (Fin 2 → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (h : {L : Submodule ℂ (Fin 2 → ℂ) | IsOriginLine L ∧ BoundedOnLine f L}.Infinite) :
    ∀ x, f x = f 0 := by
  have hslopes_inf := infinite_slopes_of_infinite_lines h
  have hvanish (n : ℕ) (hn : 1 ≤ n) (x : Fin 2 → ℂ) :
      iteratedFDeriv ℂ n f 0 (fun _ => x) = 0 := by
    refine multilinear_diag_eq_zero_of_infinitely_many_slopes
      (iteratedFDeriv ℂ n f 0) hslopes_inf ?_ x
    intro t ht
    have hconst : (fun w : ℂ => f (w • ![1, t])) = fun _ => f 0 := by
      ext w; exact line_slice_const hf rfl ht w
    have hderiv := iteratedFDeriv_slice_eq hf ![1, t] n 0
    rw [zero_smul] at hderiv
    rw [← hderiv, ← iteratedDeriv_eq_iteratedFDeriv, hconst]
    have hpos : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    simpa [hpos] using iteratedDeriv_const (x := (0 : ℂ)) (c := f 0) (n := n)
  intro x
  have hres := complex_eq_at_zero_of_iteratedFDeriv_zero
    (g := fun w : ℂ => f (w • x)) (hf.comp (differentiable_id.smul_const x)) (fun n hn => by
      have h1 := iteratedFDeriv_slice_eq hf x n 0
      rw [zero_smul] at h1
      rw [h1, hvanish n hn x])
  simpa [one_smul, zero_smul] using hres

end MathlibExt.Analysis.ComplexLines
