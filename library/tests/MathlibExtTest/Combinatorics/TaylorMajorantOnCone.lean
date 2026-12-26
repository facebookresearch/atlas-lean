/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TaylorMajorantOnCone
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Tactic.FinCases

/-!
# Tests for `TaylorMajorantOnCone`

Exercise `MathlibExt.SeveralComplexVariables.exists_taylor_majorant_le_half_on_cone` on an empty
cone edge case, a 1-variable quadratic remainder over `Set.univ`, a 2-variable cone on which
`A(x) = x₀^2 + x₁^2` avoids its complex zero locus away from the origin, the degree-zero
homogeneous boundary case (`α = 0`, `A = 1`), and a mixed-monomial remainder directly consuming the
normalised termwise sum.
-/

namespace MathlibExtTest.Combinatorics.TaylorMajorantOnCone

open Filter Metric Set Topology
open MathlibExt.SeveralComplexVariables

private theorem differentiableAt_coord_pow {d : ℕ} (i : Fin d) (k : ℕ) (x : Fin d → ℂ) :
    DifferentiableAt ℂ (fun y : Fin d → ℂ => y i ^ k) x :=
  DifferentiableAt.pow
    (ContinuousLinearMap.differentiableAt
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i)) k

private theorem analyticAt_coord_pow {d : ℕ} (i : Fin d) (k : ℕ) :
    AnalyticAt ℂ (fun x : Fin d → ℂ => x i ^ k) 0 :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt 0).pow k

private theorem taylorCoeff_coord_pow {d : ℕ} (i : Fin d) {k : ℕ} (m : Fin d →₀ ℕ) :
    taylorCoeff (fun x : Fin d → ℂ => x i ^ k) m =
      if m = Finsupp.single i k then 1 else 0 := by
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i
  let p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ := fun n =>
    if hn : n = k then
      ((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
        (fun _ => L)).domDomCongr (Fin.castOrderIso hn).symm
    else 0
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound ‖p k‖ (r := 1) fun n => ?_
    simp only [NNReal.coe_one, one_pow, mul_one]
    by_cases hn : n = k
    · subst hn
      exact le_rfl
    · simp [p, hn]
  have hball : HasFPowerSeriesOnBall (fun x : Fin d → ℂ => x i ^ k) p 0 1 := by
    refine ⟨hrad, zero_lt_one, fun {y} _ => ?_⟩
    have honly : ∀ n ≠ k, (p n fun _ => y) = 0 := fun n hn => by simp [p, hn]
    have hk : (p k fun _ => y) = y i ^ k := by
      simp [p, L, ContinuousMultilinearMap.domDomCongr_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simpa [hk] using hasSum_single k honly
  have hp_apply : ∀ {n : ℕ} (hn : n = k) (v : Fin n → Fin d → ℂ),
      p n v = ∏ t : Fin k, v (Fin.castOrderIso hn.symm t) i := by
    intro n hn v
    subst hn
    simp [p, L, ContinuousMultilinearMap.domDomCongr_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  split_ifs with hm
  · subst hm
    have hdeg : (Finsupp.single i k).degree = k := by simp
    have hfilt : (Finset.univ.filter fun j : Fin (Finsupp.single i k).degree → Fin d =>
        exponentOf j = Finsupp.single i k) = {fun _ => i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        funext t
        by_contra hne
        have hmem : t ∈ Finset.univ.filter fun s => j s = j t := by simp
        have hpos : 0 < (exponentOf j) (j t) := by
          rw [exponentOf_apply]
          exact Finset.card_pos.2 ⟨t, hmem⟩
        rw [hj, Finsupp.single_eq_of_ne hne] at hpos
        omega
      · rintro rfl
        ext a
        rw [exponentOf_apply, hdeg]
        by_cases ha : i = a
        · subst ha; simp
        · simp [ha, Finsupp.single_eq_of_ne (Ne.symm ha)]
    rw [taylorCoeff, hfilt, Finset.sum_singleton, hball.iteratedFDeriv_eq_sum_of_completeSpace]
    have hperm : ∀ σ : Equiv.Perm (Fin (Finsupp.single i k).degree),
        p (Finsupp.single i k).degree ((fun _ => Pi.single i (1 : ℂ)) ∘ σ) = 1 := by
      intro σ
      rw [hp_apply hdeg]
      simp
    simp only [Function.comp_def] at hperm
    rw [Finset.sum_congr rfl fun σ _ => hperm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hfact : (((Finsupp.single i k).degree).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    exact inv_mul_cancel₀ hfact
  · by_cases hdeg : m.degree = k
    · have hzero : ∀ j : Fin m.degree → Fin d, exponentOf j = m →
          iteratedFDeriv ℂ m.degree (fun x : Fin d → ℂ => x i ^ k) 0
            (fun t => Pi.single (j t) 1) = 0 := by
        intro j hj
        have hex : ∃ t₀, j t₀ ≠ i := by
          by_contra hall
          push Not at hall
          have heq : exponentOf j = Finsupp.single i k := by
            ext a
            rw [exponentOf_apply]
            simp_rw [hall]
            by_cases ha : i = a
            · subst ha; simp [hdeg]
            · simp [ha, Finsupp.single_eq_of_ne (Ne.symm ha)]
          exact hm (hj.symm.trans heq)
        obtain ⟨t₀, ht₀⟩ := hex
        rw [hball.iteratedFDeriv_eq_sum_of_completeSpace]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [hp_apply hdeg]
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castOrderIso hdeg (σ.symm t₀))) ?_
        simp [ht₀]
      rw [taylorCoeff, Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_filter.1 hj).2,
        mul_zero]
    · have hzero_d :
          ∀ v, iteratedFDeriv ℂ m.degree (fun x : Fin d → ℂ => x i ^ k) 0 v = 0 := by
        intro v
        rw [hball.iteratedFDeriv_eq_sum_of_completeSpace]
        simp [p, hdeg]
      simp [taylorCoeff, hzero_d]

private theorem taylorCoeff_coord_pow_eq_zero {d : ℕ} (i : Fin d) {k : ℕ}
    {m : Fin d →₀ ℕ} (hm : m.degree < k) :
    taylorCoeff (fun x : Fin d → ℂ => x i ^ k) m = 0 := by
  rw [taylorCoeff_coord_pow]
  split_ifs with h
  · simp [h] at hm
  · rfl

private theorem taylorCoeff_scaled_monomial (c : ℂ) (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    taylorCoeff (fun x : Fin 2 → ℂ => c * (x 0 ^ a * x 1 ^ b)) m =
      if m = Finsupp.single 0 a + Finsupp.single 1 b then c else 0 := by
  classical
  have hf0 : AnalyticAt ℂ (fun x : Fin 2 → ℂ => x 0 ^ a) 0 := analyticAt_coord_pow 0 a
  have hf1 : AnalyticAt ℂ (fun x : Fin 2 → ℂ => x 1 ^ b) 0 := analyticAt_coord_pow 1 b
  have h1 : taylorCoeff ((fun _ => c) * ((fun x => x 0 ^ a) * (fun x => x 1 ^ b))) m =
      c * taylorCoeff ((fun x => x 0 ^ a) * (fun x => x 1 ^ b)) m := by
    rw [taylorCoeff_mul analyticAt_const (hf0.mul hf1),
      Finset.sum_eq_single (0, m)]
    · rw [taylorCoeff_const, ite_eq_left rfl]
    · rintro ⟨p₁, p₂⟩ _ hp
      rw [taylorCoeff_const]
      split_ifs with hp1
      · exfalso
        apply hp
        subst hp1
        simp only [Finset.mem_antidiagonal, zero_add] at *
        grind
      · simp
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (zero_add m)) h
  have h2 : taylorCoeff ((fun x : Fin 2 → ℂ => x 0 ^ a) * (fun x => x 1 ^ b)) m =
      if m = Finsupp.single 0 a + Finsupp.single 1 b then 1 else 0 := by
    rw [taylorCoeff_mul hf0 hf1]
    split_ifs with hm
    · rw [Finset.sum_eq_single (Finsupp.single 0 a, Finsupp.single 1 b)]
      · simp [taylorCoeff_coord_pow]
      · rintro ⟨p₁, p₂⟩ hp hne
        rw [taylorCoeff_coord_pow, taylorCoeff_coord_pow]
        split_ifs with h1' h2'
        · exfalso
          exact hne (Prod.ext h1' h2')
        · simp
        · simp
        · simp
      · intro h
        exact absurd (Finset.mem_antidiagonal.2 hm.symm) h
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [taylorCoeff_coord_pow, taylorCoeff_coord_pow]
      split_ifs with h1' h2'
      · exfalso
        apply hm
        rw [← Finset.mem_antidiagonal.1 hp, h1', h2']
      · simp
      · simp
      · simp
  change taylorCoeff ((fun _ => c) * ((fun x => x 0 ^ a) * (fun x => x 1 ^ b))) m = _
  rw [h1, h2]
  split_ifs <;> simp

-- 1. Empty cone edge case (exercises `S = ∅` branch with nonzero polynomial and remainder).
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 1 → ℂ, ‖x‖ < ε →
      HasSum
        (fun m : {m : Fin 1 →₀ ℕ // 2 ≤ m.degree} =>
          taylorCoeff (fun y : Fin 1 → ℂ => y 0 ^ 2) m.val * m.val.prod fun i k => x i ^ k)
        (x 0 ^ 2) := by
  let A : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0
  let R : (Fin 1 → ℂ) → ℂ := fun x => x 0 ^ 2
  have hA : A ≠ 0 := MvPolynomial.X_ne_zero 0
  have hhom : A.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)
  have hR : ∀ᶠ x in 𝓝 (0 : Fin 1 → ℂ), DifferentiableAt ℂ R x :=
    Eventually.of_forall (differentiableAt_coord_pow 0 2)
  have horder : ∀ m : Fin 1 →₀ ℕ, m.degree ≤ 1 → taylorCoeff R m = 0 := fun _ hm =>
    taylorCoeff_coord_pow_eq_zero 0 (Nat.lt_succ_of_le hm)
  obtain ⟨ε, hε, hmain⟩ :=
    exists_taylor_majorant_le_half_on_cone (α := 1) le_rfl A hA hhom
      ∅ isClosed_empty (fun _ _ _ hx => hx) (fun _ hx _ => False.elim hx) R hR horder
  exact ⟨ε, hε, fun x hx => (hmain x hx).1⟩

-- 2. 1-variable test: `A(x) = x₀`, `K = Set.univ`, `R(x) = x₀^2` (`α = 1`, order `2`).
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 1 → ℂ, ‖x‖ < ε → 0 < ‖x‖ →
      ‖x 0 ^ 2 / x 0‖ ≤ 1 / 2 ∧ x 0 + x 0 ^ 2 ≠ 0 := by
  let A : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0
  let R : (Fin 1 → ℂ) → ℂ := fun x => x 0 ^ 2
  have hA : A ≠ 0 := MvPolynomial.X_ne_zero 0
  have hhom : A.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)
  have hne : ∀ x ∈ (Set.univ : Set (Fin 1 → ℂ)), x ≠ 0 →
      MvPolynomial.eval x A ≠ 0 := by
    intro x _ hx hev
    apply hx
    funext i
    fin_cases i
    simpa [A] using hev
  have hR : ∀ᶠ x in 𝓝 (0 : Fin 1 → ℂ), DifferentiableAt ℂ R x :=
    Eventually.of_forall (differentiableAt_coord_pow 0 2)
  have horder : ∀ m : Fin 1 →₀ ℕ, m.degree ≤ 1 → taylorCoeff R m = 0 := fun _ hm =>
    taylorCoeff_coord_pow_eq_zero 0 (Nat.lt_succ_of_le hm)
  obtain ⟨ε, hε, hmain⟩ :=
    exists_taylor_majorant_le_half_on_cone (α := 1) le_rfl A hA hhom
      Set.univ isClosed_univ (fun _ _ _ _ => mem_univ _) hne R hR horder
  refine ⟨ε, hε, fun x hx hpos => ?_⟩
  obtain ⟨_, _, hcone⟩ := hmain x hx
  obtain ⟨_, hbound, hsumne⟩ := hcone (mem_univ _) hpos
  simp only [A, R, MvPolynomial.eval_X] at hbound hsumne
  exact ⟨hbound, hsumne⟩

-- 3. 2-variable cone test: `A(x) = x₀^2 + x₁^2` vanishes at `(1, I)`, yet avoids zeros on
-- the real-axis cone `K = {x | x 1 = 0}`, with remainder `R(x) = x₀^3`.
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 2 → ℂ, ‖x‖ < ε → x 1 = 0 → 0 < ‖x‖ →
      ‖x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)‖ ≤ 1 / 2 ∧ x 0 ^ 2 + x 1 ^ 2 + x 0 ^ 3 ≠ 0 := by
  let A : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let K : Set (Fin 2 → ℂ) := {x | x 1 = 0}
  let R : (Fin 2 → ℂ) → ℂ := fun x => x 0 ^ 3
  have hhom : A.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2
    · simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 2
  have hA : A ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℂ))) h0
    norm_num [A] at hev
  have _hzero_off : MvPolynomial.eval ![1, Complex.I] A = 0 := by
    norm_num [A, Complex.I_sq]
  have hclosed : IsClosed K := isClosed_eq (continuous_apply 1) continuous_const
  have hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K := by
    intro t _ x hx
    simp only [K, Set.mem_ofPred_eq, Pi.smul_apply, Complex.real_smul] at hx ⊢
    simp [hx]
  have hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0 := by
    intro x hx hxne hev
    simp only [K, Set.mem_ofPred_eq] at hx
    simp only [A, map_add, map_pow, MvPolynomial.eval_X, hx,
      zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] at hev
    apply hxne
    funext i
    fin_cases i
    · exact hev
    · exact hx
  have hR : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℂ), DifferentiableAt ℂ R x :=
    Eventually.of_forall (differentiableAt_coord_pow 0 3)
  have horder : ∀ m : Fin 2 →₀ ℕ, m.degree ≤ 2 → taylorCoeff R m = 0 := fun _ hm =>
    taylorCoeff_coord_pow_eq_zero 0 (Nat.lt_succ_of_le hm)
  obtain ⟨ε, hε, hmain⟩ :=
    exists_taylor_majorant_le_half_on_cone (α := 2) (by decide) A hA hhom
      K hclosed hcone hne R hR horder
  refine ⟨ε, hε, fun x hx hx1 hpos => ?_⟩
  obtain ⟨_, _, hcon⟩ := hmain x hx
  obtain ⟨_, hbound, hsumne⟩ := hcon hx1 hpos
  simp only [A, R, map_add, map_pow, MvPolynomial.eval_X] at hbound hsumne
  exact ⟨hbound, hsumne⟩

-- 4. Degree-zero homogeneous boundary case (`α = 0`, `A = 1`, linear remainder `R(x) = x₀`).
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 1 → ℂ, ‖x‖ < ε → 0 < ‖x‖ →
      ‖x 0 / 1‖ ≤ 1 / 2 ∧ 1 + x 0 ≠ 0 := by
  let A : MvPolynomial (Fin 1) ℂ := 1
  let R : (Fin 1 → ℂ) → ℂ := fun x => x 0
  have hA : A ≠ 0 := one_ne_zero
  have hhom : A.IsHomogeneous 0 := MvPolynomial.isHomogeneous_one (Fin 1) ℂ
  have hne : ∀ x ∈ (Set.univ : Set (Fin 1 → ℂ)), x ≠ 0 →
      MvPolynomial.eval x A ≠ 0 := fun _ _ _ => by simp [A]
  have hR : ∀ᶠ x in 𝓝 (0 : Fin 1 → ℂ), DifferentiableAt ℂ R x :=
    Eventually.of_forall fun x => by
      simpa [R] using differentiableAt_coord_pow 0 1 x
  have horder : ∀ m : Fin 1 →₀ ℕ, m.degree ≤ 0 → taylorCoeff R m = 0 := fun m hm => by
    simpa [R] using taylorCoeff_coord_pow_eq_zero 0 (k := 1) (m := m) (Nat.lt_succ_of_le hm)
  obtain ⟨ε, hε, hmain⟩ :=
    exists_taylor_majorant_le_half_on_cone (α := 0) le_rfl A hA hhom
      Set.univ isClosed_univ (fun _ _ _ _ => mem_univ _) hne R hR horder
  refine ⟨ε, hε, fun x hx hpos => ?_⟩
  obtain ⟨_, _, hcone⟩ := hmain x hx
  obtain ⟨_, hbound, hsumne⟩ := hcone (mem_univ _) hpos
  simp only [A, R, map_one] at hbound hsumne
  exact ⟨hbound, hsumne⟩

-- 5. Mixed-monomial cone test: directly consume the normalised termwise sum at `|m| ≥ α + 1`
-- with two mixed monomials whose Taylor coefficients require non-unit coefficient normalisation.
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 2 → ℂ, ‖x‖ < ε → x 0 = x 1 → 0 < ‖x‖ →
      (2 * ‖x 0 ^ 2 * x 1‖ + 3 * ‖x 0 * x 1 ^ 2‖) / ‖x 0 ^ 2 + x 1 ^ 2‖ ≤ 1 / 2 := by
  classical
  let A : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let K : Set (Fin 2 → ℂ) := {x | x 0 = x 1}
  let f₁ : (Fin 2 → ℂ) → ℂ := fun x => (2 : ℂ) * (x 0 ^ 2 * x 1 ^ 1)
  let f₂ : (Fin 2 → ℂ) → ℂ := fun x => (-3 : ℂ) * (x 0 ^ 1 * x 1 ^ 2)
  let R : (Fin 2 → ℂ) → ℂ := f₁ + f₂
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hm₁₂ : m₁ ≠ m₂ := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp [m₁, m₂] at h0
  have hf₁ : AnalyticAt ℂ f₁ 0 :=
    analyticAt_const.mul ((analyticAt_coord_pow 0 2).mul (analyticAt_coord_pow 1 1))
  have hf₂ : AnalyticAt ℂ f₂ 0 :=
    analyticAt_const.mul ((analyticAt_coord_pow 0 1).mul (analyticAt_coord_pow 1 2))
  have htR : ∀ m, taylorCoeff R m =
      (if m = m₁ then (2 : ℂ) else 0) + (if m = m₂ then (-3 : ℂ) else 0) := by
    intro m
    rw [taylorCoeff_add hf₁ hf₂]
    exact congrArg₂ (· + ·) (taylorCoeff_scaled_monomial 2 2 1 m)
      (taylorCoeff_scaled_monomial (-3) 1 2 m)
  have hhom : A.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2
    · simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 2
  have hA : A ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℂ))) h0
    norm_num [A] at hev
  have hclosed : IsClosed K := isClosed_eq (continuous_apply 0) (continuous_apply 1)
  have hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K := by
    intro t _ x hx
    simp only [K, Set.mem_ofPred_eq, Pi.smul_apply, Complex.real_smul] at hx ⊢
    rw [hx]
  have hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0 := by
    intro x hx hxne hev
    simp only [K, Set.mem_ofPred_eq] at hx
    have hsq : (2 : ℂ) * x 0 ^ 2 = 0 := by
      simpa [A, hx, two_mul] using hev
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.1 hsq with h2 | hx0
      · norm_num at h2
      · exact sq_eq_zero_iff.1 hx0
    apply hxne
    funext i
    fin_cases i
    · exact hx0
    · exact hx.symm.trans hx0
  have hR : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℂ), DifferentiableAt ℂ R x :=
    Eventually.of_forall fun x =>
      ((differentiableAt_const (2 : ℂ)).mul
        ((differentiableAt_coord_pow 0 2 x).mul (differentiableAt_coord_pow 1 1 x))).add
        ((differentiableAt_const (-3 : ℂ)).mul
          ((differentiableAt_coord_pow 0 1 x).mul (differentiableAt_coord_pow 1 2 x)))
  have horder : ∀ m : Fin 2 →₀ ℕ, m.degree ≤ 2 → taylorCoeff R m = 0 := by
    intro m hm
    rw [htR]
    have hm₁_deg : m₁.degree = 3 := by simp [m₁]
    have hm₂_deg : m₂.degree = 3 := by simp [m₂]
    have h1 : m ≠ m₁ := fun h => by have hd := congrArg Finsupp.degree h; omega
    have h2 : m ≠ m₂ := fun h => by have hd := congrArg Finsupp.degree h; omega
    rw [ite_eq_right h1, ite_eq_right h2, zero_add]
  obtain ⟨ε, hε, hmain⟩ :=
    exists_taylor_majorant_le_half_on_cone (α := 2) (by decide) A hA hhom
      K hclosed hcone hne R hR horder
  refine ⟨ε, hε, fun x hx hxK hpos => ?_⟩
  obtain ⟨_, _, hcon⟩ := hmain x hx
  obtain ⟨hsum_ratio, _, _⟩ := hcon hxK hpos
  let s₁ : {m : Fin 2 →₀ ℕ // 3 ≤ m.degree} := ⟨m₁, by simp [m₁]⟩
  let s₂ : {m : Fin 2 →₀ ℕ // 3 ≤ m.degree} := ⟨m₂, by simp [m₂]⟩
  have hs₁₂ : s₁ ≠ s₂ := fun h => hm₁₂ (congrArg Subtype.val h)
  have hsupp : ∀ m : {m : Fin 2 →₀ ℕ // 3 ≤ m.degree}, m ∉ ({s₁, s₂} : Finset _) →
      ‖taylorCoeff R m.val * m.val.prod fun i k => x i ^ k‖ /
        ‖MvPolynomial.eval x A‖ = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hm1 : m.val ≠ m₁ := fun h => hm.1 (Subtype.ext h)
    have hm2 : m.val ≠ m₂ := fun h => hm.2 (Subtype.ext h)
    simp [htR, hm1, hm2]
  rw [tsum_eq_sum hsupp, Finset.sum_pair hs₁₂] at hsum_ratio
  have hp₁ : m₁.prod (fun i k => x i ^ k) = x 0 ^ 2 * x 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [m₁]
  have hp₂ : m₂.prod (fun i k => x i ^ k) = x 0 * x 1 ^ 2 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [m₂]
  have ht₁ :
      ‖taylorCoeff R m₁ * m₁.prod fun i k => x i ^ k‖ = 2 * ‖x 0 ^ 2 * x 1‖ := by
    rw [htR, ite_eq_left rfl, ite_eq_right hm₁₂, add_zero, hp₁, norm_mul]
    norm_num
  have ht₂ :
      ‖taylorCoeff R m₂ * m₂.prod fun i k => x i ^ k‖ = 3 * ‖x 0 * x 1 ^ 2‖ := by
    rw [htR, ite_eq_right hm₁₂.symm, ite_eq_left rfl, zero_add, hp₂, norm_mul]
    norm_num
  have hevA : MvPolynomial.eval x A = x 0 ^ 2 + x 1 ^ 2 := by
    simp [A]
  simpa only [s₁, s₂, ht₁, ht₂, hevA, ← add_div] using hsum_ratio

end MathlibExtTest.Combinatorics.TaylorMajorantOnCone
