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
`A(x) = x₀^2 + x₁^2` avoids its complex zero locus away from the origin, and the degree-zero
homogeneous boundary case (`α = 0`, `A = 1`).
-/

namespace MathlibExtTest.Combinatorics.TaylorMajorantOnCone

open Filter Metric Set Topology
open MathlibExt.SeveralComplexVariables

private theorem differentiableAt_coord_pow {d : ℕ} (i : Fin d) (k : ℕ) (x : Fin d → ℂ) :
    DifferentiableAt ℂ (fun y : Fin d → ℂ => y i ^ k) x :=
  DifferentiableAt.pow
    (ContinuousLinearMap.differentiableAt
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i)) k

private theorem taylorCoeff_coord_pow_eq_zero {d : ℕ} (i : Fin d) {k : ℕ}
    {m : Fin d →₀ ℕ} (hm : m.degree < k) :
    taylorCoeff (fun x : Fin d → ℂ => x i ^ k) m = 0 := by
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
  have hzero_d : ∀ v, iteratedFDeriv ℂ m.degree (fun x : Fin d → ℂ => x i ^ k) 0 v = 0 := by
    intro v
    rw [hball.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [p, hm.ne]
  simp [taylorCoeff, hzero_d]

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

end MathlibExtTest.Combinatorics.TaylorMajorantOnCone
