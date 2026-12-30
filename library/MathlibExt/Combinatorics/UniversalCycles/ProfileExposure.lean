/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NeighborhoodSurvival
public import MathlibExt.Combinatorics.UniversalCycles.NibbleTracking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracking prescribed weighted edge profiles through a nibble exposure
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Proposals touching a profile.** An index is in the neighborhood of a finite test
profile $F$ if its physical proposal contains at least one edge of $F$. The neighborhood
of the empty profile is empty.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble)][glockKuhnLoOsthus2023]. -/
@[expose] public def marksOn {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (F : Finset E) := F.biUnion (fun e ↦ Finset.univ.filter fun i ↦ e ∈ P i)

private theorem crosses {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    {P : I → Finset E} {F : Finset E} {i : I} : i ∈ marksOn P F ↔ ∃ e ∈ F, e ∈ P i := by
  simp only [marksOn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem inc_cost {I E D : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (J : Finset D) (F : D → Finset E) (v : D → ℝ) (nn : ∀ j ∈ J, 0 ≤ v j)
    (τ : ℝ) (load : ∀ e, (∑ j ∈ J, if e ∈ F j then v j else 0) ≤ τ) (i : I) :
    (∑ j ∈ J, if i ∈ marksOn P (F j) then v j else 0) ≤ (P i).card * τ := by
  classical
  calc
    _ ≤ ∑ j ∈ J, ∑ e ∈ P i, if e ∈ F j then v j else 0 := Finset.sum_le_sum fun j hj ↦ by
      have pos (e : E) : 0 ≤ (if e ∈ F j then v j else 0) := by split_ifs <;> simp [nn j hj]
      by_cases hit : i ∈ marksOn P (F j)
      · obtain ⟨e,ef,ei⟩ := crosses.mp hit
        simpa only [ite_eq_left hit, ite_eq_left ef] using Finset.single_le_sum
          (s := P i) (fun e _ ↦ pos e) ei
      · rw [ite_eq_right hit]; exact Finset.sum_nonneg fun e _ ↦ pos e
    _ ≤ _ := by rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun e _ ↦ load e

/-- **Mean and tails for weighted profiles.** Give each tested item an $h$-edge profile and a
nonnegative weight, of total $W$ and total at most $\tau$ through each edge. Independently mark
proposals of size at most $k$ with rational $p_i\in[0,1]$ bounded by $a$. On profile edges assume
the marking load differs from $\eta$ by at most $\gamma$, with shared marking load at most
$\lambda$ for all distinct pairs. Take $a,\eta,\lambda,\tau,t\ge0$ and $tk\tau\le1$. Put
$g=\eta+\gamma$ and $E_h=ahg+h\gamma+h^2\lambda$. The weight $X$ of items hit by no mark has mean
$\mu$ satisfying $|\mu-We^{-h\eta}|\le W E_h$. Each centered tail, $X\ge\mu+u$ or $X\le\mu-u$,
has probability at most $\exp(t^2 k\tau W h g-tu)$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; weighted profile tracking)][glockKuhnLoOsthus2023]. -/
public theorem profile_exposure {m : ℕ} {E D : Type*} [DecidableEq E] (P : Fin m → Finset E)
    (J : Finset D) (F : D → Finset E) (v : D → ℝ) (nn : ∀ j ∈ J, 0 ≤ v j)
    (p : Fin m → ℚ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k h : ℕ) (size : ∀ i, (P i).card ≤ k)
    (shape : ∀ j ∈ J, (F j).card = h) (τ η γ l a t u : ℝ) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (ht : 0 ≤ t) (cap : ∀ i, (p i : ℝ) ≤ a) (scale : t * (k * τ) ≤ 1)
    (influence : ∀ e, (∑ j ∈ J, if e ∈ F j then v j else 0) ≤ τ)
    (load : ∀ j ∈ J, ∀ e ∈ F j, |(∑ i, if e ∈ P i then (p i : ℝ) else 0) - η| ≤ γ)
    (pair : ∀ e f : E, e ≠ f → (∑ i, if e ∈ P i ∧ f ∈ P i then (p i : ℝ) else 0) ≤ l) :
    let W := ∑ j ∈ J, v j
    let X := fun b : Fin m → Bool ↦ ∑ j ∈ J, if ∀ i ∈ marksOn P (F j), b i = false then v j else 0
    let μ := proposalMean p X
    let err := a * (h * (η + γ)) + (h * γ + (h : ℝ)^2 * l)
    let bound := Real.exp (t ^ 2 * (k * τ) * (W * (h * (η + γ))) - t * u)
    |μ - W * Real.exp (-(h * η))| ≤ W * err ∧
      (∑ b, if μ + u ≤ X b then (proposalMass p b : ℝ) else 0) ≤ bound ∧
      (∑ b, if X b ≤ μ - u then (proposalMass p b : ℝ) else 0) ≤ bound := by
  classical
  intro W X μ err bound
  let A (e : E) := Finset.univ.filter fun i ↦ e ∈ P i
  let U (j : D) := marksOn P (F j)
  let q (i : Fin m) := (p i : ℝ)
  have ok (i) : 0 ≤ q i ∧ q i ≤ 1 := by
    dsimp only [q]; exact ⟨by exact_mod_cast (valid i).1, by exact_mod_cast (valid i).2⟩
  have rates (j) (hj : j ∈ J) (e) (he : e ∈ F j) : |(∑ i ∈ A e, q i) - η| ≤ γ := by
    rw [Finset.sum_filter]; exact load j hj e he
  have sum (j) (hj : j ∈ J) : (∑ i ∈ U j, q i) ≤ h * (η + γ) :=
    (neighborhood_mass_le q (fun i ↦ (ok i).1) (F j) A).trans (by
      rw [← shape j hj, ← nsmul_eq_mul, ← Finset.sum_const]; apply Finset.sum_le_sum; intro e he
      linarith [(abs_le.mp (rates j hj e he)).2])
  let impact (i) := ∑ j ∈ J, if i ∈ U j then v j else 0
  have total : (∑ i, q i * impact i) ≤ W * (h * (η + γ)) := by
    dsimp only [impact,W]; simp only [Finset.mul_sum]; rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_le_sum; intro j hj
    have eq : (∑ i, q i * (if i ∈ U j then v j else 0)) = (∑ i ∈ U j, q i) * v j := by
      rw [Finset.sum_mul]; simp only [mul_ite,mul_zero,← Finset.sum_filter]; simp
    rw [eq, mul_comm (v j)]; exact mul_le_mul_of_nonneg_right (sum j hj) (nn j hj)
  have result := proposal_survival_tails p valid J v nn U (k * τ) (W * (h * (η + γ))) t u
    (mul_nonneg (Nat.cast_nonneg _) hτ) ht scale (fun i ↦ (inc_cost P J F v nn τ influence i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast size i) hτ)) total
  obtain ⟨mean,upper,lower⟩ := result
  change μ = _ at mean
  refine ⟨?_,mean.symm ▸ upper,mean.symm ▸ lower⟩
  rw [mean, Finset.sum_mul, ← Finset.sum_sub_distrib]; apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [show W * err = ∑ j ∈ J, v j * err by rw [← Finset.sum_mul]]
  apply Finset.sum_le_sum; intro j hj; rw [← mul_sub, abs_mul,abs_of_nonneg (nn j hj)]
  apply mul_le_mul_of_nonneg_left _ (nn j hj)
  have close := joint_avoidance_estimate q ok (F j) A η γ l a hη hl ha cap (rates j hj)
    (fun e _ f _ ne ↦ by
      have eq : A e ∩ A f = Finset.univ.filter fun i ↦ e ∈ P i ∧ f ∈ P i := by ext i; simp [A]
      rw [eq, Finset.sum_filter]; exact pair e f ne)
  have area : U j = (F j).biUnion A := by ext i; simp [U,marksOn,A]
  rw [area]; simpa only [shape j hj,q,err] using close

end MathlibExt.Combinatorics.UniversalCycles
