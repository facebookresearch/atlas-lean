/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uniform witness priority with guaranteed decoys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses for DNF counting, pp. 29–30. Vadhan orders witnesses when counting a
union. The decoy experiment and the size-resolved inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DecoyPaddedWitnessInventory
open Polynomial Finset

/-- **Report mass of a named witness after adding guaranteed competitors.** Entry $i$
contains the population mass where this witness is present among $i+1$ original witnesses.
Fresh uniform priority among originals and decoys gives one reciprocal term per size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses for DNF counting, pp. 29–30. Vadhan counts via labeled witnesses. This
padded uniform-priority report is defined here. -/
noncomputable def report {n : ℕ} (u : Fin n → ℝ) (m : ℝ) := ∑ i,u i/(m+(i.val+1:ℕ))

/-- **Distinct decoy loads separate the positive-size participation masses.**
With $n$ possible positive witness counts use $n$ distinct nonnegative decoy loads. For
integer loads these are numbers of guaranteed dummy witnesses. The named representative
reports recover each named witness's participation mass at every size. They cannot in
general reveal which witnesses co-occur: two different matchings of four labels have the
same named reports at every decoy load when each of their two pairs has equal mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses for DNF counting, pp. 29–30. Vadhan partitions assignments by a first
witness. The padded-priority inverse and the matching ambiguity are proved here. -/
theorem recover {n : ℕ} (m : Fin n → ℝ) (distinct : Function.Injective m) (lo : ∀ i, 0 ≤ m i) :
    (∀ u v : Fin n → ℝ,(∀ j,report u (m j)=report v (m j)) ↔ u=v) ∧
      (let A := fun b : Bool ↦ if b then ({0,1} : Finset (Fin 4)) else {2,3}
       let B := fun b : Bool ↦ if b then ({0,2} : Finset (Fin 4)) else {1,3}
       (∀ b c,A b≠B c) ∧ (∀ b,(A b).card=2 ∧ (B b).card=2) ∧
         ∀ i,(univ.filter (fun b ↦ i∈A b)).card=(univ.filter (fun b ↦ i∈B b)).card) := by
  classical
  constructor
  · intro u v; constructor; swap; · rintro rfl j; rfl
    intro data; by_cases hn : n=0; · subst n; exact Subsingleton.elim ..
    let k := fun i : Fin n ↦ ((i.val+1:ℕ):ℝ)
    let L := fun i : Fin n ↦ ∏ t ∈ univ.erase i, (X+C (k t) : ℝ[X])
    let w := fun i ↦ u i-v i; let F := ∑ i,C (w i)*L i
    have evalL i x : (L i).eval x=∏ t ∈ univ.erase i,(x+k t) := by simp [L,eval_prod]
    have deg : F.natDegree ≤ n-1 := by
      apply natDegree_sum_le_of_forall_le; intro i _
      apply le_trans (natDegree_mul_le ..); simp only [natDegree_C,zero_add]
      dsimp only [L]; rw [natDegree_prod _ _ (fun t _ ↦ X_add_C_ne_zero _)]
      simp [card_erase_of_mem]
    have zero j : F.eval (m j)=0 := by
      have eq := data j; change (∑ i,u i/(m j+k i))=(∑ i,v i/(m j+k i)) at eq
      have clear (z : Fin n → ℝ) (i : Fin n) :
          z i/(m j+k i)*(∏ t,(m j+k t))=z i*(L i).eval (m j) := by
        rw [← prod_erase_mul _ _ (mem_univ i),evalL]
        have pos : 0 < m j+k i := by dsimp [k]; positivity [lo j]
        field_simp [pos.ne']
      have e := congrArg (fun a ↦ a*(∏ t,(m j+k t))) eq
      rw [sum_mul,sum_mul] at e; simp_rw [clear] at e
      dsimp only [F]; rw [eval_finsetSum]; simp_rw [eval_mul,eval_C,w,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr e
    have all := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F distinct zero (by simp; omega)
    funext i; have val := congrArg (fun f : ℝ[X] ↦ f.eval (-(k i))) all
    have van j (ne : j≠i) : (L j).eval (-(k i))=0 := by
      rw [evalL]; exact prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ _⟩) (neg_add_cancel _)
    have nz : (L i).eval (-(k i))≠0 := by
      rw [evalL]; apply prod_ne_zero_iff.mpr; intro t ht; have ne := (mem_erase.mp ht).1
      have diff : k t≠k i := by
        intro e; apply ne; apply Fin.ext; dsimp only [k] at e
        have eq : t.val+1=i.val+1 := Nat.cast_injective (R := ℝ) e
        omega
      intro e; apply diff; linarith only [e]
    dsimp only [F] at val; rw [eval_finsetSum,eval_zero] at val; simp_rw [eval_mul,eval_C] at val
    rw [sum_eq_single i (fun j _ ne ↦ by rw [van j ne,mul_zero]) (by simp)] at val
    exact sub_eq_zero.mp ((mul_eq_zero.mp val).resolve_right nz)
  · decide

end MathlibExt.Probability.DecoyPaddedWitnessInventory
