/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Binary cuts and single-vertex omissions for triple weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, graph cuts, pp. 31–32. Vadhan discusses graph cuts. The triple observations, their
pairwise projection and recovery by omissions are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SplitTripleCutAtomRecovery
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Weight of split triples via their pairs across a binary cut.** The input
pair table assigns to two distinct vertices the total triple weight containing both.
A split triple has two pairs crossing the cut, with exactly one endpoint on the selected
side in each. Subtract internal neighbors before dividing by two. The pair table is
symmetric and may be summed over all third vertices, with repeated vertices given zero weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, graph cuts, pp. 31–32. Vadhan considers the value of graph cuts. This observation for
weighted triples is defined here. -/
noncomputable def cut (D : I → I → ℝ) (S : Finset I) :=
  (∑ i ∈ S,((∑ j,D i j)-(∑ j ∈ S,D i j)))/2

private theorem extract (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i) i j (ne : i ≠ j) :
    cut D {i}+cut D {j}-cut D {i,j}=D i j := by
  simp [cut,ne,sym j i]; ring

/-- **Binary cuts see pair weights; suppressing a third vertex isolates each triple.**
Use a finite vertex set and symmetric common-triple weights, with zero mass on repeated
vertices. Every unmodified cut is determined by the pair table. Conversely, two such pair
tables whose cuts agree on every vertex set are equal. For a third distinct vertex, subtracting
the pair weight after its deletion from the original gives the mass of the exact triple.
Two families of triples on six vertices have equal pair weights but differ on a named triple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, graph cuts, pp. 31–32. Vadhan studies ordinary graph cuts. The triple-cut projection,
one-deletion inverse and explicit ambiguity without deletions are proved here. -/
theorem recover (W U : I → I → I → ℝ) (sw : ∀ i j k, W i j k = W j i k)
    (su : ∀ i j k, U i j k = U j i k) (zw : ∀ i k, W i i k = 0) (zu : ∀ i k, U i i k = 0) :
    let D := fun (V : I → I → I → ℝ) i j ↦ ∑ k,V i j k
    let rem := fun (z : I) i j ↦ if i=z ∨ j=z then 0 else ∑ k ∈ univ.erase z,W i j k
    let probe := fun (F : Finset I → ℝ) (i j : I) ↦ F {i}+F {j}-F {i,j}
    (∀ c : Fin 3 → Bool,((if c 0=c 1 then 0 else 1)+(if c 1=c 2 then 0 else 1)+
        (if c 2=c 0 then 0 else 1) : ℕ)=if c 0=c 1 ∧ c 1=c 2 then 0 else 2) ∧
      (cut (D W)=cut (D U) ↔ D W=D U) ∧
      (∀ i j k,i≠j → i≠k → j≠k → probe (cut (D W)) i j-probe (cut (rem k)) i j=W i j k) ∧
      ∃ P Q : Fin 4 → Finset (Fin 6),(∀ i j,(univ.filter (fun r ↦ i∈P r ∧ j∈P r)).card=
        (univ.filter (fun r ↦ i∈Q r ∧ j∈Q r)).card) ∧ (∀ r,(P r).card=3 ∧ (Q r).card=3) ∧
        (∃ r,P r={0,2,4}) ∧ ¬∃ r,Q r={0,2,4} := by
  classical
  intro D rem probe
  have A i j : D W i j=D W j i := sum_congr rfl (fun k _ ↦ sw i j k)
  have B i j : D U i j=D U j i := sum_congr rfl (fun k _ ↦ su i j k)
  refine ⟨?_,⟨?_,fun e ↦ congrArg cut e⟩,?_,?_⟩
  · intro c; cases c 0 <;> cases c 1 <;> cases c 2 <;> decide
  · intro h; funext i j; by_cases ne : i=j
    · subst j; simp [D,zw,zu]
    · rw [← extract (D W) A i j ne,← extract (D U) B i j ne,h]
  · intro i j k ij ik jk; have sym a b : rem k a b=rem k b a := by
      dsimp only [rem]; by_cases h : a=k ∨ b=k
      · have t := h.symm; simp [h,t]
      · rw [ite_eq_right h,ite_eq_right (fun z ↦ h z.symm)]
        exact sum_congr rfl (fun v _ ↦ sw a b v)
    dsimp only [probe]; rw [extract _ A _ _ ij,extract _ sym _ _ ij]; dsimp only [rem,D]
    rw [ite_eq_right (not_or.mpr ⟨ik,jk⟩),← sum_erase_add _ (W i j) (mem_univ k)]; ring
  · let P : Fin 4 → Finset (Fin 6) := ![{0,2,4},{0,3,5},{1,2,5},{1,3,4}]
    let Q : Fin 4 → Finset (Fin 6) := ![{0,2,5},{0,3,4},{1,2,4},{1,3,5}]
    exact ⟨P,Q,by decide,by decide,by decide,by decide⟩

end MathlibExt.Combinatorics.SplitTripleCutAtomRecovery
