/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Separately shuffled words after named punctures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan compares words at aligned coordinates. Here only a scalar
average survives the reshuffling following each puncture.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LeaveOneShuffleHammingPedestal

/-- **Calibrated mean sign-product after erasing a site and shuffling the survivors.**
If the sign totals before erasure are $s,t$, the unnormalized shuffled product
is $(s-x)(t-y)$ on deletion of signs $x,y$. The survivors in each word are
shuffled by independent uniform permutations. The actual expected mismatch count
on $n-1>0$ survivors is one half of $n-1$ less one half of that product divided
by $n-1$. Number the deleted sign pairs $(+,+),(-,+),(+,-),(-,-)$ in that order.
The instrument reports the product with a common gain and offset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan compares aligned symbols by Hamming distance. Here
independent uniform permutations of the survivors in each word make the expected mismatch
depend only on the two surviving sign totals and the survivor count. -/
noncomputable def score (g f s t : ℝ) : Fin 4 → ℝ :=
  ![f+g*(s-1)*(t-1),f+g*(s+1)*(t-1),f+g*(s-1)*(t+1),f+g*(s+1)*(t+1)]

private theorem ordered (g f s t : ℝ) (h : 0 < g ∧ 1 < t ∧ t < s) : StrictMono (score g f s t) := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  have p := mul_pos h.1 (sub_pos.mpr h.2.1); have q := mul_pos h.1 (sub_pos.mpr h.2.2)
  have r := mul_pos h.1 (by linarith only [h.2.1] : 0<t+1)
  fin_cases i <;> dsimp [score] <;> linarith only [p,q,r]

/-- **Four populated puncture types calibrate the offset and gain without aligned comparisons.**
Compare two fits assigning one of four sign-pair types to each named site.
Both gains are strictly positive, both totals in each fit exceed one, and
the first total exceeds the second. Every type occurs in the reference. Equal
readings then fix the two totals, both calibration parameters and every site
type. No integrality assumption is needed for that implication. Sharpness
holds for actual eleven-site inventories: the two profiles below have totals
$(9,5)$ and $(5,3)$, both have three populated types, and changing just the
common offset makes every named puncture reading agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts symbol disagreements between binary words. Here each
comparison is performed after deleting a named position and forgetting the remaining alignment.
-/
theorem identify {I : Type*} (b B : I → Fin 4) (g f s t G F S T : ℝ)
    (params : (0 < g ∧ 1 < t ∧ t < s) ∧ (0 < G ∧ 1 < T ∧ T < S))
    (full : Function.Surjective b) :
    ((∀ i,score g f s t (b i)=score G F S T (B i)) ↔
      g=G ∧ f=F ∧ s=S ∧ t=T ∧ b=B) ∧
    (let k := fun i : Fin 11 ↦ if i.val<7 then (0:Fin 4) else if i.val=7 then 1 else 2
     let K := fun i : Fin 11 ↦ if i.val<7 then (0:Fin 4) else if i.val=7 then 2 else 3
     let x : Fin 4 → ℤ := ![1,-1,1,-1]; let y : Fin 4 → ℤ := ![1,1,-1,-1]
     ((∑ i,x (k i))=9 ∧ (∑ i,y (k i))=5 ∧ (∑ i,x (K i))=5 ∧ (∑ i,y (K i))=3) ∧
     ∀ i,score 1 0 9 5 (k i)=score 1 24 5 3 (K i)) := by
  constructor
  · constructor
    · intro h; choose rep hit using full; let m := fun j ↦ B (rep j)
      have e j : score g f s t j=score G F S T (m j) := by simpa only [hit j,m] using h (rep j)
      have a := ordered g f s t params.1; have A := ordered G F S T params.2
      have mono : StrictMono m := by intro i j ij; exact A.lt_iff_lt.mp (by rw [←e,←e]; exact a ij)
      have eqm (j : Fin 4) : m j=j := by
        have a := mono (show (0:Fin 4)<1 by decide); have b := mono (show (1:Fin 4)<2 by decide)
        have c := mono (show (2:Fin 4)<3 by decide)
        have e0 : m 0=0 := Fin.ext (by omega)
        have e1 : m 1=1 := Fin.ext (by omega)
        have e2 : m 2=2 := Fin.ext (by omega)
        have e3 : m 3=3 := Fin.ext (by omega)
        fin_cases j <;> assumption
      have eq j : score g f s t j=score G F S T j := (e j).trans (congrArg _ (eqm j))
      have e0 := eq 0; have e1 := eq 1; have e2 := eq 2; have e3 := eq 3
      dsimp [score] at e0 e1 e2 e3
      have gg : g=G := by linear_combination (e3-e2-e1+e0)/4
      subst G
      have tt : t=T := by apply mul_left_cancel₀ params.1.1.ne'; linear_combination (e1-e0)/2
      have ss : s=S := by apply mul_left_cancel₀ params.1.1.ne'; linear_combination (e2-e0)/2
      subst T; subst S; have ff := add_right_cancel e0; subst F
      exact ⟨rfl,rfl,rfl,rfl,funext fun i ↦ a.injective (h i)⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ _; rfl
  · intro k K x y; constructor
    · decide +kernel
    · intro i; fin_cases i <;> norm_num [k,K,score]

end MathlibExt.InformationTheory.LeaveOneShuffleHammingPedestal
