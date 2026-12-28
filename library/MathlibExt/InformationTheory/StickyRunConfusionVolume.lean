/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Common received lengths under symbol duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines aligned words, Hamming distance and
decoding. This channel duplicates symbols within a fixed run pattern; its duplication-budget
criterion is proved here, and the common-report count is the classical stars-and-bars count.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.StickyRunConfusionVolume
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Common run floor for two sticky-channel inputs.** Fix the same ordered run
symbols with different neighboring symbols, and represent each input by its positive
length at every run. `floorRun x y i` is the larger of the two lengths at run $i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines words and Hamming decoding at fixed
positions. This channel instead models duplication inside an already parsed sequence of runs. -/
def floorRun (x y : J → ℕ) (i : J) := max (x i) (y i)

/-- **Attainability and volume of a common duplication shell.** With the run
sequence fixed, duplicate but never delete symbols. Some common output is attainable from
both inputs under their separate duplication budgets exactly when the componentwise maximum
of the two length vectors fits both budgets. Let $m$ be the sum of the entries of that
componentwise maximum (`floorRun x y`). For a fixed output length $L\ge m$, the common shell
contains exactly $\binom{r+L-m-1}{L-m}$ distinct reported length vectors for $r$ runs. The
binomial upper index uses truncated natural subtraction. Positive input lengths give the run
interpretation; the arithmetic assertion also allows zero-length entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines aligned words, substitution distance and
decoding. The duplication-budget criterion is proved here. The shell size is the classical
stars-and-bars count of weak compositions of $L-m$ into $r$ parts. -/
theorem common (x y : J → ℕ) (bx byy L : ℕ) :
    let f := floorRun x y; let m := ∑ i,f i
    let fits := fun (u z : J → ℕ) (b : ℕ) ↦ (∀ i,u i ≤ z i) ∧ (∑ i,(z i-u i)) ≤ b
    let reports := (univ.finsuppAntidiag (L-m)).image (fun e ↦ fun i ↦ f i+e i)
    ((∃ z,fits x z bx ∧ fits y z byy) ↔ fits x f bx ∧ fits y f byy) ∧
      (m ≤ L → (∀ z,z ∈ reports ↔ (∀ i,x i ≤ z i ∧ y i ≤ z i) ∧ (∑ i,z i)=L) ∧
        reports.card=(Fintype.card J+(L-m)-1).choose (L-m)) := by
  classical
  intro f m fits reports
  have fx i : x i ≤ f i := le_max_left ..
  have fy i : y i ≤ f i := le_max_right ..
  constructor
  · constructor
    · rintro ⟨z,hx,hy⟩; have le i : f i ≤ z i := max_le (hx.1 i) (hy.1 i)
      refine ⟨⟨fx,?_⟩,⟨fy,?_⟩⟩
      · apply le_trans _ hx.2
        exact sum_le_sum (s := univ) fun i _ ↦ Nat.sub_le_sub_right (le i) (x i)
      · apply le_trans _ hy.2
        exact sum_le_sum (s := univ) fun i _ ↦ Nat.sub_le_sub_right (le i) (y i)
    · exact fun h ↦ ⟨f,h⟩
  · intro avail; constructor
    · intro z; constructor
      · intro hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz
        obtain ⟨total,_⟩ := mem_finsuppAntidiag.mp he
        refine ⟨fun i ↦ ⟨(fx i).trans (Nat.le_add_right ..),(fy i).trans (Nat.le_add_right ..)⟩,?_⟩
        rw [sum_add_distrib,total]; change m+(L-m)=L; omega
      · rintro ⟨lower,len⟩
        have low i : f i ≤ z i := max_le (lower i).1 (lower i).2
        let e : J →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ z i-f i)
        have pt i : f i+e i=z i := by dsimp [e]; exact Nat.add_sub_of_le (low i)
        have sum : (∑ i,e i)=L-m := by
          have entire : m+(∑ i,e i)=L := by
            dsimp [m]; rw [← sum_add_distrib]; simp_rw [pt]; exact len
          omega
        exact mem_image.mpr ⟨e,mem_finsuppAntidiag.mpr ⟨sum,subset_univ _⟩,funext pt⟩
    · dsimp only [reports]; rw [card_image_of_injective _ (show Function.Injective
        (fun e : J →₀ ℕ ↦ fun i ↦ f i+e i) from fun a b eq ↦
          Finsupp.ext fun i ↦ Nat.add_left_cancel (congrFun eq i)),
        card_finsuppAntidiag_nat_eq_choose,card_univ]

end MathlibExt.InformationTheory.StickyRunConfusionVolume
