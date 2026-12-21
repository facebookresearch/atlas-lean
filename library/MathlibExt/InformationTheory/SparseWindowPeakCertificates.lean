/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Disjoint demand certificates for sparse window peaks

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, published December 2012
version, §5.1, Definition 5.2, p. 133. Vadhan discusses corruption and recovery at indexed symbols.
Sparse realization from peak-only reports and its disjoint lower certificate are local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.SparseWindowPeakCertificates
open Finset

/-- **Locations still eligible to witness a window's reported peak.**
The finite roster supplies closed time windows and a reported height for each. A site
inside window $i$ can carry its peak only if no other report covering the site requires
a smaller maximum. The remaining sites may have gaps, even though each query interval
is consecutive. Window endpoints and heights need not be distinct.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, published December
2012 version, §5.1, Definition 5.2, p. 133. Vadhan discusses recovery from indexed word
observations. The eligibility sets for these partial peak reports are defined here. -/
def eligible {I : Type*} (U : Finset I) (l r h : I → ℕ) (i : I) :=
  (Icc (l i) (r i)).filter (fun t ↦ ∀ j∈U, t∈Icc (l j) (r j) → h i≤h j)

private theorem pack {I : Type*} (E : I → Finset ℕ) (U : Finset I)
    (non : ∀ i ∈ U, (E i).Nonempty)
    (slide : ∀ i ∈ U, ∀ j ∈ U, (E i).sup id ≤ (E j).sup id → ¬Disjoint (E i) (E j) → (E i).sup
        id ∈ E j) :
    ∃ T : Finset ℕ,∃ F⊆U,(∀ i∈U,∃ t∈T,t∈E i) ∧
      (∀ i∈F,∀ j∈F,i≠j → Disjoint (E i) (E j)) ∧ T.card≤F.card := by
  classical
  induction U using Finset.strongInductionOn; rename_i U ih
  by_cases nu : U.Nonempty
  · obtain ⟨i,hi,low⟩ := U.exists_min_image (fun i ↦ (E i).sup id) nu
    let t := (E i).sup id
    have mem : t∈E i := by
      simpa [t] using (sup_mem_of_nonempty (f:=id) (non i hi))
    let B := U.filter (fun j ↦ t∉E j); have sub : B⊆U := filter_subset _ _
    have strict : B ⊂ U := filter_ssubset.mpr ⟨i,hi,by simpa⟩
    obtain ⟨T,F,sF,hit,dis,cap⟩ := ih B strict (fun j hj ↦ non j (sub hj)) (fun j hj k hk ↦
        slide j (sub hj) k (sub hk))
    have ni : i∉F := fun h ↦ (mem_filter.mp (sF h)).2 mem
    have block (j) (hj : j∈F) : Disjoint (E i) (E j) := by
      by_contra touch
      have v := sF hj
      exact (mem_filter.mp v).2 (slide i hi j (sub v) (low j (sub v)) touch)
    refine ⟨insert t T,insert i F,insert_subset hi (sF.trans sub),?_,?_,?_⟩
    · intro j hj; by_cases good : t∈E j
      · exact ⟨t,mem_insert_self ..,good⟩
      · obtain ⟨k,hk,v⟩ := hit j (mem_filter.mpr ⟨hj,good⟩); exact ⟨k,mem_insert_of_mem hk,v⟩
    · intro j hj k hk ne; rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hk with rfl|b
      · exact False.elim (ne rfl)
      · exact block _ b
      · exact (block _ a).symm
      · exact dis j a k b ne
    · rw [card_insert_of_notMem ni]; exact (card_insert_le ..).trans (Nat.succ_le_succ cap)
  · rw [not_nonempty_iff_eq_empty.mp nu]; exact ⟨∅,∅,by simp⟩

/-- **The sparsest nonnegative tape with prescribed window peaks has disjoint witness demands.**
Take positive peak reports on finitely many closed integer windows. There is a tape
supported on at most $k$ sites producing all those maxima if and only if every window
has an eligible site and no subfamily with pairwise disjoint eligible sets contains more
than $k$ reports. Disjointness refers to possible peak sites, not the original windows:
two intersecting windows can require separate nonzero symbols. The decoder may choose
new heights and new peak sites; it is not limited to pruning one previously fitted tape.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, published December 2012
version, §5.1, Definition 5.2, p. 133. Vadhan considers worst-case recovery at indexed symbols. The
disjoint lower certificate and joint sparse realization for peak-only reports are derived here.
-/
theorem budget {I : Type*} (U : Finset I) (l r h : I → ℕ)
    (positive : ∀ i ∈ U, 0 < h i) (k : ℕ) :
    (∃ T : Finset ℕ,∃ x : ℕ → ℕ,T.card≤k ∧ (∀ t,t∉T → x t=0) ∧
      ∀ i∈U,(Icc (l i) (r i)).sup x=h i) ↔
    (∀ i∈U,(eligible U l r h i).Nonempty) ∧
      ∀ F⊆U,(∀ i∈F,∀ j∈F,i≠j → Disjoint (eligible U l r h i) (eligible U l r h j)) → F.card≤k := by
  classical
  let W := fun i ↦ Icc (l i) (r i); let E := eligible U l r h
  constructor
  · rintro ⟨T,x,cap,support,meas⟩
    have witness (i) (hi : i∈U) : ∃ t∈T,t∈E i := by
      have nz : (W i).Nonempty := by
        by_contra! no
        have val := meas i hi
        change (W i).sup x=_ at val
        rw [no,sup_empty] at val
        have z := positive i hi
        simp at val
        omega
      obtain ⟨t,ht,top⟩ := sup_mem_of_nonempty (f:=x) nz; rw [meas i hi] at top
      have keep : t∈T := by by_contra no; have e := support t no; have z := positive i hi; omega
      refine ⟨t,keep,mem_filter.mpr ⟨ht,?_⟩⟩; intro j hj m; rw [←top,←meas j hj]; exact le_sup m
    refine ⟨fun i hi ↦ by obtain ⟨t,_,m⟩ := witness i hi; exact ⟨t,m⟩,?_⟩
    intro F sub dis; choose f keep elig using witness
    let pick := fun i ↦ if hi : i∈U then f i hi else 0
    apply le_trans _ cap; apply card_le_card_of_injOn pick
    · intro i hi; simpa [pick,sub hi] using keep i (sub hi)
    · intro i a j b eq
      by_contra ne
      have m : pick i∈E i := by
        simpa [pick,sub a] using elig i (sub a)
      have n : pick j∈E j := by simpa [pick,sub b] using elig j (sub b)
      exact disjoint_left.mp (dis i a j b ne) m (eq ▸ n)
  · rintro ⟨non,bound⟩
    have latest (i) (m : i∈U) : (E i).sup id∈E i := by
      simpa using (sup_mem_of_nonempty (f:=id) (non i m))
    have slide (i) (hi : i∈U) (j) (hj : j∈U) (le : (E i).sup id≤(E j).sup id) (meet : ¬Disjoint
        (E i) (E j)) : (E i).sup id∈E j := by
      obtain ⟨z,zi,zj⟩ := not_disjoint_iff.mp meet
      have x := mem_filter.mp zi; have y := mem_filter.mp zj
      have eq : h i=h j := Nat.le_antisymm (x.2 j hj y.1) (y.2 i hi x.1)
      have top := mem_filter.mp (latest i hi)
      have endj := (mem_Icc.mp (mem_filter.mp (latest j hj)).1).2
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp y.1).1.trans (le_sup (f:=id) zi),le.trans
          endj⟩,?_⟩
      rw [←eq]; exact top.2
    obtain ⟨T,F,sub,hit,dis,cap⟩ := pack E U non slide
    let x := fun t ↦ if t∈T then (U.filter (fun i ↦ t∈E i)).sup h else 0
    have upper (i) (hi : i∈U) (t) (m : t∈W i) : x t≤h i := by
      dsimp [x]
      split_ifs
      · apply Finset.sup_le; intro j hj
        exact (mem_filter.mp (mem_filter.mp hj).2).2 i hi m
      · exact Nat.zero_le _
    refine ⟨T,x,cap.trans (bound F sub dis),fun t ht ↦ by simp [x,ht],?_⟩
    intro i hi; apply Nat.le_antisymm (Finset.sup_le (fun t m ↦ upper i hi t m))
    obtain ⟨t,ht,m⟩ := hit i hi
    have htx : h i≤x t := by simp only [x,ht,ite_true]; exact le_sup (mem_filter.mpr ⟨hi,m⟩)
    exact htx.trans (le_sup (mem_filter.mp m).1)

end MathlibExt.InformationTheory.SparseWindowPeakCertificates
