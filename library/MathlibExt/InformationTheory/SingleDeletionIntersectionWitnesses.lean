/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.InformationTheory.FixedBurstDeletionRuns
import Mathlib.Tactic

/-!
# Endpoint witnesses for the intersection of single-deletion balls

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, noisy reports and combinatorial decoding, pp. 132–134. Vadhan uses common received words to
describe decoding ambiguity for substitutions. The deletion channel and the two canonical
witnesses are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleDeletionIntersectionWitnesses
open Finset FixedBurstDeletionRuns
variable {A : Type*}

/-- **Shortened word after dropping one site.** From the input positions $0,\dots,n$ omit
$\min(d,n)$; the shortened output has $n$ letters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, noisy reports and combinatorial decoding, pp. 132–134. Vadhan describes words by indexed
symbols. This is the case of one deleted letter of `FixedBurstDeletionRuns.readBurst`. -/
abbrev shortened (n : ℕ) (x : ℕ → A) (d : ℕ) : Fin n → A := readBurst x 1 n d

private theorem orderedDrop {n i j L R : ℕ} (x y : ℕ → A) (ij : i ≤ j) (jr : j ≤ n)
    (l : x L ≠ y L) (r : x R ≠ y R) (lr : L ≤ R) (rn : R ≤ n)
    (before : ∀ k < L, x k = y k) (after : ∀ k, R < k → k ≤ n → x k = y k)
    (eq : shortened n x i = shortened n y j) :
    shortened n x i=shortened n x L ∧ shortened n x L=shortened n y R := by
  have left k (h : k < i) : x k=y k := by
    have e := congrFun eq ⟨k,by omega⟩; simpa [shortened,readBurst,h,show k < j by omega] using e
  have right k (h : j < k) (lim : k≤n) : x k=y k := by
    have e := congrFun eq ⟨k-1,by omega⟩
    simpa [shortened,readBurst,show ¬k-1 < i by omega,show ¬k-1 < j by omega,
      show k-1+1=k by omega] using e
  have inner k (a : i≤k) (b : k < j) : x (k+1)=y k := by
    have e := congrFun eq ⟨k,by omega⟩; simpa [shortened,readBurst,not_lt.mpr a,b] using e
  have il : i≤L := by by_contra! h; exact l (left L h)
  have rj : R≤j := by by_contra! h; exact r (right R h rn)
  have ex : shortened n x i=shortened n x L := by
    funext k; dsimp [shortened,readBurst]; split_ifs with a b c
    all_goals first | rfl | omega |
      exact (inner k (by omega) (by omega)).trans (before k (by omega)).symm
  refine ⟨ex,?_⟩; funext k; dsimp [shortened,readBurst]; split_ifs with a b c
  all_goals first | exact before k (by omega) | omega |
    exact inner k (by omega) (by omega) | exact after (k+1) (by omega) (by omega)

/-- **Two endpoint alignments exhaust all common single deletions.** Suppose two
finite words of length $n+1$ differ, with first mismatch at $L$ and last at $R$. Only two
length-$n$ candidates need testing: delete $L$ in one parent and $R$ in the other, or switch
the roles of the parents. Both tests use equality of the resulting words. Each successful
alignment contributes one report, with duplicates ignored, so the intersection has at most
two elements. Unchanged runs and the case $L=R$ require no exceptions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, noisy reports and combinatorial decoding, pp. 132–134. Vadhan uses common received words
for substitution ambiguity. The one-deletion model and the two-endpoint intersection description
are proved here. -/
theorem witnesses [DecidableEq A] (n L R : ℕ) (x y : ℕ → A) (lr : L ≤ R) (rn : R ≤ n)
    (fl : x L ≠ y L) (fr : x R ≠ y R) (before : ∀ k < L, x k = y k)
    (after : ∀ k, R < k → k ≤ n → x k = y k) :
    let deck := fun w : ℕ → A ↦ (range (n+1)).image (shortened n w)
    let put := fun (u v : Fin n → A) ↦ if u=v then ({u} : Finset (Fin n → A)) else ∅
    let T := put (shortened n x L) (shortened n y R) ∪ put (shortened n y L) (shortened n x R)
    deck x ∩ deck y=T ∧ T.card≤2 := by
  classical
  intro deck put T
  have hit (u v w : Fin n → A) : w∈put u v ↔ u=v ∧ w=u := by dsimp [put]; split_ifs <;> simp_all
  constructor
  · ext w; simp only [mem_inter,deck,mem_image,mem_range,T,mem_union,hit]; constructor
    · rintro ⟨⟨i,hi,ei⟩,j,hj,ej⟩
      rcases le_total i j with le|le
      · obtain ⟨a,b⟩ := orderedDrop x y le (by omega) fl fr lr rn before after (ei.trans ej.symm)
        exact Or.inl ⟨b,ei.symm.trans a⟩
      · obtain ⟨a,b⟩ := orderedDrop y x le (by omega) (Ne.symm fl) (Ne.symm fr) lr rn
          (fun k hk ↦ (before k hk).symm) (fun k h k' ↦ (after k h k').symm) (ej.trans ei.symm)
        exact Or.inr ⟨b,ej.symm.trans a⟩
    · rintro (⟨eq,rfl⟩|⟨eq,rfl⟩)
      · exact ⟨⟨L,by omega,rfl⟩,R,by omega,eq.symm⟩
      · exact ⟨⟨R,by omega,eq.symm⟩,L,by omega,rfl⟩
  · have small (u v : Fin n → A) : (put u v).card≤1 := by dsimp [put]; split_ifs <;> simp
    exact (card_union_le ..).trans (Nat.add_le_add (small ..) (small ..))

end MathlibExt.InformationTheory.SingleDeletionIntersectionWitnesses
