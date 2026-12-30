/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Safe lists for interval disagreement profiles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan asks for lists meeting the hidden
pair. The interval restriction, lie allowance and weighted list rule are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IntervalSecretListWindows
open Finset

/-- **A list covers all explanations by two distinct interval-error parents.** Parent
$i$ disagrees with the observed answers on the half-open integer interval $[a_i,b_i)$.
A pair can explain the transcript with at most $t$ lies exactly when its overlap has
at most $t$ positions; empty or inverted intervals have no positions. Safety requires
that no such distinct pair remains outside the list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan asks for a list meeting the pair of
hidden secrets. The interval-error model with a lie budget is defined here. -/
def safe {I : Type*} (a b : I → ℤ) (t : ℕ) (L : Finset I) :=
  ∀ i∉L,∀ j∉L,i≠j → max (a i) (a j)+(t:ℤ)<min (b i) (b j)

/-- **Singletons and common windows suffice to minimize safe-list cost.** Let the
finite nonempty secret set have nonnegative additive listing costs. A list is safe
exactly when its omitted set has size at most one or all omitted intervals contain
one common window of $t+1$ consecutive integers. Every safe list contains a safe
list of no greater cost obtained by omitting exactly one secret, or by omitting every
interval containing a single such window. Ties, empty intervals and zero costs are
allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan permits answers from either of two
secrets. The common-window characterization and weighted candidate reduction are proved here. -/
theorem candidates {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (a b : I → ℤ)
    (t : ℕ) (w : I → ℕ) (L : Finset I) :
    let window := fun z : ℤ ↦ (univ : Finset I).filter (fun i ↦ a i≤z ∧ z+t<b i)
    (safe a b t L ↔ (univ \ L).card≤1 ∨ ∃ z,univ \ L⊆window z) ∧
      (safe a b t L → ∃ M : Finset I,M⊆L ∧ safe a b t M ∧ (∑ i∈M,w i)≤∑ i∈L,w i ∧
        ((∃ i,M=univ.erase i) ∨ ∃ z,M=univ \ window z)) := by
  classical
  intro window
  have mem i : i∈univ \ L ↔ i∉L := by simp
  have charac (K : Finset I) : safe a b t K ↔ (univ \ K).card≤1 ∨ ∃ z,univ \ K⊆window z := by
    constructor
    · intro fit; by_cases small : (univ \ K).card≤1
      · exact Or.inl small
      right; have nonempty : (univ \ K).Nonempty := card_pos.mp (by omega)
      obtain ⟨i,hi,last⟩ := exists_max_image _ a nonempty
      obtain ⟨j,hj,early⟩ := exists_min_image _ b nonempty
      have bound : a i+t<b j := by
        by_cases ij : i=j
        · subst j; have two : ¬(∀ x∈univ \ K,∀ y∈univ \ K,x=y) := mt card_le_one.mpr small
          push Not at two; obtain ⟨u,hu,v,hv,uv⟩ := two
          have other : ∃ x∈univ \ K,x≠i := by by_cases ui : u=i
                                              · exact ⟨v,hv,by aesop⟩
                                              · exact ⟨u,hu,ui⟩
          obtain ⟨x,hx,ne⟩ := other
          have h := fit i (mem_sdiff.mp hi).2 x (mem_sdiff.mp hx).2 ne.symm; omega
        · have h := fit i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2 ij; omega
      refine ⟨a i,?_⟩; intro k hk
      exact mem_filter.mpr ⟨mem_univ _,last k hk,bound.trans_le (early k hk)⟩
    · rintro (small|⟨z,sub⟩) i hi j hj ne
      · exact (ne ((card_le_one.mp small) i (by simp [hi]) j (by simp [hj]))).elim
      · obtain ⟨_,ai,bi⟩ := mem_filter.mp (sub (by simp [hi] : i∈univ \ K))
        obtain ⟨_,aj,bj⟩ := mem_filter.mp (sub (by simp [hj] : j∈univ \ K)); omega
  refine ⟨charac L,?_⟩; intro fit
  have finish (M : Finset I) (sub : M⊆L) (good : safe a b t M)
      (cand : (∃ i,M=univ.erase i) ∨ ∃ z,M=univ \ window z) :=
    And.intro sub (And.intro good (And.intro
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ Nat.zero_le (w i))) cand))
  rcases (charac L).mp fit with small|⟨z,hz⟩
  · let i := if h : (univ \ L).Nonempty then Classical.choose h else Classical.choice ‹Nonempty I›
    have sub : univ.erase i ⊆ L := by
      intro j hj; by_contra hn; have h := (mem j).mpr hn
      have ex : (univ \ L).Nonempty := ⟨j,h⟩
      have hi : i∈univ \ L := by simp [i,ex,Classical.choose_spec ex]
      exact (mem_erase.mp hj).1 ((card_le_one.mp small) j h i hi)
    have good : safe a b t (univ.erase i) := by
      intro x hx y hy ne
      have ex : x=i := by simpa using hx
      have ey : y=i := by simpa using hy
      exact (ne (ex.trans ey.symm)).elim
    exact ⟨_,finish _ sub good (Or.inl ⟨i,rfl⟩)⟩
  · have sub : univ \ window z ⊆ L := by
      intro i h; by_contra hn; exact (mem_sdiff.mp h).2 (hz ((mem i).mpr hn))
    exact ⟨_,finish _ sub ((charac _).mpr (Or.inr ⟨z,by simp⟩)) (Or.inr ⟨z,rfl⟩)⟩

end MathlibExt.InformationTheory.IntervalSecretListWindows
