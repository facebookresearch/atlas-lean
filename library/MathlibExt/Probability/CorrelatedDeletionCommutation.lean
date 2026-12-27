/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exchanging a subset filter with correlated deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares laws via their
event probabilities. The criterion for exchanging a deletion filter with a mask menu is derived
here.
-/

@[expose] public section

namespace MathlibExt.Probability.CorrelatedDeletionCommutation
open Finset

/-- **Inputs that no challenge mask can separate from a requested group of names.**
A finite challenge menu lists the possible masks. From the supplied input retain every
name that belongs to all masks covering the target. If no mask covers it, keep the
entire input. The target need not be a singleton and mask coordinates can be dependent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan considers
events under finite random choices. The forced-input set for a correlated deletion survey is
defined here. -/
def core {I : Type*} [DecidableEq I] (menu : Finset (Finset I)) (A S : Finset I) :=
  S.filter (fun i ↦ ∀ M∈menu,A⊆M → i∈M)

private theorem cut {I : Type*} [DecidableEq I] (U : Finset (Finset I)) (A S M : Finset I)
    (mem : M ∈ U) (cover : A ⊆ M) : core U A (S ∩ M) = core U A S := by
  ext i; simp only [core,mem_filter,mem_inter]; constructor
  · rintro ⟨⟨a,_⟩,t⟩; exact ⟨a,t⟩
  · rintro ⟨a,t⟩; exact ⟨⟨a,t _ mem cover⟩,t⟩

/-- **Forced inputs characterize filters commuting with correlated deletion masks.**
On each input set $S$ a filter returns a random subset. Write $R(S,A)$ for the chance
that it keeps every name in $A$; in particular it is zero if the input lacks a requested
name. Give each listed challenge mask strictly positive weight. Applying a random mask
before or after the filter gives identical joint survival readings for every input and
target precisely when each reading depends only on the input names inseparable from
that target by the menu. Weights may be unnormalized. Only the no-birth zeroes are
needed of the response table, so the statement also applies to signed readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan uses event
probabilities to compare finite laws. The support-sensitive commutation criterion for two
deletion operations is derived here. -/
theorem commute_iff {I : Type*} [DecidableEq I] (U : Finset (Finset I))
    (w : Finset I → ℝ) (pos : ∀ M ∈ U, 0 < w M) (R : Finset I → Finset I → ℝ)
    (absent : ∀ S A, ¬A⊆S → R S A = 0) :
    (∀ S A, (∑ M∈U,w M*R (S∩M) A)=(∑ M∈U with A⊆M,w M)*R S A) ↔
      ∀ S A,R S A=R (core U A S) A := by
  classical
  have restrict (S A) : (∑ M∈U,w M*R (S∩M) A)=∑ M∈U with A⊆M,w M*R (S∩M) A := by
    symm; apply sum_subset (filter_subset _ _); intro M hm notin
    rw [absent _ A (fun h ↦ notin (mem_filter.mpr ⟨hm,h.trans inter_subset_right⟩)),mul_zero]
  constructor
  · intro eq S A; induction S using Finset.strongInductionOn; rename_i S ih
    by_cases equal : core U A S=S
    · rw [equal]
    obtain ⟨i,ins,missing⟩ := not_subset.mp (show ¬S⊆core U A S from fun s ↦ equal
        (Subset.antisymm (filter_subset _ _) s))
    have no : ¬∀ M∈U,A⊆M → i∈M := fun t ↦ missing (mem_filter.mpr ⟨ins,t⟩)
    push Not at no; obtain ⟨N,hn,an,ino⟩ := no
    let F := U.filter (fun M ↦ A⊆M); let G := F.filter (fun M ↦ ¬S⊆M)
    have pn : N∈G := mem_filter.mpr ⟨mem_filter.mpr ⟨hn,an⟩,fun s ↦ ino (s ins)⟩
    have good : 0<∑ M∈G,w M := sum_pos' (fun M m ↦ (pos _ (mem_filter.mp (mem_filter.mp
        m).1).1).le) ⟨N,pn,pos N hn⟩
    have value (M) (m : M∈F) : w M*(R S A-R (S∩M) A)=
        if ¬S⊆M then w M*(R S A-R (core U A S) A) else 0 := by
      by_cases sub : S⊆M
      · simp [sub]
      · have strict : S∩M ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun e ↦
          sub (inter_eq_left.mp e)⟩
        rw [ih _ strict,cut U A S M (mem_filter.mp m).1 (mem_filter.mp m).2]; simp [sub]
    have id := eq S A; rw [restrict] at id
    have zero : (∑ M∈G,w M)*(R S A-R (core U A S) A)=0 := by
      rw [sum_mul]; change (∑ M∈F with ¬S⊆M,w M*(R S A-R (core U A S) A))=0
      rw [sum_filter]; calc
        _ = ∑ M∈F,w M*(R S A-R (S∩M) A) := sum_congr rfl (fun M m ↦ (value M m).symm)
        _ = _ := by simp only [mul_sub,sum_sub_distrib,←sum_mul]; exact sub_eq_zero.mpr id.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left good.ne')
  · intro same S A; rw [restrict,sum_mul]; apply sum_congr rfl; intro M m
    rw [same (S∩M) A,cut U A S M (mem_filter.mp m).1 (mem_filter.mp m).2,←same S A]

end MathlibExt.Probability.CorrelatedDeletionCommutation
