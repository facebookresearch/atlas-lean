/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Linear hash prediction on a transcript fiber

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64 and Construction 3.23 and Proposition 3.24, p. 65. Vadhan proves
pairwise independence of scalar affine hashes. This conditional law for a finite field-linear seed
and arbitrary consistent linear transcript is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.LinearHashTranscriptFibers
open Finset
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **Transcript forcing criterion.** For a seed in a vector space over a field, observe
one linear image, which may bundle several earlier hash evaluations. On the fiber through
a specified seed a further scalar linear probe is constant exactly when the observation's
kernel is contained in the probe's kernel. The equivalence does not require finiteness or
positive probability of the chosen individual seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64 and Construction 3.23 and Proposition 3.24, p. 65. Proposition
3.24 determines a scalar affine hash from two evaluations. This general test for a probe fixed by
a linear transcript is derived here. -/
theorem forced (T : V →ₗ[F] W) (f : V →ₗ[F] F) (x : V) :
    (∀ y, T y=T x → f y=f x) ↔ T.ker ≤ f.ker := by
  constructor
  · intro same z hz; have zero := LinearMap.mem_ker.mp hz
    have eq := same (z+x) (by simp [zero]); simpa using eq
  · intro sub y hy; have e : y-x ∈ T.ker := LinearMap.mem_ker.mpr (by simp [hy])
    have q := LinearMap.mem_ker.mp (sub e); rw [map_sub] at q; exact sub_eq_zero.mp q

open Classical in
/-- **Exact law of the next hash response.** Over a finite field with a finite uniform
seed space, condition on a consistent linear observation vector. If the scalar probe is
forced, every compatible seed gives the one prescribed response. Otherwise each field value
has the same number of compatible seeds and that count times the field size is the full
transcript fiber size. A translation along a null direction gives a bijection between any
two response fibers. A conditional law is asserted only for a consistent transcript.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64 and Construction 3.23 and Proposition 3.24, p. 65. Vadhan gives
pairwise independence for a specific affine family. The conditional dichotomy and fiber counts
for arbitrary consistent linear observations are derived here. -/
theorem response [Fintype V] [Fintype F] (T : V →ₗ[F] W) (f : V →ₗ[F] F) (x : V) :
    let S := univ.filter (fun y ↦ T y=T x)
    let c := fun a : F ↦ (S.filter (fun y ↦ f y=a)).card
    (T.ker ≤ f.ker → ∀ a,c a=if a=f x then S.card else 0) ∧
      (¬T.ker ≤ f.ker → ∀ a,c a*Fintype.card F=S.card) := by
  classical
  intro S c
  constructor
  · intro sub a; have same := (forced T f x).mpr sub
    by_cases e : a=f x
    · rw [ite_eq_left e]; apply congrArg Finset.card; ext y
      simp only [mem_filter]; constructor
      · exact And.left
      · intro hy; exact ⟨hy,(same y (mem_filter.mp hy).2).trans e.symm⟩
    · rw [ite_eq_right e]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro y hy; obtain ⟨m,z⟩ := mem_filter.mp hy
      exact e (z.symm.trans (same y (mem_filter.mp m).2))
  · intro notSub
    obtain ⟨z,hz,hn⟩ : ∃ z ∈ T.ker,z ∉ f.ker := by
      by_contra! none; exact notSub (fun z hz ↦ none z hz)
    have tz := LinearMap.mem_ker.mp hz; have fn : f z ≠ 0 := fun h ↦ hn (LinearMap.mem_ker.mpr h)
    have equal (a b : F) : c a=c b := by
      let v := ((b-a)/(f z)) • z
      have tv : T v=0 := by simp [v,tz]
      have fv : f v=b-a := by simp [v,div_mul_cancel₀ _ fn]
      apply card_equiv (Equiv.addRight v); intro y
      simp only [S,mem_filter,mem_univ,true_and,Equiv.coe_addRight,map_add,tv,add_zero,fv]
      constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;> linear_combination h.2
    intro a; have sum : S.card=∑ b,c b := card_eq_sum_card_fiberwise (fun i _ ↦ mem_univ (f i))
    rw [sum,sum_eq_card_nsmul (fun b _ ↦ equal b a)]; simp [mul_comm]

end MathlibExt.Probability.LinearHashTranscriptFibers
