/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Kernels of powers of a unipotent endomorphism

Let `V` be a vector space over a field of characteristic zero and `g` a unipotent endomorphism of
`V`, that is, `g - 1` is nilpotent. Then `g ^ n - 1` and `g - 1` have the same kernel for every
`n ≠ 0`, and so `g` is the identity if it has finite order:

* `Module.End.ker_pow_sub_one_eq_ker_sub_one_of_isNilpotent`;
* `Module.End.eq_one_of_isNilpotent_sub_one_of_pow_eq_one`.

Indeed `g ^ n - 1 = s (g - 1)` with `s = ∑_{i < n} g ^ i`, and `s = n + (g - 1) t` for an
endomorphism `t` commuting with `g`, so `s` is a unit since `n` is invertible. In characteristic
`p > 0` the second statement fails: a nontrivial transvection has order `p`.

Reference: B. Conrad, *Semistable reduction for abelian varieties*, seminar notes, Stanford,
http://math.stanford.edu/~conrad/mordellsem/Notes/L13.pdf: proof of Lemma 5.9, p. 21.
-/

@[expose] public section

open Finset

namespace Module.End

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Kernels of powers of a unipotent endomorphism.** Let `V` be a vector space over a field of
characteristic zero and `g` an endomorphism of `V` with `g - 1` nilpotent. Then for every `n ≠ 0`,
the kernels of `g ^ n - 1` and `g - 1` are equal: a vector fixed by `g ^ n` is fixed by `g`.

This is the statement proved in Conrad, *Semistable reduction for abelian varieties*, proof of
Lemma 5.9, p. 21, there for a finite-dimensional vector space; here `V` is any vector space. -/
theorem ker_pow_sub_one_eq_ker_sub_one_of_isNilpotent {g : Module.End K V}
    (hg : IsNilpotent (g - 1)) {n : ℕ} (hn : n ≠ 0) :
    LinearMap.ker (g ^ n - 1) = LinearMap.ker (g - 1) := by
  have hcomm : ∀ x : Module.End K V, Commute g x → Commute (g - 1) x :=
    fun x hx => hx.sub_left (Commute.one_left x)
  have hs : ∑ i ∈ range n, g ^ i - (n : Module.End K V) =
      (∑ i ∈ range n, ∑ j ∈ range i, g ^ j) * (g - 1) := by
    rw [sum_mul]
    simp_rw [geom_sum_mul]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_one]
  have hnil : IsNilpotent (∑ i ∈ range n, g ^ i - (n : Module.End K V)) := by
    rw [hs]
    exact ((hcomm _ (Commute.sum_right _ _ _ fun i _ =>
      Commute.sum_right _ _ _ fun j _ => Commute.self_pow g j)).symm).isNilpotent_mul_left hg
  have hn' : IsUnit (n : Module.End K V) := by
    rw [← map_natCast (algebraMap K (Module.End K V))]
    exact ((Nat.cast_ne_zero.mpr hn).isUnit).map _
  have hunit : IsUnit (∑ i ∈ range n, g ^ i) := by
    simpa using hnil.isUnit_add_left_of_commute hn' (Nat.cast_commute n _).symm
  rw [← geom_sum_mul, Module.End.mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot]
  exact LinearMap.ker_eq_bot_of_injective ((Module.End.isUnit_iff _).mp hunit).injective

/-- **A unipotent endomorphism of finite order is the identity.** Let `V` be a vector space over a
field of characteristic zero and `g` an endomorphism of `V` with `g - 1` nilpotent. If
`g ^ n = 1` for some `n ≠ 0`, then `g = 1`.

This is the case `g ^ n = 1` of the statement proved in Conrad, *Semistable reduction for abelian
varieties*, proof of Lemma 5.9, p. 21: `g - 1` has the same kernel as `g ^ n - 1 = 0`
(`Module.End.ker_pow_sub_one_eq_ker_sub_one_of_isNilpotent`). -/
theorem eq_one_of_isNilpotent_sub_one_of_pow_eq_one {g : Module.End K V}
    (hg : IsNilpotent (g - 1)) {n : ℕ} (hn : n ≠ 0) (h : g ^ n = 1) : g = 1 := by
  have hker := ker_pow_sub_one_eq_ker_sub_one_of_isNilpotent hg hn
  rw [h, sub_self, LinearMap.ker_zero] at hker
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker.symm)

end Module.End
