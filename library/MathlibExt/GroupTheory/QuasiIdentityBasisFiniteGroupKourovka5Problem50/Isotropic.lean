/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Isotropic evaluations on short tuples

Over the field of three elements the vector with three entries $1,1,-1$ has square length
zero. If the last two positions agree on a list of tuples, its evaluation agrees with that
of the first position on the entire list.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

/-- **Isotropic evaluation on a finite list of vectors.** Let $V$ be a finite vector space over
the field of three elements. Given $n$ vectors in $V^{d+1}$, where $d>|V|^n$, there is a scalar
vector $s$ with $\sum_i s_i^2=0$ such that each vector $v$ in the list satisfies
$\sum_i s_i v_i=v_0$. -/
public theorem exists_isotropic_evaluation {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] {n d : ℕ} (hd : Fintype.card V ^ n < d) (v : Fin n → Fin (d + 1) → V) :
    ∃ s : Fin (d + 1) → ZMod 3, (∑ i, s i ^ 2) = 0 ∧ ∀ a, ∑ i, s i • v a i = v a 0 := by
  classical
  let f (i : Fin d) (a : Fin n) := v a i.succ
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hd)
  let s (i : Fin (d + 1)) : ZMod 3 :=
    if i = 0 then 1 else if i = j.succ then 1 else if i = k.succ then -1 else 0
  have sq (i : Fin (d + 1)) : s i ^ 2 =
      (if i = 0 then 1 else 0) + (if i = j.succ then 1 else 0) +
        (if i = k.succ then 1 else 0) := by
    have hne := Fin.succ_injective _ |>.ne hjk
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = j.succ <;> by_cases h₂ : i = k.succ <;>
      simp_all [s]
  refine ⟨s, ?_, fun a => ?_⟩
  · simp only [sq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    decide
  · have term (i : Fin (d + 1)) : s i • v a i = (if i = 0 then v a 0 else 0) +
        (if i = j.succ then v a j.succ else 0) - (if i = k.succ then v a k.succ else 0) := by
      have hne := Fin.succ_injective _ |>.ne hjk
      by_cases h₀ : i = 0 <;> by_cases h₁ : i = j.succ <;> by_cases h₂ : i = k.succ <;>
        simp_all [s]
    have hval : v a j.succ = v a k.succ := congrFun he a
    simp [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, hval]

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
