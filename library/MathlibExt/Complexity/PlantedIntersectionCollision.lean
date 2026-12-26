/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **Collision of two candidate witnesses.** In a block of $m>0$ positions, plant a uniform
position $v$ and independently keep every other position with probability $p\in(0,1]$.
Choose a position uniformly from the resulting set. The chance of choosing $v$ equals
$[1-(1-p)^m]/(mp)$, and is therefore at most $1/(mp)$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
The statement and proof here are this formalization’s own. -/
theorem planted_intersection_collision {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) :
    let mass := fun (v : Fin m) (Q : Finset (Fin m)) => if v ∈ Q then
      p^(Q.card-1) * (1-p)^(m-Q.card) else 0
    let collision := (∑ v : Fin m, ∑ Q : Finset (Fin m), mass v Q / Q.card) / m
    collision = (1-(1-p)^m) / (m*p) ∧ collision ≤ 1/(m*p) := by
  classical
  intro mass collision
  have term (Q : Finset (Fin m)) : p*(∑ v : Fin m, mass v Q / Q.card) =
      if Q = ∅ then 0 else p^Q.card*(1-p)^(m-Q.card) := by
    by_cases e : Q = ∅
    · simp [mass,e]
    · have c := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      have pos : (Q.card : ℝ) ≠ 0 := by exact_mod_cast c.ne'
      simp only [mass,ite_div,zero_div, ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
        nsmul_eq_mul,e,ite_false]
      rw [mul_div_cancel₀ _ pos, ← mul_assoc, ← pow_succ',Nat.sub_add_cancel c]
  have total : (∑ Q : Finset (Fin m), p^Q.card*(1-p)^(m-Q.card)) = 1 := by
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin m) p (1-p)
  have nonempty : (∑ Q : Finset (Fin m), if Q = ∅ then 0 else p^Q.card*(1-p)^(m-Q.card)) =
      1-(1-p)^m := by
    have add := sum_erase_add (univ : Finset (Finset (Fin m)))
      (fun Q => p^Q.card*(1-p)^(m-Q.card)) (mem_univ ∅)
    rw [total] at add
    simp only [card_empty,pow_zero,Nat.sub_zero,one_mul] at add
    have e : (∑ Q : Finset (Fin m), if Q = ∅ then 0 else p^Q.card*(1-p)^(m-Q.card)) =
        ∑ Q ∈ univ.erase (∅ : Finset (Fin m)), p^Q.card*(1-p)^(m-Q.card) := by
      have hs : (univ : Finset (Finset (Fin m))).erase ∅ =
          univ.filter (fun Q : Finset (Fin m) ↦ Q ≠ ∅) := by
        ext Q
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      rw [hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Q _
      by_cases hQ : Q = ∅ <;> simp [hQ]
    rw [e]; linarith
  have eval : collision = (1-(1-p)^m) / (m*p) := by
    dsimp only [collision]; rw [Finset.sum_comm]
    have val : p*(∑ Q, ∑ v : Fin m, mass v Q / Q.card) = 1-(1-p)^m := by
      rw [mul_sum]; simp only [term]; exact nonempty
    have nz : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp; nlinarith
  refine ⟨eval,eval.le.trans ?_⟩; apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [pow_nonneg (sub_nonneg.mpr hq) m]

end MathlibExt.Computability.CommunicationComplexity
