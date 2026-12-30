/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DirectedBranchGroupTorsion

open MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14Wanted

-- The symmetric group on two letters acts on binary words. The transposition carries the spine
-- letter `0` to the side letter `1` on every level, so the side letters do not escape.
private abbrev P := Equiv.Perm (Fin 2)

private def D : BranchData (fun _ => Fin 2) Unit P where
  spine _ := 0
  side _ := 1
  action _ _ := MonoidHom.id P

private def rootSwap (n : ℕ) : Equiv.Perm (Word (fun _ => Fin 2) n) := atRoot (Equiv.swap 0 1 : P)

private noncomputable def directedSwap (n : ℕ) : Equiv.Perm (Word (fun _ => Fin 2) n) :=
  D.directedHom n () (Equiv.swap 0 1)

private theorem product_mem (n : ℕ) : rootSwap n * directedSwap n ∈ D.group n :=
  mul_mem (Subgroup.subset_closure
      ⟨.inl ⟨_, D.rootGroup_eq_range n ▸ ⟨Equiv.swap 0 1, rfl⟩⟩, rfl⟩)
    (Subgroup.subset_closure ⟨.inr ((), Equiv.swap 0 1), rfl⟩)

private theorem directedSwap_zero (n : ℕ) (v : Word (fun _ => Fin 2) (n + 1)) :
    directedSwap n (.cons 0 v) = .cons 0 (directedSwap (n + 1) v) := by
  change directedFun (fun _ => (0 : Fin 2)) (fun _ => 1) (fun _ => Equiv.swap 0 1) (.cons 0 v) =
    .cons 0 (directedFun (fun _ => (0 : Fin 2)) (fun _ => 1) (fun _ => Equiv.swap 0 1) v)
  simp [directedFun]

private theorem directedSwap_one (n : ℕ) (v : Word (fun _ => Fin 2) (n + 1)) :
    directedSwap n (.cons 1 v) = .cons 1 (rootSwap (n + 1) v) := by
  change directedFun (fun _ => (0 : Fin 2)) (fun _ => 1) (fun _ => Equiv.swap 0 1) (.cons 1 v) = _
  simp [directedFun, rootSwap]

private theorem product_zero (n : ℕ) (v : Word (fun _ => Fin 2) (n + 1)) :
    (rootSwap n * directedSwap n) (.cons 0 v) = .cons 1 (directedSwap (n + 1) v) := by
  rw [Equiv.Perm.mul_apply, directedSwap_zero]
  rfl

private theorem product_one (n : ℕ) (v : Word (fun _ => Fin 2) (n + 1)) :
    (rootSwap n * directedSwap n) (.cons 1 v) = .cons 0 (rootSwap (n + 1) v) := by
  rw [Equiv.Perm.mul_apply, directedSwap_one]
  rfl

private theorem product_sq_pow (n j : ℕ) (v : Word (fun _ => Fin 2) (n + 1)) :
    ((rootSwap n * directedSwap n) ^ (2 * j)) (.cons 0 v) =
      .cons 0 (((rootSwap (n + 1) * directedSwap (n + 1)) ^ j) v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, pow_two, Equiv.Perm.mul_apply,
      product_zero, product_one, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

private theorem product_pow_ne_one (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (rootSwap n * directedSwap n) ^ k ≠ 1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro h
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · refine ih j (by omega) (by omega) (n + 1) (Equiv.ext fun v => ?_)
      have := Equiv.congr_fun h (.cons 0 v)
      rw [product_sq_pow] at this
      exact (Word.cons.inj this).2
    · have := Equiv.congr_fun h (.cons 0 .nil)
      rw [pow_succ', Equiv.Perm.mul_apply, product_sq_pow, product_zero] at this
      exact absurd (Word.cons.inj this).1 (by decide)

-- So the group contains an element of infinite order, although `P` is finite: the torsion
-- criterion fails without its hypothesis on the side letters.
example : IsMulTorsion P ∧ ∃ g ∈ D.group 0, ¬ IsOfFinOrder g := by
  refine ⟨isMulTorsion_of_finite, _, product_mem 0, fun h => ?_⟩
  obtain ⟨k, hk, hg⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact product_pow_ne_one k hk 0 hg
