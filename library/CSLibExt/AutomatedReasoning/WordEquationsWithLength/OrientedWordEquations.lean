/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationsWithLength.RestrictedWordEquations
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Oriented word equations

A single order must work for the variable occurrences on both sides. For a regular
word equation this is equivalent to agreement of the shared-variable projections.
-/

@[expose] public section

set_option autoImplicit false

open scoped List

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

variable {α V : Type*}

/-- A word equation is oriented if some linear order on all variables makes the
variable occurrences on each side nondecreasing, ignoring constants. -/
def IsOriented (e : WordEq α V) : Prop :=
  ∃ o : LinearOrder V, (sideVariables e.lhs).Pairwise o.le ∧ (sideVariables e.rhs).Pairwise o.le

-- Move `a` to the front, leaving every other pair in its original order.
private theorem exists_order_cons (o : LinearOrder V) (a : V) :
    ∃ p : LinearOrder V, ∀ {xs : List V}, a ∉ xs → xs.Pairwise o.le → (a :: xs).Pairwise p.le := by
  let key : V → ℕ ×ₗ V := fun v => toLex (if v = a then 0 else 1, v)
  have hinj : Function.Injective key := fun _ _ h => congrArg (fun t => (ofLex t).2) h
  refine ⟨LinearOrder.lift' key hinj, ?_⟩
  intro xs ha hxs
  have hne : ∀ x ∈ xs, x ≠ a := fun _ hx e => ha (e ▸ hx)
  refine List.pairwise_cons.mpr ⟨?_, hxs.imp_of_mem ?_⟩
  · intro x hx
    change key a ≤ key x
    simp [key, Prod.Lex.toLex_le_toLex, hne x hx]
  · intro x y hx hy hxy
    change key x ≤ key y
    simpa [key, Prod.Lex.toLex_le_toLex, hne x hx, hne y hy] using hxy

-- Remove a head that is either shared at the front or absent on the other side.
-- When both sides are exhausted, start with a well-order of the whole type, so
-- unused variables are ordered too.
private theorem commonOrder_of_no_inversion {xs ys : List V} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ x y, [x, y] <+ xs → ¬ [y, x] <+ ys) :
    ∃ o : LinearOrder V, xs.Pairwise o.le ∧ ys.Pairwise o.le := by
  match xs, ys with
  | [], [] =>
    obtain ⟨o, _⟩ := exists_wellFoundedLT V
    exact ⟨o, .nil, .nil⟩
  | [], b :: ys =>
    obtain ⟨hb, hys⟩ := List.nodup_cons.mp hy
    obtain ⟨o, _, hr⟩ := commonOrder_of_no_inversion hx hys
      (fun x y hxy hyx => h x y hxy (hyx.cons b))
    obtain ⟨p, hp⟩ := exists_order_cons o b
    exact ⟨p, .nil, hp hb hr⟩
  | a :: xs, ys =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hx
    by_cases hay : a ∈ ys
    · cases ys with
      | nil => cases hay
      | cons b ys =>
        obtain ⟨hb, hys⟩ := List.nodup_cons.mp hy
        rcases List.mem_cons.mp hay with hab | hay
        · subst b
          obtain ⟨o, hl, hr⟩ := commonOrder_of_no_inversion hxs hys
            (fun x y hxy hyx => h x y (hxy.cons a) (hyx.cons a))
          obtain ⟨p, hp⟩ := exists_order_cons o a
          exact ⟨p, hp ha hl, hp hb hr⟩
        · -- If `a` occurs later on the right, `b` cannot also occur later on the left.
          have hbx : b ∉ a :: xs := by
            rintro hmem
            rcases List.mem_cons.mp hmem with rfl | hbx
            · exact hb hay
            · exact h a b ((List.singleton_sublist.mpr hbx).cons_cons a)
                ((List.singleton_sublist.mpr hay).cons_cons b)
          obtain ⟨o, hl, hr⟩ := commonOrder_of_no_inversion hx hys
            (fun x y hxy hyx => h x y hxy (hyx.cons b))
          obtain ⟨p, hp⟩ := exists_order_cons o b
          exact ⟨p, (hp hbx hl).tail, hp hb hr⟩
    · obtain ⟨o, hl, hr⟩ := commonOrder_of_no_inversion hxs hy
        (fun x y hxy => h x y (hxy.cons a))
      obtain ⟨p, hp⟩ := exists_order_cons o a
      exact ⟨p, hp ha hl, (hp hay hr).tail⟩
termination_by xs.length + ys.length

/-- A regular word equation is regular-ordered exactly when it is oriented.
Either side may be empty, and variables need not occur on both sides. -/
theorem isRegularOrdered_iff_isOriented [DecidableEq V] {e : WordEq α V} (he : e.IsRegular) :
    e.IsRegularOrdered ↔ e.IsOriented := by
  rw [isRegularOrdered_iff_no_inversion]
  constructor
  · exact fun ⟨_, h⟩ => commonOrder_of_no_inversion he.1 he.2 h
  · rintro ⟨o, hl, hr⟩
    refine ⟨he, fun x y hxy hyx => ?_⟩
    have hne : x ≠ y := List.pairwise_iff_forall_sublist.mp he.1 hxy
    exact hne (o.le_antisymm x y (List.pairwise_iff_forall_sublist.mp hl hxy)
      (List.pairwise_iff_forall_sublist.mp hr hyx))

end Cslib.AutomatedReasoning.StringConstraints.WordEq
