/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.DiskTurns
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.Fintype.Card

/-!
# Comparing the same turn signs in the two boundary orders

A segment starting at `i` ends at the next rim juncture `t i`. Continuing around its piece takes
one to the mate of `t i`. Thus the sign comparison at a segment on its piece boundary and the sign
comparison at that segment on its rim boundary are complementary, not equal. Counts are taken on
occurrences, so a repeated letter or a repeated winding is not identified with its other copies.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

private theorem count_pairs (a : Bool) (l : List Bool) :
    changes a l = (((a :: l).zip l).filter (fun p ↦ decide (p.1 ≠ p.2))).length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => by_cases he : a = x <;> simp [changes, he, ih, Nat.add_comm]

private theorem cyc_cons (a : Bool) (l : List Bool) :
    cyclicChanges (a :: l) =
      (((a :: l).zip (l ++ [a])).filter (fun p ↦ decide (p.1 ≠ p.2))).length := by
  have h := count_pairs a (l ++ [a])
  have eq := List.zip_append (l₁ := a :: l) (r₁ := [a]) (l₂ := l ++ [a]) (r₂ := []) (by simp)
  simp only [List.append_nil, show [a].zip ([] : List Bool) = [] from rfl] at eq
  simpa only [cyclicChanges, ← List.cons_append, eq] using h

/-- For any list of distinct dart occurrences, the ordinary cyclic sign-change count is the
number of occurrences whose sign differs from the sign of the face successor. -/
public theorem cyclicChanges_formPerm {D : Type*} [DecidableEq D] (l : List D) (hn : l.Nodup)
    (c : D → Bool) : cyclicChanges (l.map c) =
      (l.filter fun d ↦ decide (c d ≠ c (l.formPerm d))).length := by
  cases l with
  | nil => rfl
  | cons d ds =>
    rw [List.map_cons, cyc_cons]
    have eq : (d :: ds).map (d :: ds).formPerm = ds ++ [d] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map]
      by_cases h : i < ds.length
      · rw [List.getElem_append_left h, List.formPerm_apply_lt_getElem _ hn i (by simpa using h)]
        rfl
      · have he : i = ds.length := by simp at hi; omega
        subst i
        rw [List.formPerm_apply_getElem_length, List.getElem_append_right (by omega)]
        simp
    let p := (d :: ds).formPerm
    have zipMap (u : List D) : (u.map c).zip (u.map (c ∘ p)) = u.map (fun a ↦ (c a, c (p a))) := by
      induction u with
      | nil => rfl
      | cons x l ih => simp [ih]
    have e := congrArg (List.map c) eq
    change List.map c (List.map p (d :: ds)) = _ at e
    rw [List.map_map, List.map_append, List.map_singleton] at e
    change (((List.map c (d :: ds)).zip (ds.map c ++ [c d])).filter _).length = _
    rw [← e, zipMap, List.filter_map]
    simp [p, Function.comp_def]

/-- Count consistency on pieces and inconsistency on relator rims on one and the same segment
set. The input sign is read at the *start* of an oriented turn. -/
public theorem complementary_turn_counts {D : Type*} [Fintype D] (t m : Equiv.Perm D)
    (c : D → Bool) (flip : ∀ d, c (m d) ≠ c d) :
    let q := m * t
    (Finset.univ.filter (fun d ↦ c (t d) ≠ c (t (q d)))).card +
      (Finset.univ.filter (fun d ↦ c d ≠ c (t d))).card = Fintype.card D := by
  classical
  intro q
  have comp (d : D) : c (t d) ≠ c (t (q d)) ↔ c (q d) = c (t (q d)) := by
    have h : c (q d) ≠ c (t d) := flip _
    revert h
    generalize c (q d) = x
    generalize c (t d) = y
    generalize c (t (q d)) = z
    cases x <;> cases y <;> cases z <;> decide
  have first : (Finset.univ.filter (fun d ↦ c (t d) ≠ c (t (q d)))).card =
      (Finset.univ.filter (fun d ↦ c d = c (t d))).card := by
    apply Finset.card_bij (fun d _ ↦ q d)
    · intro d hd; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, comp] using hd
    · exact fun _ _ _ _ h ↦ q.injective h
    · intro d hd
      exact ⟨q.symm d, by simpa [comp] using hd, q.apply_symm_apply d⟩
  rw [first, Finset.card_filter_add_card_filter_not]
  exact Finset.card_univ

end MathlibExt.GroupTheory.WiegoldNormalRank
