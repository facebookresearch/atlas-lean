/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
public import CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesMemNP

/-!
# Polynomial-time operations for lists of labels

To retain each label just once, append it to a running list if absent.
This fold never exceeds the combined encoded length of its inputs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

namespace RawLists

private def extend (t : List ℕ × ℕ) : List ℕ :=
  if t.1.all (fun n => !decide (n = t.2)) then t.1 ++ [t.2] else t.1

private theorem extend_time : Raw extend := by
  have hp : Raw (fun t : List ℕ × ℕ => t.1.all fun n => !decide (n = t.2)) :=
    SerializabilityOfDatabaseHistories.rawAll
      (p := fun t : (List ℕ × ℕ) × ℕ => !decide (t.2 = t.1.2)) .fst
      (.boolOp (fun b _ => !b) (.comp (.pair .snd (.comp .fst .snd)) .natEq) (.const true))
  exact .ite hp (.append .fst (.singleton .snd)) .fst

private theorem extend_append (l : List ℕ) (n : ℕ) :
    extend (l.eraseDups, n) = (l ++ [n]).eraseDups := by
  rw [List.eraseDups_append]
  by_cases h : n ∈ l
  · simp [extend, List.removeAll, List.all_eq_true, List.mem_eraseDups, h]
  · simp [extend, List.removeAll, List.all_eq_true, List.mem_eraseDups, h,
      show [n].eraseDups = [n] by rfl]

private theorem extend_fold (l s : List ℕ) :
    l.foldl (fun acc n => extend (acc, n)) s.eraseDups = (s ++ l).eraseDups := by
  induction l generalizing s with
  | nil => simp
  | cons n l ih => rw [List.foldl_cons, extend_append, ih, List.append_assoc, List.singleton_append]


private theorem extend_bound (s l : List ℕ) :
    (BitstringEncoding.bitEncode (l.foldl (fun a n => extend (a, n)) s)).length ≤
      (BitstringEncoding.bitEncode s).length + (BitstringEncoding.bitEncode l).length := by
  induction l generalizing s with
  | nil => simp
  | cons n l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    unfold extend
    split <;>
      simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_append,
        Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_cons, List.length_append,
        Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_nil, List.length_nil] <;> omega

/-- Removing duplicate natural numbers in order of first occurrence is raw
polynomial-time by the length-bounded `PolyRaw.foldl` rule. -/
theorem unique : Raw (fun l : List ℕ => l.eraseDups) := by
  have hf := extend_time.foldl Polynomial.X (by
    intro s l
    rw [Polynomial.eval_X, Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_pair,
      List.length_append, BitstringEncoding.length_delimit]
    exact (extend_bound s l).trans (by omega))
  have hp : Raw (fun l : List ℕ => (([] : List ℕ), l)) := .pair .nil .id
  exact (hp.comp hf).congr fun l => extend_fold l []

end RawLists

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
