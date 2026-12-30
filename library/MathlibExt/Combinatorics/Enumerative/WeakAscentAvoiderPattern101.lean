/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun

/-!
# Weak ascent sequences that avoid `011`, `101`, `110` and `201`

* `paths_start_rise`: a recursion with two counters for the numbers of these sequences.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

-- The numbers of paths from the states of the sequences that avoid `011`, `101`, `110` and `201`,
-- with `t` unused values below the largest letter that can still occur and `j` above it. The
-- Boolean says whether the last letter is `0`.
@[expose] public def rise : ℕ → Bool → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | n + 1, a, t, j => rise n true 0 (j + a.toNat) + ∑ i ∈ Finset.range t, rise n false i j +
      ∑ k ∈ Finset.range j, rise n false (t + k) (j - k)

local notation "F₀" => forbid [11, 101, 110, 201]

private theorem paths_rise : ∀ (n : ℕ) (a : Bool) (l : List Sym) (j : ℕ), Unused false l →
    paths F₀ n (true, .site true a :: (l ++ .dead :: replicate j (.site false true))) =
      rise n a (slots l) j
  | 0, _, _, _, _ => rfl
  | n + 1, a, l, j, hl => by
    have ih := paths_rise n
    have hused : anyUsed (.dead :: replicate j (.site false true)) = true := rfl
    have habove (xu bl : Bool) (r : List Sym) : sweep (killAbove F₀ xu bl) true false
        (r ++ .dead :: replicate j (.site false true)) =
          replicate (uses r) .dead ++ .dead :: replicate j (.site false true) := by
      rw [sweep_wipe (v := true) true _ r false fun u a b c _ hc => by
        simp [killAbove, hc hused], wipe_true, sweep, sweep_run_nil]
      cases xu <;> simp [killAbove]
    have e1 : paths F₀ n (upd F₀ true [] true a (l ++ .dead :: replicate j (.site false true))) =
        rise n true 0 (j + a.toNat) := by
      have h := ih true (replicate (uses l) .dead) (j + a.toNat) (unused_deads _ _)
      rw [slots_deads] at h
      rw [← h, upd, topUsable_eq, habove]
      cases a <;> simp [anyUsed, sweep, letter, replicate_succ' (n := j)]
    have e2 (l₁ : List Sym) (u b : Bool) (l₂ : List Sym) (hs : l = l₁ ++ .site u b :: l₂) :
        paths F₀ n (upd F₀ true ([.site true a] ++ l₁) u b
          (l₂ ++ .dead :: replicate j (.site false true))) = rise n false (slots l₁) j := by
      obtain ⟨rfl, rfl⟩ := hl u b (by simp [hs])
      have hl₁ : Unused false l₁ := fun u a h => hl u a (by simp [hs, h])
      have h := ih false (wipe false false l₁ ++ .dead :: replicate (uses l₂) .dead) j
        ((hl₁.wipe _ _).append fun u a h => by simp at h)
      have b1 := sweep_wipe (kill := killBelow F₀ false true) (v := false) false [] l₁ true
        fun u a b c h _ => by simp [killBelow]
      rw [append_nil, sweep, append_nil] at b1
      have hs : slots (wipe false false l₁ ++ .dead :: replicate (uses l₂) .dead) = slots l₁ := by
        simp [slots_append, slots_wipe, slots_dead, slots_deads]
      rw [hs] at h
      have h' : anyUsed (l₂ ++ .dead :: replicate j (.site false true)) = true := by
        simp [anyUsed_append, hused]
      rw [← h, upd, topUsable_eq, habove, h', singleton_append, ← b1, sweep]
      simp [anyUsed, killBelow, letter_false]
    have e3 (k : ℕ) (hk : k ∈ Finset.range j) : paths F₀ n (upd F₀ true ([.site true a] ++ l ++
        [.dead] ++ replicate k (.site false true)) false true
          (replicate (j - 1 - k) (.site false true) ++ [])) =
        rise n false (slots l + k) (j - k) := by
      have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
      have h := ih false (wipe false false l ++ .dead :: replicate k (.site false false)) (j - k)
        ((hl.wipe _ _).append fun u a h => unused_run false k u a (by simpa using h))
      have hs : slots (wipe false false l ++ .dead :: replicate k (.site false false)) =
          slots l + k := by simp [slots_append, slots_wipe, slots_dead, slots_run]
      have b1 := sweep_wipe (kill := killBelow F₀ false false) (v := false) false
        (.dead :: replicate k (.site false true)) l true fun u a b c _ _ => by simp [killBelow]
      rw [sweep, sweep_run_nil, ite_eq_right (by simp [killBelow])] at b1
      rw [hs] at h
      have hL : [Sym.site true a] ++ l ++ [.dead] ++ replicate k (.site false true) =
          .site true a :: (l ++ .dead :: replicate k (.site false true)) := by simp
      rw [← h, append_nil, hL, upd, topUsable_eq, anyUsed_run_nil, ← b1, sweep]
      simp [anyUsed, sweep_run_nil, killBelow, killAbove, letter_false, hj,
        replicate_succ' (n := j - 1 - k)]
    have h := sum_kids_run F₀ true false true [] (paths F₀ n) j ([.site true a] ++ l ++ [.dead])
    rw [append_nil] at h
    rw [paths_succ, kids_site, map_cons, sum_cons, nil_append,
      sum_kids_slots F₀ true _ (paths F₀ n) l [.site true a] (fun i => rise n false i j) e2,
      kids_dead, h, Finset.sum_congr rfl e3, e1, rise]
    simp [Nat.add_assoc]

public theorem paths_start_rise (n : ℕ) :
    paths (forbid [11, 101, 110, 201]) n start = rise n true 0 1 := by
  have key : ∀ n j : ℕ, paths F₀ n (true, .site true true :: replicate j (.site false true)) =
      rise n true 0 j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have e1 : upd F₀ true [] true true (replicate j (.site false true)) =
          (true, .site true true :: replicate (j + 1) (.site false true)) := by
        simp [upd, anyUsed_run_nil, sweep_run_nil, killAbove, anyUsed, sweep, letter,
          replicate_succ' (n := j)]
      have e2 (k : ℕ) (hk : k ∈ Finset.range j) : paths F₀ n (upd F₀ true ([.site true true] ++
          replicate k (.site false true)) false true
            (replicate (j - 1 - k) (.site false true) ++ [])) = rise n false (0 + k) (j - k) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        have h := paths_rise n false (replicate k (.site false false)) (j - k) (unused_run false k)
        rw [slots_run] at h
        rw [Nat.zero_add, ← h]
        simp [upd, anyUsed_run_nil, anyUsed, sweep_run_nil, sweep, killAbove, killBelow,
          letter_false, hj, replicate_succ' (n := j - 1 - k)]
      have h := sum_kids_run F₀ true false true [] (paths F₀ n) j [.site true true]
      rw [append_nil] at h
      rw [paths_succ, kids_site, map_cons, sum_cons, nil_append, h, Finset.sum_congr rfl e2, e1, ih,
        rise]
      simp
  exact key n 1

end MetaMathlibExt.WeakAscentProfile
