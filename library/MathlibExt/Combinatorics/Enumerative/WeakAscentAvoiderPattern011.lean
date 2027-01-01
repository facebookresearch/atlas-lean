/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderCounter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Weak ascent sequences that avoid `011`, `100` and `201`

* `paths_start_fall`: a recursion with two counters for the numbers of weak ascent sequences that
  avoid `011`, `100`, `201` and possibly some of `101`, `110` and `210`.
* `zerosFall_eq`: if `210` is among the patterns, then a system with one counter gives the numbers.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

@[expose] public section

-- The numbers of paths from the states of the sequences that avoid `011`, `100` and `201`, with `t`
-- usable values below the largest letter and `j` above it.
def fall (F : Flags) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, t, j => ∑ i ∈ Finset.range t, fall F n (if F.p210 then 0 else i) j +
      ∑ k ∈ Finset.range j, fall F n (t + k) (j - k)

-- The same for the words that consist of zeros.
def zerosFall (F : Flags) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, j => zerosFall F n (j + 1) + ∑ k ∈ Finset.range j, fall F n (1 + k) (j - k)

end

private theorem paths_fall {F : Flags} (hF : F.p000 = false ∧ F.p001 = false ∧ F.p010 = false ∧
    F.p011 = true ∧ F.p012 = false ∧ F.p021 = false ∧ F.p100 = true ∧ F.p102 = false ∧
      F.p120 = false ∧ F.p201 = true) :
    ∀ (n : ℕ) (z : Bool) (l : List Sym) (j : ℕ), Unused false l →
      paths F n (true, letter z false :: (l ++ .dead :: replicate j (.site false true))) =
        fall F n (z.toNat + slots l) j
  | 0, _, _, _, _ => rfl
  | n + 1, z, l, j, hl => by
    have ih := paths_fall hF n
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hF
    have hused : anyUsed (.dead :: replicate j (.site false true)) = true := rfl
    have habove (xu bl : Bool) (r : List Sym) : sweep (killAbove F xu bl) true false
        (r ++ .dead :: replicate j (.site false true)) =
          replicate (uses r + 1) .dead ++ replicate j (.site false true) := by
      rw [sweep_wipe (v := true) true _ r false fun u a b c _ hc => by
        simp [killAbove, h9, hc hused], wipe_true, sweep, sweep_run_nil]
      cases xu <;> simp [killAbove, h1, h4, h7, replicate_succ']
    have e1 (hz : z = true) : paths F n (upd F true [] true false
        (l ++ .dead :: replicate j (.site false true))) = fall F n 0 j := by
      have h := ih false (replicate (uses l) .dead) j (unused_deads _ _)
      rw [slots_deads] at h
      rw [upd, topUsable_eq, habove]
      simpa [anyUsed_append, hused, h0, h1, h4, h6, h7, sweep, replicate_succ', anyUsed,
        letter_false] using h
    have e2 (l₁ : List Sym) (u a : Bool) (l₂ : List Sym) (hs : l = l₁ ++ .site u a :: l₂) :
        paths F n (upd F true ([letter z false] ++ l₁) u a
          (l₂ ++ .dead :: replicate j (.site false true))) =
            fall F n (if F.p210 then 0 else z.toNat + slots l₁) j := by
      obtain ⟨rfl, rfl⟩ := hl u a (by simp [hs])
      have hl₁ : Unused false l₁ := fun u a h => hl u a (by simp [hs, h])
      have h := ih (z && !F.p210) (wipe F.p210 false l₁ ++ .dead :: replicate (uses l₂) .dead) j
        ((hl₁.wipe _ _).append fun u a h => by simp at h)
      rw [slots_append, slots_dead, slots_deads, slots_wipe] at h
      have b1 := sweep_wipe (kill := killBelow F false true) (v := F.p210) false [] l₁ true
        fun u a b c h _ => by simp [killBelow, h2, h5, h8]
      rw [append_nil, sweep, append_nil] at b1
      have hs : (z && !F.p210).toNat + (if F.p210 then 0 else slots l₁) =
          if F.p210 then 0 else z.toNat + slots l₁ := by cases F.p210 <;> simp
      simp only [Nat.add_zero, hs] at h
      have h' : anyUsed (l₂ ++ .dead :: replicate j (.site false true)) = true := by
        simp [anyUsed_append, hused]
      rw [upd, topUsable_eq, habove, h', singleton_append, sweep_letter, b1]
      simpa [anyUsed_letter, killBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8, letter_false,
        replicate_succ'] using h
    have e3 (k : ℕ) (hk : k ∈ Finset.range j) : paths F n (upd F true ([letter z false] ++ l ++
        [.dead] ++ replicate k (.site false true)) false true
          (replicate (j - 1 - k) (.site false true) ++ [])) =
        fall F n (z.toNat + slots l + k) (j - k) := by
      have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
      have h := ih z (wipe false false l ++ .dead :: replicate k (.site false false)) (j - k)
        ((hl.wipe _ _).append fun u a h => unused_run false k u a (by simpa using h))
      have hs : slots (wipe false false l ++ .dead :: replicate k (.site false false)) =
          slots l + k := by simp [slots_append, slots_wipe, slots_dead, slots_run]
      have b1 := sweep_wipe (kill := killBelow F false false) (v := false) false
        (.dead :: replicate k (.site false true)) l true fun u a b c _ _ => by
          simp [killBelow, h2, h5, h8]
      rw [hs, ← Nat.add_assoc] at h
      rw [← h, append_nil, upd, topUsable_eq, anyUsed_run_nil, append_assoc [letter z false],
        append_assoc [letter z false], singleton_append, append_assoc l, sweep_letter,
        singleton_append, b1]
      simp [anyUsed_letter, sweep, sweep_run_nil, killBelow, killAbove, h2, h3, h4, h5, h7, h8,
        letter_false, hj, replicate_succ' (n := j - 1 - k)]
    have hsum : ∑ i ∈ Finset.range (z.toNat + slots l), fall F n (if F.p210 then 0 else i) j =
        (if z then fall F n 0 j else 0) +
          ∑ i ∈ Finset.range (slots l), fall F n (if F.p210 then 0 else z.toNat + i) j := by
      cases z
      · simp
      · rw [Bool.toNat_true, Nat.add_comm, Finset.sum_range_succ', Nat.add_comm]
        simp [Nat.add_comm]
    have h := sum_kids_run F true false true [] (paths F n) j ([letter z false] ++ l ++ [.dead])
    rw [append_nil] at h
    rw [paths_succ, sum_kids_letter, nil_append, sum_kids_slots F true _ (paths F n) l
      [letter z false] (fun i => fall F n (if F.p210 then 0 else z.toNat + i) j) e2, kids_dead, h,
      Finset.sum_congr rfl e3, fall, hsum]
    cases z
    · simp
    · simp [e1 rfl]
      omega

public theorem paths_start_fall {F : Flags} (hF : F.p000 = false ∧ F.p001 = false ∧ F.p010 = false ∧
    F.p011 = true ∧ F.p012 = false ∧ F.p021 = false ∧ F.p100 = true ∧ F.p102 = false ∧
      F.p120 = false ∧ F.p201 = true) (n : ℕ) : paths F n start = zerosFall F n 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hF
  have key : ∀ n j : ℕ, paths F n (true, letter true true :: replicate j (.site false true)) =
      zerosFall F n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have e1 : upd F true [] true true (replicate j (.site false true)) =
          (true, letter true true :: replicate (j + 1) (.site false true)) := by
        simp [upd, anyUsed_run_nil, sweep_run_nil, killAbove, h0, h1, h4, h7, anyUsed, sweep,
          replicate_succ' (n := j)]
      have e2 (k : ℕ) (hk : k ∈ Finset.range j) : paths F n (upd F true ([letter true true] ++
          replicate k (.site false true)) false true
            (replicate (j - 1 - k) (.site false true) ++ [])) = fall F n (1 + k) (j - k) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        have h := paths_fall ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ n true
          (replicate k (.site false false)) (j - k) (unused_run false k)
        rw [slots_run] at h
        rw [← Bool.toNat_true, ← h]
        simp [upd, anyUsed_run_nil, anyUsed_letter, sweep_run_nil, sweep_letter, killAbove,
          killBelow, h2, h3, h4, h5, h7, h8, letter_false, hj, replicate_succ' (n := j - 1 - k)]
      have h := sum_kids_run F true false true [] (paths F n) j [letter true true]
      rw [append_nil] at h
      rw [paths_succ, sum_kids_letter, nil_append, h, Finset.sum_congr rfl e2, zerosFall, ← ih, e1]
      simp
  exact key n 1

/-! ### The pattern `210` -/

@[expose] public section

-- If `210` is forbidden, then the number of paths is `α + t * β`, where the state `some false`
-- stands for `α` and `some true` for `β`.
def ruleFall : Option Bool → Rule (Option Bool)
  | none => ⟨1, [some false, some true], [], [some false, some true], [], [some true]⟩
  | some false => ⟨1, [some false], [], [some false], [], [some true]⟩
  | some true => ⟨0, [some false, some true], [], [some true], [], []⟩

end

private theorem sum_fall {f g : ℕ → ℕ} {h : ℕ → ℕ → ℕ} (hh : ∀ t j, h t (j + 1) = f j + t * g j)
    (t i : ℕ) : ∑ k ∈ Finset.range (i + 1), h (t + k) (i + 1 - k) =
      f i + ∑ l ∈ Finset.range i, f l + ∑ l ∈ Finset.range i, (i - l) * g l +
        t * (g i + ∑ l ∈ Finset.range i, g l) := by
  rw [← Finset.sum_flip, Finset.sum_range_succ]
  have h1 : ∀ l ∈ Finset.range i, h (t + (i - l)) (i + 1 - (i - l)) =
      f l + ((i - l) * g l + t * g l) := by
    intro l hl
    have := Finset.mem_range.mp hl
    rw [show i + 1 - (i - l) = l + 1 by omega, hh]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Nat.sub_self, Nat.sub_zero, hh]
  ring

private theorem fall_eq {F : Flags} (hF : F.p210 = true) : ∀ n t i : ℕ, fall F n t (i + 1) =
    cnt ruleFall n (some false) i + t * cnt ruleFall n (some true) i
  | 0, _, _ => by simp [fall, cnt, ruleFall]
  | n + 1, t, i => by
    have ih := fall_eq hF n
    rw [fall, sum_fall ih]
    simp [hF, ih, cnt, ruleFall]
    ring

public theorem zerosFall_eq {F : Flags} (hF : F.p210 = true) : ∀ n i : ℕ,
    zerosFall F n (i + 1) = grow ruleFall none n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [zerosFall, sum_fall (fall_eq hF n), zerosFall_eq hF n]
    simp [grow, cnt, ruleFall]
    ring

end MetaMathlibExt.WeakAscentProfile
