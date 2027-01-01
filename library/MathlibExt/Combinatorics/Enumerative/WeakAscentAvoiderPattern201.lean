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
# Weak ascent sequences that avoid `201` and one of `100` and `101`

* `paths_100_eq_101`: in three sets of patterns, the pattern `100` can be replaced by `101` without
  changing the numbers of avoiding weak ascent sequences.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

-- The number of paths from a state with `t` usable values below the largest letter and `j` above
-- it, where the next letter below the largest one makes one of these two letters unusable.
private def jump (F : Flags) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, t, j => ∑ i ∈ Finset.range t, jump F n (if F.p210 then 0 else i) j +
      jump F n (if F.p110 then 0 else t) (j + 1) +
      ∑ k ∈ Finset.range j, jump F n (t + (if F.p010 then 0 else 1) + k) (j - k)

private abbrev Jumps (F : Flags) : Prop := F.p000 = false ∧ F.p001 = false ∧ F.p011 = false ∧
  F.p012 = false ∧ F.p021 = false ∧ F.p102 = false ∧ F.p120 = false ∧ F.p201 = true ∧
    F.p100 = !F.p101 ∧ (F.p010 || F.p210) = true

private theorem paths_jump {F : Flags} (hF : Jumps F) : ∀ (n : ℕ) (B : List Sym) (d j : ℕ),
    (∀ u a, .site u a ∈ B → a = false ∧ (F.p010 = true → u = false)) →
    (0 < d → F.p101 = true ∧ (F.p210 = true → F.p110 = true ∨ slots B = 0)) →
      paths F n (true, B ++ letter true true :: (replicate d .dead ++
        replicate j (.site false true))) = jump F n (slots B) j
  | 0, _, _, _, _, _ => rfl
  | n + 1, B, d, j, hB, hd => by
    have ih := paths_jump hF n
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hF
    have hused : anyUsed (letter true true :: (replicate d .dead ++
        replicate j (.site false true))) = true := rfl
    have e1 (B₁ : List Sym) (u a : Bool) (B₂ : List Sym) (hs : B = B₁ ++ .site u a :: B₂) :
        paths F n (upd F true ([] ++ B₁) u a (B₂ ++ letter true true :: (replicate d .dead ++
          replicate j (.site false true)))) = jump F n (if F.p210 then 0 else slots B₁) j := by
      obtain ⟨ha, hu⟩ := hB u a (by simp [hs])
      have hB₁ (u' a' : Bool) (h : .site u' a' ∈ B₁) := hB u' a' (by simp [hs, h])
      have b1 := sweep_wipe (kill := killBelow F u true) (v := F.p210) false [] B₁ false
        fun u' a' b c h _ => by
          have := (hB₁ u' a' h).2
          cases h10 : F.p010 <;> cases h21 : F.p210 <;> simp_all [killBelow]
      have b2 (bl : Bool) := sweep_wipe (kill := killAbove F u bl) (v := true) true
        (letter true true :: (replicate d .dead ++ replicate j (.site false true))) B₂ false
        fun u' a' b c _ hc => by simp [killAbove, h7, hc hused]
      have hm (u' a' : Bool) (h : .site u' a' ∈ wipe F.p210 false B₁) :
          a' = false ∧ (F.p010 = true → u' = false) := by
        obtain ⟨h, b, h'⟩ := mem_wipe h
        exact ⟨h, (hB₁ u' b h').2⟩
      rw [append_nil, sweep, append_nil] at b1
      rw [upd, topUsable_eq, reusable_eq, nil_append, anyUsed_append, hused, Bool.or_true, b1, b2]
      cases h : F.p101
      · obtain rfl : d = 0 := by by_contra hd'; simp_all [Nat.pos_iff_ne_zero]
        have h' := ih (wipe F.p210 false B₁ ++ replicate (uses B₂ + 1) .dead) 0 j
          (fun u' a' h => hm u' a' (by simpa using h)) (by simp)
        rw [slots_append, slots_deads, slots_wipe] at h'
        simpa [ha, h, h8, h0, h1, h2, h3, h5, h7, sweep_letter, sweep_run_nil, killAbove,
          wipe_true, letter_false, anyUsed_run_nil, replicate_succ] using h'
      · have h' := ih (wipe F.p210 false B₁) (uses B₂ + (d + 1)) j hm
          (fun _ => ⟨h, fun hp => Or.inr (by simp [slots_wipe, hp])⟩)
        rw [slots_wipe] at h'
        simpa [ha, h, h8, h0, h1, h2, h3, h5, sweep_letter, sweep_run_nil, sweep_deads_append,
          killAbove, wipe_true, letter_false, anyUsed_run_nil, replicate_succ, replicate_add]
          using h'
    have e2 : paths F n (upd F true B true true (replicate d .dead ++
        replicate j (.site false true))) = jump F n (if F.p110 then 0 else slots B) (j + 1) := by
      have b1 := sweep_wipe (kill := killBelow F true (decide (0 < d)))
        (v := F.p110 || F.p210 && decide (0 < d)) false [] B false fun u a b c h _ => by
          have := (hB u a h).2
          cases h10 : F.p010 <;> simp_all [killBelow]
      rw [append_nil, sweep, append_nil] at b1
      have h' := ih (wipe (F.p110 || F.p210 && decide (0 < d)) false B) d (j + 1)
        (fun u a h => by
          obtain ⟨h, b, h'⟩ := mem_wipe h
          exact ⟨h, (hB u b h').2⟩)
        (fun h => ⟨(hd h).1, fun hp => Or.inr (by simp [slots_wipe, hp, h])⟩)
      have hs : slots (wipe (F.p110 || F.p210 && decide (0 < d)) false B) =
          if F.p110 then 0 else slots B := by
        rw [slots_wipe]
        by_cases h : 0 < d <;> cases h11 : F.p110 <;> cases h21 : F.p210 <;> simp_all
      have hp : (F.p100 && decide (0 < d)) = false := by
        by_cases h : 0 < d
        · simp [h8, (hd h).1]
        · simp [h]
      rw [hs] at h'
      simpa [upd, anyUsed_deads_append, anyUsed_run_nil, b1, h0, h1, h2, h3, h5, hp,
        sweep_deads_append, sweep_run_nil, killAbove, replicate_succ' (n := j)] using h'
    have e3 (k : ℕ) (hk : k ∈ Finset.range j) : paths F n (upd F true (B ++ [letter true true] ++
        replicate d .dead ++ replicate k (.site false true)) false true
          (replicate (j - 1 - k) (.site false true) ++ [])) =
        jump F n (slots B + (if F.p010 then 0 else 1) + k) (j - k) := by
      have b1 := sweep_wipe (kill := killBelow F false false) (v := false) false
        (letter true true :: (replicate d .dead ++ replicate k (.site false true))) B false
          fun u a b c h _ => by
            have := (hB u a h).2
            cases h10 : F.p010 <;> simp_all [killBelow]
      have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
      have h' := ih (wipe false false B ++ letter (!F.p010) false :: (replicate d .dead ++
        replicate k (.site false false))) 0 (j - k) (fun u a h => by
          rcases mem_append.mp h with h | h
          · obtain ⟨h, b, h'⟩ := mem_wipe h
            exact ⟨h, (hB u b h').2⟩
          · cases h10 : F.p010 <;> simp [letter, h10] at h ⊢ <;> grind) (by simp)
      have hs : slots (wipe false false B ++ letter (!F.p010) false :: (replicate d .dead ++
          replicate k (.site false false))) = slots B + (if F.p010 then 0 else 1) + k := by
        rw [slots_append, slots_wipe]
        cases F.p010 <;> simp [letter, slots_dead, slots_site, slots_append, slots_deads, slots_run]
        omega
      rw [hs] at h'
      have b2 := b1
      rw [sweep_letter, sweep_deads_append, sweep_run_nil] at b2
      simpa [upd, anyUsed_run_nil, b2, h2, h3, h5, killBelow, killAbove, h4, h6,
        sweep_run_nil, hj, replicate_succ' (n := j - 1 - k)] using h'
    have h := sum_kids_run F true false true [] (paths F n) j
      (B ++ [letter true true] ++ replicate d .dead)
    rw [append_nil] at h
    rw [paths_succ, sum_kids_slots F true _ (paths F n) B []
      (fun i => jump F n (if F.p210 then 0 else i) j) e1, nil_append, sum_kids_letter,
      kids_deads_append, h, e2, Finset.sum_congr rfl e3, jump]
    simp
    omega

private theorem paths_start_jump {F : Flags} (hF : Jumps F) (n : ℕ) :
    paths F n start = jump F n 0 1 :=
  paths_jump hF n [] 0 1 (by simp) (by simp)

private theorem jump_congr {F F' : Flags} (h1 : F.p010 = F'.p010) (h2 : F.p110 = F'.p110)
    (h3 : F.p210 = F'.p210) : ∀ n t j : ℕ, jump F n t j = jump F' n t j
  | 0, _, _ => rfl
  | n + 1, t, j => by simp only [jump, jump_congr h1 h2 h3 n, h1, h2, h3]

public theorem paths_100_eq_101 (n : ℕ) :
    paths (forbid [10, 100, 110, 201]) n start = paths (forbid [10, 101, 110, 201]) n start ∧
    paths (forbid [10, 100, 201, 210]) n start = paths (forbid [10, 101, 201, 210]) n start ∧
    paths (forbid [100, 110, 201, 210]) n start =
      paths (forbid [101, 110, 201, 210]) n start := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [paths_start_jump (by decide), paths_start_jump (by decide)] <;>
    refine jump_congr ?_ ?_ ?_ n 0 1 <;> rfl

end MetaMathlibExt.WeakAscentProfile
