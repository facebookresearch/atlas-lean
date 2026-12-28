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
# Weak ascent sequences that avoid `120`, `201` and one of `100` and `110`

* `paths_100_eq_110`: in three sets of patterns, the pattern `100` can be replaced by `110` without
  changing the numbers of avoiding weak ascent sequences.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

-- The numbers of paths from the states of the sequences that avoid `120`, `201` and one of `100`
-- and `110`, with `t` usable values below the last letter and `j` above the largest one. The
-- Boolean says whether the last letter is smaller than the largest one.
private def swap (F : Flags) : ℕ → Bool → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | n + 1, false, t, j => ∑ i ∈ Finset.range t, swap F n true (if F.p210 then 0 else i) j +
      swap F n false (if F.p110 then 0 else t) (j + 1) +
      ∑ k ∈ Finset.range j, swap F n false ((if F.p010 then 0 else 1) + k) (j - k)
  | n + 1, true, t, j => ∑ i ∈ Finset.range t, swap F n true (if F.p210 then 0 else i) j +
      (if F.p110 then swap F n true 0 (j + 1) else 0) +
      (if F.p101 then 0 else swap F n false 0 (j + 1)) +
      ∑ k ∈ Finset.range j, swap F n false ((if F.p101 || F.p010 then 0 else 1) + k) (j - k)

private abbrev Swaps (F : Flags) : Prop := F.p000 = false ∧ F.p001 = false ∧ F.p011 = false ∧
  F.p012 = false ∧ F.p021 = false ∧ F.p102 = false ∧ F.p120 = true ∧ F.p201 = true ∧
    F.p100 = !F.p110

private theorem tidy_new {F : Flags} {u : Bool} (h : F.p010 = true → u = false) (e k : ℕ) :
    Tidy F (replicate e .dead ++ letter u false :: replicate k (.site false false)) := by
  induction e with
  | succ e ih => exact ih
  | zero =>
    have hk (k : ℕ) : Tidy F (replicate k (.site false false)) := by
      induction k with
      | zero => trivial
      | succ k ih => exact ⟨rfl, fun _ => rfl, anyUsed_run_nil _ _, ih⟩
    cases u
    · exact hk k
    · exact ⟨rfl, h, anyUsed_run_nil _ _, hk k⟩

private theorem slots_new (u : Bool) (e k : ℕ) :
    slots (replicate e .dead ++ letter u false :: replicate k (.site false false)) =
      u.toNat + k := by
  rw [slots_append, slots_deads]
  cases u <;> simp [letter, slots_dead, slots_site, slots_run]; omega

-- The symbols below a letter that is smaller than the largest one.
private theorem sweep_low {F : Flags} (hF : Swaps F) {B : List Sym} (hB : Tidy F B) (xu ab : Bool) :
    sweep (killBelow F xu ab) false false B = wipe (F.p110 && xu || F.p210 && ab) false B := by
  have h := sweep_wipe_split (kill := killBelow F xu ab) (v := F.p110 && xu || F.p210 && ab) false
    [] B false fun B₁ u a B₂ b h => by
      subst h
      obtain ⟨-, -, -, h1, h2⟩ := hB.split
      cases h3 : F.p010 <;> simp [killBelow, h2, hF.2.2.2.2.1, h3]
      simp [h1 h3]
  rwa [append_nil, sweep, append_nil] at h

-- The symbols below a letter that is larger than another letter above them.
private theorem sweep_all {F : Flags} (hF : Swaps F) (xu ab : Bool) {R : List Sym}
    (hR : anyUsed R = true) (B : List Sym) :
    sweep (killBelow F xu ab) false false (B ++ R) =
      replicate (uses B) .dead ++ sweep (killBelow F xu ab) false (anyUsed B) R := by
  rw [← wipe_true false]
  exact sweep_wipe false R B false fun u a b c _ hc => by
    simp [killBelow, hF.2.2.2.2.2.2.1, hc hR]

private theorem paths_swap {F : Flags} (hF : Swaps F) : ∀ (n : ℕ) (B : List Sym), Tidy F B →
    (∀ j, paths F n (true, B ++ letter true true :: replicate j (.site false true)) =
      swap F n false (slots B) j) ∧
    ∀ d j, paths F n (true, B ++ letter (!F.p100) true :: (replicate d .dead ++
      letter (!F.p101) true :: replicate j (.site false true))) = swap F n true (slots B) j
  | 0, _, _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | n + 1, B, hB => by
    have ih := paths_swap hF n
    have hlow := fun {B : List Sym} (hB : Tidy F B) xu ab => sweep_low hF hB xu ab
    have hall := fun xu ab {R : List Sym} (hR : anyUsed R = true) B => sweep_all hF xu ab hR B
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hF
    -- a letter below the last one
    have low {B₁ B₂ : List Sym} {u a : Bool} (h : B = B₁ ++ .site u a :: B₂) (d j : ℕ) :
        paths F n (true, wipe (F.p110 && u || F.p210) false B₁ ++ letter (!F.p100) true ::
          (replicate d .dead ++ letter (!F.p101) true :: replicate j (.site false true))) =
            swap F n true (if F.p210 then 0 else slots B₁) j := by
      subst h
      obtain ⟨hB₁, hu, -⟩ := hB.split
      rw [(ih _ (hB₁.wipe _)).2, slots_wipe]
      cases u <;> cases F.p110 <;> cases F.p210 <;> simp_all
    have new (u : Bool) (hu : F.p010 = true → u = false) (e k j : ℕ) : paths F n
        (true, (replicate e .dead ++ letter u false :: replicate k (.site false false)) ++
          letter true true :: replicate j (.site false true)) = swap F n false (u.toNat + k) j := by
      rw [(ih _ (tidy_new hu e k)).1, slots_new]
    have habove (xu bl : Bool) (R B : List Sym) (hR : anyUsed R = true) (b : Bool) :
        sweep (killAbove F xu bl) true b (B ++ R) =
          replicate (uses B) .dead ++ sweep (killAbove F xu bl) true (b || anyUsed B) R := by
      rw [← wipe_true true]
      exact sweep_wipe true R B b fun u a b c _ hc => by simp [killAbove, h7, hc hR]
    constructor
    · intro j
      have e1 (B₁ : List Sym) (u a : Bool) (B₂ : List Sym) (h : B = B₁ ++ .site u a :: B₂) :
          paths F n (upd F true ([] ++ B₁) u a (B₂ ++ letter true true ::
            replicate j (.site false true))) =
              swap F n true (if F.p210 then 0 else slots B₁) j := by
        have ⟨hB₁, _, ha, _⟩ := (h ▸ hB).split
        rw [← low h (uses B₂) j, upd, topUsable_eq, habove _ _ _ _ (anyUsed_letter ..), nil_append,
          hlow hB₁, ha]
        simp [anyUsed_append, anyUsed_letter, sweep_letter, sweep_run_nil, anyUsed_run_nil,
          killAbove, h0, h1, h2, h3, h5]
      have e2 : paths F n (upd F true B true true (replicate j (.site false true))) =
          swap F n false (if F.p110 then 0 else slots B) (j + 1) := by
        rw [← slots_wipe, ← (ih _ (hB.wipe _)).1, upd, topUsable_eq, hlow hB]
        simp [sweep_run_nil, anyUsed_run_nil, killAbove, h0, h1, h2, h3, h5,
          replicate_succ' (n := j)]
      have e3 (k : ℕ) (hk : k ∈ Finset.range j) : paths F n (upd F true (B ++ [letter true true] ++
          replicate k (.site false true)) false true
            (replicate (j - 1 - k) (.site false true) ++ [])) =
          swap F n false ((if F.p010 then 0 else 1) + k) (j - k) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        have h := new (!F.p010) (by simp) (uses B) k (j - k)
        rw [show (!F.p010).toNat = if F.p010 then 0 else 1 by cases F.p010 <;> rfl] at h
        rw [← h, upd, topUsable_eq, append_assoc B, hall _ _ (by simp [anyUsed_letter])]
        simp [sweep_run_nil, anyUsed_run_nil, sweep_letter, killAbove, killBelow, h2, h3, h4, h5,
          h6, hj, replicate_succ' (n := j - 1 - k)]
      have h := sum_kids_run F true false true [] (paths F n) j (B ++ [letter true true])
      rw [append_nil] at h
      rw [paths_succ, sum_kids_slots F true _ (paths F n) B []
        (fun i => swap F n true (if F.p210 then 0 else i) j) e1, nil_append, sum_kids_letter, h, e2,
        Finset.sum_congr rfl e3, swap]
      simp
      omega
    · intro d j
      have hM (d : ℕ) : anyUsed (replicate d .dead ++ letter (!F.p101) true ::
          replicate j (.site false true)) = true := by simp [anyUsed_append, anyUsed_letter]
      have e1 (B₁ : List Sym) (u a : Bool) (B₂ : List Sym) (h : B = B₁ ++ .site u a :: B₂) :
          paths F n (upd F true ([] ++ B₁) u a (B₂ ++ letter (!F.p100) true ::
            (replicate d .dead ++ letter (!F.p101) true :: replicate j (.site false true)))) =
              swap F n true (if F.p210 then 0 else slots B₁) j := by
        have ⟨hB₁, _, ha, _⟩ := (h ▸ hB).split
        rw [← low h (uses B₂ + (d + 1)) j, upd, topUsable_eq, habove _ _ _ _ (anyUsed_letter ..),
          nil_append, hlow hB₁, ha]
        simp [anyUsed_append, anyUsed_letter, sweep_letter, sweep_run_nil, anyUsed_run_nil, hM,
          sweep_deads_append, killAbove, h0, h1, h2, h3, h5, h7, letter_false, replicate_add,
          replicate_succ]
      have e2 (h : F.p110 = true) : paths F n (upd F true B true true (replicate d .dead ++
          letter (!F.p101) true :: replicate j (.site false true))) =
            swap F n true 0 (j + 1) := by
        have h' := (ih _ (hB.wipe true)).2 d (j + 1)
        rw [slots_wipe] at h'
        rw [upd, topUsable_eq, hlow hB, hM]
        simpa [sweep_deads_append, sweep_letter, sweep_run_nil, anyUsed_run_nil, killAbove, h0, h1,
          h2, h3, h5, h8, h, replicate_succ' (n := j)] using h'
      have e3 (h : F.p101 = false) : paths F n (upd F true (B ++ [letter (!F.p100) true] ++
          replicate d .dead) true true (replicate j (.site false true))) =
            swap F n false 0 (j + 1) := by
        have h' := (ih _ (tidy_deads F (uses B + (d + 1)))).1 (j + 1)
        rw [slots_deads] at h'
        rw [upd, topUsable_eq, append_assoc B, hall _ _ (by simp [anyUsed_letter])]
        cases h9 : F.p110 <;>
        simpa [sweep_deads, sweep_letter, sweep_run_nil, anyUsed_run_nil, killAbove, killBelow, h0,
          h1, h2, h3, h5, h8, h9, letter_false, sweep, replicate_succ' (n := j), replicate_add,
          replicate_succ] using h'
      have e4 (k : ℕ) (hk : k ∈ Finset.range j) : paths F n (upd F true (B ++
          [letter (!F.p100) true] ++ replicate d .dead ++ [letter (!F.p101) true] ++
            replicate k (.site false true)) false true
              (replicate (j - 1 - k) (.site false true) ++ [])) =
          swap F n false ((if F.p101 || F.p010 then 0 else 1) + k) (j - k) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        have h := new (!(F.p101 || F.p010)) (fun h => by simp [h]) (uses B + (d + 1)) k (j - k)
        rw [show (!(F.p101 || F.p010)).toNat = if F.p101 || F.p010 then 0 else 1 by
          cases F.p101 <;> cases F.p010 <;> rfl] at h
        rw [← h, upd, topUsable_eq, append_assoc B, append_assoc B, append_assoc B,
          hall _ _ (by simp [anyUsed_letter])]
        simp [sweep_run_nil, anyUsed_run_nil, sweep_letter, sweep_deads_append, anyUsed_letter,
          anyUsed_append, killAbove, killBelow, h2, h3, h4, h5, h6, hj, letter_false,
          replicate_succ' (n := j - 1 - k), replicate_add, replicate_succ]
      have h := sum_kids_run F true false true [] (paths F n) j
        (B ++ [letter (!F.p100) true] ++ replicate d .dead ++ [letter (!F.p101) true])
      rw [append_nil] at h
      rw [paths_succ, sum_kids_slots F true _ (paths F n) B []
        (fun i => swap F n true (if F.p210 then 0 else i) j) e1, nil_append, sum_kids_letter,
        kids_deads_append, sum_kids_letter, h, Finset.sum_congr rfl e4, swap]
      cases h9 : F.p110 <;> cases h10 : F.p101 <;> simp_all <;> omega

private theorem paths_start_swap {F : Flags} (hF : Swaps F) (n : ℕ) :
    paths F n start = swap F n false 0 1 :=
  (paths_swap hF n [] trivial).1 1

-- The pattern `100` can be replaced by `110`.
private theorem swap_congr {F F' : Flags} (h1 : F.p010 = F'.p010) (h2 : F.p101 = F'.p101)
    (h3 : F.p210 = F'.p210) (h4 : F.p110 = false) (h5 : F'.p110 = true) (n t j : ℕ) :
    swap F n false t j = swap F' n false t j := by
  have e1 (n t j : ℕ) : swap F' (n + 1) true t j =
      ∑ i ∈ Finset.range t, swap F' n true (if F'.p210 then 0 else i) j +
        swap F' (n + 1) true 0 j := by simp [swap]; omega
  have e2 (n t j : ℕ) : swap F' (n + 1) false t j =
      ∑ i ∈ Finset.range t, swap F' n true (if F'.p210 then 0 else i) j +
        swap F' (n + 1) false 0 j := by simp [swap, h5]; omega
  have e3 (n t j : ℕ) : swap F (n + 1) true t j =
      ∑ i ∈ Finset.range t, swap F n true (if F'.p210 then 0 else i) j +
        swap F (n + 1) true 0 j := by simp [swap, h3]; omega
  have e4 (n j : ℕ) (h : ∀ t j, swap F n false t j = swap F' n false t j) :
      swap F' (n + 1) true 0 j = swap F' n true 0 (j + 1) + swap F (n + 1) true 0 j := by
    simp [swap, h, h1, h2, h4, h5]; omega
  have e5 (n t j : ℕ) (h : ∀ t j, swap F n false t j = swap F' n false t j) :
      swap F (n + 1) false t j + swap F' n false 0 (j + 1) =
        ∑ i ∈ Finset.range t, swap F n true (if F'.p210 then 0 else i) j +
          swap F' n false t (j + 1) + swap F' (n + 1) false 0 j := by
    simp [swap, h, h1, h3, h4]; omega
  have key (n : ℕ) : (∀ t j, swap F n false t j = swap F' n false t j) ∧
      (∀ t j, swap F (n + 1) false t j = swap F' (n + 1) false t j) ∧
        ∀ t j, swap F' (n + 1) true t j = swap F (n + 1) true t j + swap F' n true t (j + 1) := by
    induction n with
    | zero =>
      refine ⟨fun _ _ => rfl, fun t j => ?_, fun t j => ?_⟩
      · simp [swap]
      · cases h : F'.p101 <;> simp [swap, h2, h4, h5, h] <;> omega
    | succ n ih =>
      obtain ⟨-, i1, i2⟩ := ih
      refine ⟨i1, fun t j => ?_, fun t j => ?_⟩
      · have h1 := e5 (n + 1) t j i1
        have h2 := e2 (n + 1) t j
        have h3 := e2 n t (j + 1)
        simp only [i2, Finset.sum_add_distrib] at h2
        omega
      · have h1 := e1 (n + 1) t j
        have h2 := e3 (n + 1) t j
        have h3 := e1 n t (j + 1)
        have h4 := e4 (n + 1) j i1
        simp only [i2, Finset.sum_add_distrib] at h1
        omega
  exact (key n).1 t j

public theorem paths_100_eq_110 (n : ℕ) :
    paths (forbid [10, 100, 120, 201]) n start = paths (forbid [10, 110, 120, 201]) n start ∧
    paths (forbid [100, 101, 120, 201]) n start = paths (forbid [101, 110, 120, 201]) n start ∧
    paths (forbid [100, 120, 201, 210]) n start =
      paths (forbid [110, 120, 201, 210]) n start := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [paths_start_swap (by decide), paths_start_swap (by decide)] <;>
    refine swap_congr ?_ ?_ ?_ ?_ ?_ n 0 1 <;> rfl

end MetaMathlibExt.WeakAscentProfile
