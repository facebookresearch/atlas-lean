/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderCounter
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Weak ascent sequences that avoid `011`, `101`, `102`, `110` and `120`

* `paths_start_102`: a system with one counter gives the numbers of these sequences.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

@[expose] public section

-- The numbers of paths from the states of the sequences that avoid `011`, `101`, `102`, `110` and
-- `120` are sums of numbers with one counter: those for an empty path (state `1`), for the unused
-- values next to a letter of a word that has no new largest letter any more (`2`), for the usable
-- letter `0` and the unused values above it in such a word (`3`), and for the values above the
-- largest letter (`4`). The state `0` stands for the words that consist of zeros.
def rule102 : Fin 5 → Rule (Fin 5)
  | 0 => ⟨1, [3, 4], [], [3, 4], [], []⟩
  | 1 => ⟨1, [], [], [], [], []⟩
  | 2 => ⟨0, [], [], [1, 2, 2], [], []⟩
  | 3 => ⟨1, [3], [], [3, 2], [], []⟩
  | 4 => ⟨0, [1, 2, 4], [], [1, 2, 4], [], []⟩

end

local notation "F₀" => forbid [11, 101, 102, 110, 120]

private theorem cnt_one (n i : ℕ) : cnt rule102 (n + 1) 1 i = 0 := by simp [cnt, rule102]

private theorem cnt_one_eq (n i : ℕ) : cnt rule102 n 1 i = cnt rule102 n 1 0 := by
  cases n <;> simp [cnt, rule102]

private theorem reflect (f : ℕ → ℕ) (i : ℕ) :
    ∑ k ∈ Finset.range i, f (i - 1 - k) = ∑ k ∈ Finset.range i, f k :=
  Finset.sum_range_reflect f i

private theorem paths_low : ∀ (n d i r e : ℕ) (a a' : Bool), paths F₀ n
    (false, replicate (d + 1) .dead ++ (replicate i (.site false a) ++ .dead ::
      (replicate r (.site false a') ++ replicate e .dead))) =
        cnt rule102 n 1 0 + cnt rule102 n 2 i + cnt rule102 n 2 r
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, d, i, r, e, a, a' => by
    have ih := paths_low n
    have e1 (k : ℕ) : upd F₀ false ([] ++ replicate (d + 1) .dead ++ replicate k (.site false a))
        false a (replicate (i - 1 - k) (.site false a) ++ .dead ::
          (replicate r (.site false a') ++ replicate e .dead)) =
        (false, replicate (d + 1) .dead ++ (replicate k (.site false false) ++ .dead ::
          (replicate (i - 1 - k) (.site false true) ++ replicate (e + 1) .dead))) := by
      simp [upd, anyUsed, anyUsed_run, sweep, sweep_deads_append, sweep_run, sweep_run_nil,
        sweep_deads, killAbove, killBelow, letter_false, replicate_succ]
    have e2 (k : ℕ) : upd F₀ false ([] ++ replicate (d + 1) .dead ++ replicate i (.site false a) ++
        [.dead] ++ replicate k (.site false a')) false a'
          (replicate (r - 1 - k) (.site false a') ++ replicate e .dead) =
        (false, replicate (d + 1 + 1) .dead ++ (replicate k (.site false false) ++ .dead ::
          (replicate (r - 1 - k) (.site false true) ++ replicate e .dead))) := by
      simp [upd, anyUsed, anyUsed_run, anyUsed_deads_append, sweep, sweep_deads_append,
        sweep_run, sweep_run_nil, sweep_deads, killAbove, killBelow, letter_false,
        replicate_succ' (n := d + 1)]
    rw [paths_succ, kids_deads_append, sum_kids_run, kids_dead, sum_kids_run, kids_deads]
    simp only [e1, e2, ih, Finset.sum_add_distrib, reflect, cnt_one]
    simp [cnt, rule102, cnt_one_eq n]
    ring

private theorem paths_used : ∀ (n : ℕ),
    (∀ (i r e : ℕ) (a₁ a₂ a₃ : Bool), paths F₀ n (false, .site true a₁ ::
      (replicate i (.site false a₂) ++ .dead ::
        (replicate r (.site false a₃) ++ replicate e .dead))) =
          cnt rule102 n 3 i + cnt rule102 n 2 r) ∧
    ∀ (i e : ℕ) (a₁ a₂ : Bool), paths F₀ n (false, .site true a₁ ::
      (replicate i (.site false a₂) ++ replicate e .dead)) = cnt rule102 n 3 i
  | 0 => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | n + 1 => by
    have ih := paths_used n
    have hlow := paths_low n
    have e0 (kill : Bool → Bool → Bool → Bool) (b : Bool) (hk : ∀ c, kill false true c = true)
        (r e : ℕ) (a : Bool) : sweep kill true b (.dead :: (replicate r (.site false a) ++
          replicate e .dead)) = replicate (e + 1) .dead := by
      simp [sweep, sweep_run, sweep_deads, hk, replicate_succ]
    have e1 (i e : ℕ) (a₁ a₂ : Bool) : upd F₀ false [] true a₁ (replicate i (.site false a₂) ++
        replicate e .dead) = (false, .site true true :: (replicate i (.site false true) ++
          replicate e .dead)) := by
      simp [upd, anyUsed, sweep, sweep_run, sweep_deads, killAbove, letter]
    have e2 (i e k : ℕ) (a₁ a₂ : Bool) : upd F₀ false ([.site true a₁] ++
        replicate k (.site false a₂)) false a₂ (replicate (i - 1 - k) (.site false a₂) ++
          replicate e .dead) =
        (false, .site true false :: (replicate k (.site false false) ++ .dead ::
          (replicate (i - 1 - k) (.site false true) ++ replicate e .dead))) := by
      simp [upd, anyUsed, anyUsed_run_nil, sweep, sweep_run, sweep_run_nil, sweep_deads,
        killAbove, killBelow, letter_false]
    have e3 (i r e : ℕ) (a₁ a₂ a₃ : Bool) : upd F₀ false [] true a₁ (replicate i (.site false a₂) ++
        .dead :: (replicate r (.site false a₃) ++ replicate e .dead)) =
          (false, .site true true :: (replicate i (.site false true) ++
            replicate (e + 1) .dead)) := by
      simp [upd, anyUsed, sweep_run, e0, killAbove, letter]
      simp [sweep]
    have e4 (i r e k : ℕ) (a₁ a₂ a₃ : Bool) : upd F₀ false ([.site true a₁] ++
        replicate k (.site false a₂)) false a₂ (replicate (i - 1 - k) (.site false a₂) ++
          .dead :: (replicate r (.site false a₃) ++ replicate e .dead)) =
        (false, .site true false :: (replicate k (.site false false) ++ .dead ::
          (replicate (i - 1 - k) (.site false true) ++ replicate (e + 1) .dead))) := by
      simp [upd, anyUsed, anyUsed_run, anyUsed_run_nil, sweep, sweep_run, sweep_run_nil,
        sweep_deads, killAbove, killBelow, letter_false, replicate_succ]
    have e5 (i r e k : ℕ) (a₁ a₂ a₃ : Bool) : upd F₀ false ([.site true a₁] ++
        replicate i (.site false a₂) ++ [.dead] ++ replicate k (.site false a₃)) false a₃
          (replicate (r - 1 - k) (.site false a₃) ++ replicate e .dead) =
        (false, replicate (1 + 1) .dead ++ (replicate k (.site false false) ++ .dead ::
          (replicate (r - 1 - k) (.site false true) ++ replicate e .dead))) := by
      simp [upd, anyUsed, anyUsed_run, sweep, sweep_run, sweep_run_nil, sweep_deads, killAbove,
        killBelow, letter_false, replicate_succ]
    constructor
    · intro i r e a₁ a₂ a₃
      rw [paths_succ, kids_site, map_cons, sum_cons, nil_append, sum_kids_run, kids_dead,
        sum_kids_run, kids_deads, e3, ih.2]
      simp only [e4, e5, ih.1, hlow, Finset.sum_add_distrib, reflect]
      simp [cnt, rule102, cnt_one_eq n]
      ring
    · intro i e a₁ a₂
      rw [paths_succ, kids_site, map_cons, sum_cons, nil_append, sum_kids_run, kids_deads, e1, ih.2]
      simp only [e2, ih.1, Finset.sum_add_distrib, reflect]
      simp [cnt, rule102]

private theorem paths_top : ∀ (n d i j : ℕ) (a : Bool),
    paths F₀ n (true, replicate (d + 1) .dead ++ (replicate i (.site false a) ++ .dead ::
      replicate (j + 1) (.site false true))) =
        cnt rule102 n 1 0 + cnt rule102 n 2 i + cnt rule102 n 4 j
  | 0, _, _, _, _ => rfl
  | n + 1, d, i, j, a => by
    have ih := paths_top n
    have hlow := paths_low n
    have e1 (k : ℕ) : upd F₀ true ([] ++ replicate (d + 1) .dead ++ replicate k (.site false a))
        false a (replicate (i - 1 - k) (.site false a) ++ .dead ::
          replicate (j + 1) (.site false true)) =
        (false, replicate (d + 1) .dead ++ (replicate k (.site false false) ++ .dead ::
          (replicate (i - 1 - k) (.site false true) ++ replicate 1 .dead))) := by
      simp [upd, anyUsed, anyUsed_run, sweep, sweep_deads_append, sweep_run, sweep_run_nil,
        killAbove, killBelow, letter_false, replicate_succ]
    have e2 (k : ℕ) : upd F₀ true ([] ++ replicate (d + 1) .dead ++
        replicate i (.site false a) ++ [.dead] ++ replicate k (.site false true)) false true
          (replicate (j + 1 - 1 - k) (.site false true) ++ []) =
        (true, replicate (d + 1 + 1) .dead ++ (replicate k (.site false false) ++ .dead ::
          replicate (j - k + 1) (.site false true))) := by
      simp [upd, anyUsed, anyUsed_run, anyUsed_run_nil, anyUsed_deads_append, sweep,
        sweep_deads_append, sweep_run, sweep_run_nil, killAbove, killBelow, letter_false,
        replicate_succ' (n := d + 1), replicate_succ' (n := j - k)]
    have h := sum_kids_run F₀ true false true [] (paths F₀ n) (j + 1) ([] ++
      replicate (d + 1) .dead ++ replicate i (.site false a) ++ [.dead])
    rw [append_nil] at h
    rw [paths_succ, kids_deads_append, sum_kids_run, kids_dead, h]
    simp only [e1, e2, ih, hlow, Finset.sum_add_distrib, reflect, sum_range_flip, cnt_one]
    simp [cnt, rule102, cnt_one_eq n, Finset.sum_range_succ]
    ring

private theorem paths_mid : ∀ (n i j : ℕ) (a₁ a₂ : Bool), paths F₀ n (true, .site true a₁ ::
    (replicate i (.site false a₂) ++ .dead :: replicate (j + 1) (.site false true))) =
      cnt rule102 n 3 i + cnt rule102 n 4 j
  | 0, _, _, _, _ => rfl
  | n + 1, i, j, a₁, a₂ => by
    have hz := paths_used n
    have ht := paths_top n
    have e0 : upd F₀ true [] true a₁ (replicate i (.site false a₂) ++ .dead ::
        replicate (j + 1) (.site false true)) =
          (false, .site true true :: (replicate i (.site false true) ++ replicate 1 .dead)) := by
      simp [upd, anyUsed, anyUsed_run, sweep, sweep_run, sweep_run_nil, killAbove, letter]
    have e1 (k : ℕ) : upd F₀ true ([.site true a₁] ++ replicate k (.site false a₂)) false a₂
        (replicate (i - 1 - k) (.site false a₂) ++ .dead ::
          replicate (j + 1) (.site false true)) =
        (false, .site true false :: (replicate k (.site false false) ++ .dead ::
          (replicate (i - 1 - k) (.site false true) ++ replicate 1 .dead))) := by
      simp [upd, anyUsed, anyUsed_run, anyUsed_run_nil, sweep, sweep_run, sweep_run_nil,
        killAbove, killBelow, letter_false]
    have e2 (k : ℕ) : upd F₀ true ([.site true a₁] ++ replicate i (.site false a₂) ++ [.dead] ++
        replicate k (.site false true)) false true
          (replicate (j + 1 - 1 - k) (.site false true) ++ []) =
        (true, replicate (1 + 1) .dead ++ (replicate k (.site false false) ++ .dead ::
          replicate (j - k + 1) (.site false true))) := by
      simp [upd, anyUsed, anyUsed_run, anyUsed_run_nil, sweep, sweep_run, sweep_run_nil,
        killAbove, killBelow, letter_false, replicate_succ (n := 1), replicate_succ' (n := j - k)]
    have h := sum_kids_run F₀ true false true [] (paths F₀ n) (j + 1) ([.site true a₁] ++
      replicate i (.site false a₂) ++ [.dead])
    rw [append_nil] at h
    rw [paths_succ, kids_site, map_cons, sum_cons, nil_append, sum_kids_run, kids_dead, h, e0, hz.2]
    simp only [e1, e2, hz.1, ht, Finset.sum_add_distrib, reflect, sum_range_flip]
    simp [cnt, rule102, cnt_one_eq n, Finset.sum_range_succ]
    ring

public theorem paths_start_102 (n : ℕ) :
    paths (forbid [11, 101, 102, 110, 120]) n start = grow rule102 0 n 0 := by
  have key : ∀ n j : ℕ, paths F₀ n (true, .site true true :: replicate (j + 1) (.site false true)) =
      grow rule102 0 n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have hm := paths_mid n
      have e1 : upd F₀ true [] true true (replicate (j + 1) (.site false true)) =
          (true, .site true true :: replicate (j + 1 + 1) (.site false true)) := by
        simp [upd, anyUsed, anyUsed_run_nil, sweep, sweep_run_nil, killAbove, letter,
          replicate_succ' (n := j + 1)]
      have e2 (k : ℕ) : upd F₀ true ([.site true true] ++ replicate k (.site false true)) false true
          (replicate (j + 1 - 1 - k) (.site false true) ++ []) =
          (true, .site true false :: (replicate k (.site false false) ++ .dead ::
            replicate (j - k + 1) (.site false true))) := by
        simp [upd, anyUsed, anyUsed_run_nil, sweep, sweep_run_nil, killAbove, killBelow,
          letter_false, replicate_succ' (n := j - k)]
      have h := sum_kids_run F₀ true false true [] (paths F₀ n) (j + 1) [.site true true]
      rw [append_nil] at h
      rw [paths_succ, kids_site, map_cons, sum_cons, nil_append, h, e1, ih, grow]
      simp only [e2, hm, Finset.sum_add_distrib, sum_range_flip]
      simp [cnt, rule102, Finset.sum_range_succ]
      ring
  exact key n 0

end MetaMathlibExt.WeakAscentProfile
