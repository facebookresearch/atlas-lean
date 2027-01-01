/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Weak ascent sequences that avoid `010`, `120`, `210` and one of `101` and `110`

* `paths_101_eq_110`: there are as many such sequences of every length for `101` as for `110`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

-- The numbers of paths from the states of the sequences that avoid `010`, `120`, `210` and one of
-- `101` and `110`, with `p` usable values between the last two letters and `j` above the largest
-- letter. The Boolean says whether the last letter is smaller than the largest one.
private def fold (F : Flags) : ℕ → Bool → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | n + 1, false, p, j => ∑ i ∈ Finset.range p, fold F n true i j +
      fold F n false (if F.p110 then 0 else p) (j + 1) +
      ∑ k ∈ Finset.range j, fold F n false k (j - k)
  | n + 1, true, p, j => ∑ i ∈ Finset.range (p + 1), fold F n true i (j + 1) +
      (if F.p101 then 0 else fold F n false 0 (j + 1)) +
      ∑ k ∈ Finset.range j, fold F n false k (j - k)

private abbrev Folds (F : Flags) : Prop := F.p000 = false ∧ F.p001 = false ∧ F.p010 = true ∧
  F.p011 = false ∧ F.p012 = false ∧ F.p021 = false ∧ F.p100 = false ∧ F.p102 = false ∧
    F.p120 = true ∧ F.p201 = false ∧ F.p210 = true ∧ F.p101 = !F.p110

private theorem paths_fold {F : Flags} (hF : Folds F) : ∀ n e : ℕ,
    (∀ p j, paths F n (true, replicate e .dead ++ (replicate p (.site false false) ++
      letter true true :: replicate j (.site false true))) = fold F n false p j) ∧
    ∀ p j, paths F n (true, replicate e .dead ++ letter true true ::
      (replicate p (.site false true) ++ letter (!F.p101) true ::
        replicate j (.site false true))) = fold F n true p j
  | 0, _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1, e => by
    have ih := paths_fold hF n
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hF
    have hr (f : ℕ → ℕ) (p : ℕ) :
        ∑ i ∈ Finset.range p, f (p - 1 - i) = ∑ i ∈ Finset.range p, f i :=
      Finset.sum_range_reflect f p
    constructor
    · intro p j
      have e1 (i : ℕ) : upd F true ([] ++ replicate e .dead ++ replicate i (.site false false))
          false false (replicate (p - 1 - i) (.site false false) ++ letter true true ::
            replicate j (.site false true)) =
          (true, replicate e .dead ++ letter true true ::
            (replicate (p - 1 - i) (.site false true) ++ letter (!F.p101) true ::
              replicate j (.site false true))) := by
        simp [upd, anyUsed_run, anyUsed_letter, sweep_deads_append, sweep_run, sweep_run_nil,
          sweep_letter, anyUsed_run_nil, killAbove, killBelow, h1, h3, h4, h6, h7, h9, h10]
      have e2 : upd F true ([] ++ replicate e .dead ++ replicate p (.site false false)) true true
          (replicate j (.site false true)) = (true, replicate e .dead ++
            (replicate (if F.p110 then 0 else p) (.site false false) ++
              letter true true :: replicate (j + 1) (.site false true))) := by
        simp [upd, sweep_deads_append, sweep_run_nil, anyUsed_run_nil, killAbove, killBelow,
          h0, h1, h3, h4, h5, h7, replicate_succ' (n := j)]
      have e3 (k : ℕ) (hk : k ∈ Finset.range j) : upd F true ([] ++ replicate e .dead ++
          replicate p (.site false false) ++ [letter true true] ++ replicate k (.site false true))
            false true (replicate (j - 1 - k) (.site false true) ++ []) =
          (true, replicate (e + 1) .dead ++ (replicate k (.site false false) ++
            letter true true :: replicate (j - k) (.site false true))) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        simp [upd, sweep_deads_append, sweep_run, sweep_letter, sweep_run_nil, anyUsed_run_nil,
          anyUsed_letter, killAbove, killBelow, h2, h3, h4, h5, h7, h8, h10, hj, letter_false,
          replicate_succ' (n := j - 1 - k), replicate_succ' (n := e)]
      have h := sum_kids_run F true false true [] (paths F n) j
        ([] ++ replicate e .dead ++ replicate p (.site false false) ++ [letter true true])
      rw [append_nil] at h
      have s3 := Finset.sum_congr rfl fun k hk =>
        (congrArg (paths F n) (e3 k hk)).trans ((ih _).1 _ _)
      rw [paths_succ, kids_deads_append, sum_kids_run, sum_kids_letter, h, s3, e2, (ih _).1]
      simp only [e1, (ih _).2, hr fun i => fold F n true i j, fold]
      simp
      omega
    · intro p j
      have e1 : upd F true ([] ++ replicate e .dead) true true (replicate p (.site false true) ++
          letter (!F.p101) true :: replicate j (.site false true)) =
          (true, replicate e .dead ++ letter true true :: (replicate p (.site false true) ++
            letter (!F.p101) true :: replicate (j + 1) (.site false true))) := by
        simp [upd, anyUsed_run, anyUsed_letter, sweep_deads, sweep_run, sweep_letter,
          sweep_run_nil, anyUsed_run_nil, killAbove, h0, h1, h3, h4, h6, h7, h9,
          replicate_succ' (n := j)]
      have e2 (i : ℕ) : upd F true ([] ++ replicate e .dead ++ [letter true true] ++
          replicate i (.site false true)) false true (replicate (p - 1 - i) (.site false true) ++
            letter (!F.p101) true :: replicate j (.site false true)) =
          (true, replicate (e + 1) .dead ++ letter true true ::
            (replicate (p - 1 - i) (.site false true) ++ letter (!F.p101) true ::
              replicate (j + 1) (.site false true))) := by
        simp [upd, anyUsed_run, anyUsed_letter, sweep_deads_append, sweep_run, sweep_letter,
          sweep_run_nil, anyUsed_run_nil, killAbove, killBelow, h1, h2, h3, h4, h6, h7, h9, h10,
          letter_false, replicate_succ' (n := j), replicate_succ' (n := e)]
      have e3 (h : F.p101 = false) : upd F true ([] ++ replicate e .dead ++ [letter true true] ++
          replicate p (.site false true)) true true (replicate j (.site false true)) =
          (true, replicate (e + 1) .dead ++ (replicate 0 (.site false false) ++
            letter true true :: replicate (j + 1) (.site false true))) := by
        have h12 : F.p110 = true := by simpa [h] using h11
        simp [upd, sweep_deads_append, sweep_run_nil, sweep_letter, anyUsed_run_nil, killAbove,
          killBelow, h0, h1, h3, h4, h7, h, h12, letter_false, replicate_succ' (n := j),
          replicate_succ' (n := e)]
      have e4 (k : ℕ) (hk : k ∈ Finset.range j) : upd F true ([] ++ replicate e .dead ++
          [letter true true] ++ replicate p (.site false true) ++ [letter (!F.p101) true] ++
            replicate k (.site false true)) false true
              (replicate (j - 1 - k) (.site false true) ++ []) =
          (true, replicate (e + 2) .dead ++ (replicate k (.site false false) ++
            letter true true :: replicate (j - k) (.site false true))) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        simp [upd, sweep_deads_append, sweep_run, sweep_letter, sweep_run_nil, anyUsed_run_nil,
          anyUsed_letter, killAbove, killBelow, h2, h3, h4, h5, h7, h8, h10, hj, letter_false,
          replicate_succ' (n := j - 1 - k), replicate_succ' (n := e + 1),
          replicate_succ' (n := e)]
      have h := sum_kids_run F true false true [] (paths F n) j ([] ++ replicate e .dead ++
        [letter true true] ++ replicate p (.site false true) ++ [letter (!F.p101) true])
      rw [append_nil] at h
      have s4 := Finset.sum_congr rfl fun k hk =>
        (congrArg (paths F n) (e4 k hk)).trans ((ih _).1 _ _)
      rw [paths_succ, kids_deads_append, sum_kids_letter, sum_kids_run, sum_kids_letter, h, s4, e1,
        (ih _).2]
      simp only [e2, (ih _).2, hr fun i => fold F n true i (j + 1), fold, Finset.sum_range_succ]
      cases h12 : F.p101
      · rw [e3 h12, (ih _).1]
        simp
        omega
      · simp
        omega

private theorem paths_start_fold {F : Flags} (hF : Folds F) (n : ℕ) :
    paths F n start = fold F n false 0 1 :=
  (paths_fold hF n 0).1 0 1

-- The pattern `101` can be replaced by `110`.
private theorem fold_congr {F F' : Flags} (h1 : F.p101 = true) (h2 : F.p110 = false)
    (h3 : F'.p101 = false) (h4 : F'.p110 = true) (n p j : ℕ) :
    fold F n false p j = fold F' n false p j := by
  have e1 (n p j : ℕ) : fold F' (n + 1) false p j =
      ∑ i ∈ Finset.range p, fold F' n true i j + fold F' (n + 1) false 0 j := by
    simp [fold, h4]; omega
  have e3 (n p j : ℕ) : fold F' (n + 1) true p j =
      ∑ i ∈ Finset.range (p + 1), fold F' n true i (j + 1) + fold F' n false 0 (j + 1) +
        ∑ k ∈ Finset.range j, fold F' n false k (j - k) := by rw [fold]; simp [h3]
  have e4 (n j : ℕ) : fold F' (n + 1) false 0 j = fold F' n false 0 (j + 1) +
      ∑ k ∈ Finset.range j, fold F' n false k (j - k) := by simp [fold]
  have e2 (n p j : ℕ) (h : ∀ p j, fold F n false p j = fold F' n false p j) :
      fold F (n + 1) false p j + fold F' n false 0 (j + 1) =
        ∑ i ∈ Finset.range p, fold F n true i j + fold F' n false p (j + 1) +
          fold F' (n + 1) false 0 j := by
    simp [fold, h, h2]; omega
  have key (n : ℕ) : (∀ p j, fold F n false p j = fold F' n false p j) ∧
      (∀ p j, fold F (n + 1) false p j = fold F' (n + 1) false p j) ∧
        ∀ p j, fold F' (n + 1) true p j = fold F (n + 1) true p j + fold F' n true p (j + 1) := by
    induction n with
    | zero =>
      refine ⟨fun _ _ => rfl, fun p j => ?_, fun p j => ?_⟩
      · simp [fold]
      · simp [fold, h1, h3]; omega
    | succ n ih =>
      obtain ⟨-, i1, i2⟩ := ih
      refine ⟨i1, fun p j => ?_, fun p j => ?_⟩
      · have h1 := e2 (n + 1) p j i1
        have h2 := e1 (n + 1) p j
        have h3 := e1 n p (j + 1)
        simp only [i2, Finset.sum_add_distrib] at h2
        omega
      · have h2 := e3 (n + 1) p j
        have h4 := e3 n p (j + 1)
        have h5 : fold F (n + 1 + 1) true p j = ∑ i ∈ Finset.range (p + 1),
            fold F (n + 1) true i (j + 1) +
              ∑ k ∈ Finset.range j, fold F' (n + 1) false k (j - k) := by
          rw [fold]; simp [h1, i1]
        have h6 := e4 n (j + 1)
        simp only [i2, Finset.sum_add_distrib] at h2
        omega
  exact (key n).1 p j

public theorem paths_101_eq_110 (n : ℕ) :
    paths (forbid [10, 101, 120, 210]) n start = paths (forbid [10, 110, 120, 210]) n start := by
  rw [paths_start_fold (by decide), paths_start_fold (by decide)]
  exact fold_congr (F' := forbid [10, 110, 120, 210]) rfl rfl rfl rfl n 0 1

end MetaMathlibExt.WeakAscentProfile
