/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Certificate
meta import MathlibExt.Algebra.SemigroupIdentities.Internal.Certificate
public import MathlibExt.Algebra.SemigroupIdentities.Internal.KnownTables
import Mathlib.Tactic.Eval

/-!
# The case distinction over multiplication tables

The criteria for multiplication tables are put together. For the orders one to four, the table
without known entries is shown to be good, and for order five this is reduced to a list of partial
tables that are treated in separate files.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

-- Whether all entries of the table `c` in the rows and columns `1, …, n` are known.
def fullB (n c : ℕ) : Bool :=
  allN (fun a => allN (fun b => !Nat.beq (look c a b) 0) n) n

-- Whether the tables `a` and `c` are transposes of each other in the rows and columns `1, …, n`.
def oppositeB (n a c : ℕ) : Bool :=
  allN (fun x => allN (fun y => Nat.beq (look a x y) (look c y x)) n) n

-- Whether the table `f` of order `n` passes the test of kind `i` with parameters taken from `a`,
-- `b` and `d`: `permB` for kind `3`, `gatherB` with the flag `true` for kind `4`, `endB` for kind
-- `5` and `cutB` for kind `6`; other kinds always fail.
def criterionB (n i : ℕ) (f : ℕ → ℕ → ℕ) (a b d : ℕ) : Bool :=
  bif Nat.beq i 3 then permB f n
  else bif Nat.beq i 4 then gatherB f n true a b
  else bif Nat.beq i 5 then endB f n a b (fld d 0) (fld d 1) (fld d 2)
  else Nat.beq i 6 && cutB f n (Nat.beq (fld a 2) 1) (fld a 0) (fld a 1) b
    (Nat.land d 16777215) (Nat.shiftRight d 24)

-- Whether the criterion of kind `i` accepts the table `c` of order `n`: kind `21` if `c` is in `F`;
-- all other kinds only if `c` is complete, namely kind `20` if `c` is in `K`, or if `a` is in `K`
-- and is the transpose of `c`, a kind below `10` if `c` passes the test `criterionB` of this kind,
-- and any other kind `i` if the transpose of `c` passes the test of kind `i - 10`.
def critB (n : ℕ) (K F : List ℕ) (i c a b d : ℕ) : Bool :=
  bif Nat.beq i 21 then F.contains c
  else fullB n c &&
    (bif Nat.beq i 20 then K.contains c || K.contains a && oppositeB n a c
    else bif Nat.blt i 10 then criterionB n i (look c) a b d
    else criterionB n (Nat.sub i 10) (fun x y => look c y x) a b d)

section

variable {S : Type} [Semigroup S] {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S}

private theorem Tab.finite (h : Tab f n e) : Finite S := by
  refine Finite.of_surjective (fun i : Fin (n + 1) => e i.val) fun s => ?_
  obtain ⟨i, -, h2, h3⟩ := h.surj s
  exact ⟨⟨i, by omega⟩, h3⟩

private theorem fewLetterBased_of_criterionB (h : Tab f n e) {i a b d : ℕ}
    (hB : criterionB n i f a b d = true) : FewLetterBased S := by
  have := h.finite
  rw [criterionB, Bool.cond_eq_ite] at hB
  split at hB
  · exact (permLaw_of_permB h hB).fewLetterBased
  · rw [Bool.cond_eq_ite] at hB
    split at hB
    · have h1 := localGather_of_gatherB h hB
      rw [eq_self_iff_true] at h1
      exact h1.fewLetterBased
    · rw [Bool.cond_eq_ite] at hB
      split at hB
      · exact (endGather_of_endB h hB).fewLetterBased
      · rw [Bool.and_eq_true_iff] at hB
        exact fewLetterBased_of_cutB h hB.2

private theorem cells_valid (n : ℕ) : ∀ k ∈ cells n, 1 ≤ k.1 ∧ k.1 ≤ n ∧ 1 ≤ k.2 ∧ k.2 ≤ n := by
  intro k hk
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  obtain ⟨m, hm, ⟨j, hj, rfl | rfl⟩ | rfl⟩ := hk
  · exact ⟨by omega, by simp only; omega, by omega, by simp only; omega⟩
  · exact ⟨by omega, by simp only; omega, by omega, by simp only; omega⟩
  · exact ⟨by omega, by simp only; omega, by omega, by simp only; omega⟩

private theorem good_of_critB {K F : List ℕ} (hK : ∀ c ∈ K, TableGood n c)
    (hF : ∀ c ∈ F, Good n (cells n) c) {i c a b d : ℕ} (h : critB n K F i c a b d = true) :
    Good n (cells n) c := by
  rw [critB, Bool.cond_eq_ite] at h
  split at h
  · exact hF c (List.contains_iff_mem.1 h)
  · rw [Bool.and_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := h
    intro S _ f e hf _ hfit
    have hc : Tab (look c) n e := hf.congr fun x y hx hx' hy hy' => by
      refine (hfit x y hx hx' hy hy').resolve_left fun h0 => ?_
      have h3 := allN_iff.1 (allN_iff.1 h1 x hx hx') y hy hy'
      rw [h0] at h3
      exact absurd h3 (by decide)
    rw [Bool.cond_eq_ite] at h2
    split at h2
    · rw [Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h2
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact hK c (List.contains_iff_mem.1 h2) S e hc
      · refine FewLetterBased.of_mulOpposite (hK a (List.contains_iff_mem.1 h2) Sᵐᵒᵖ _
          (hc.op.congr fun x y hx hx' hy hy' => ?_))
        exact Nat.eq_of_beq_eq_true (allN_iff.1 (allN_iff.1 h3 x hx hx') y hy hy')
    · rw [Bool.cond_eq_ite] at h2
      split at h2
      · exact fewLetterBased_of_criterionB hc h2
      · exact FewLetterBased.of_mulOpposite (fewLetterBased_of_criterionB hc.op h2)

end

-- Let `n < 8`, let `TableGood n c` hold for all `c` in `K`, and let `Good n (cells n) c` hold for
-- all `c` in `F`. If the checker accepts the steps `l` for the stack `st` with the criterion
-- `critB n K F`, then `Good n (cells n) c` holds for all `c` in `st`.
theorem good_of_run {n : ℕ} (hn : n < 8) {K F : List ℕ} (hK : ∀ c ∈ K, TableGood n c)
    (hF : ∀ c ∈ F, Good n (cells n) c) {l : List TableStep} {st : List ℕ}
    (h : run n (cells n) (critB n K F) l st = true) : ∀ c ∈ st, Good n (cells n) c :=
  run_sound hn (cells_valid n) (fun _ _ _ _ _ => good_of_critB hK hF) l st h

/-! ### At most four elements -/

private theorem good_one : Good 1 (cells 1) 0 :=
  good_of_run (K := []) (F := []) (l := eval% Certificate.steps 1 [0]) (by omega) (by simp)
    (by simp) (by decide +kernel) 0 (List.mem_singleton_self 0)

private theorem good_two : Good 2 (cells 2) 0 :=
  good_of_run (K := []) (F := []) (l := eval% Certificate.steps 2 [0]) (by omega) (by simp)
    (by simp) (by decide +kernel) 0 (List.mem_singleton_self 0)

private theorem good_three : Good 3 (cells 3) 0 :=
  good_of_run (K := []) (F := []) (l := eval% Certificate.steps 3 [0]) (by omega) (by simp)
    (by simp) (by decide +kernel) 0 (List.mem_singleton_self 0)

private theorem good_four : Good 4 (cells 4) 0 :=
  good_of_run (K := [knownTable₄]) (F := []) (l := eval% Certificate.steps 4 [0]) (by omega)
    (by simpa using tableGood_knownTable₄) (by simp) (by decide +kernel) 0
    (List.mem_singleton_self 0)

-- For `1 ≤ n ≤ 4` the table `0`, which has no known entries, satisfies `Good n (cells n)`.
theorem good_of_le_four {n : ℕ} (h0 : 0 < n) (hn : n ≤ 4) : Good n (cells n) 0 := by
  match n, h0, hn with
  | 1, _, _ => exact good_one
  | 2, _, _ => exact good_two
  | 3, _, _ => exact good_three
  | 4, _, _ => exact good_four

/-! ### Five elements -/

-- Partial tables of order five in `24` batches, computed by `Certificate.batches`.
def frontBatches : List (List ℕ) := eval% Certificate.batches
  [81, 8, 7, 3, 1, 41, 8, 8, 15, 15, 5, 9, 3, 24, 26, 23, 40, 35, 10, 10, 1, 11, 1, 1]

-- If `Good 5 (cells 5) c` holds for all partial tables `c` in `frontBatches`, then it also holds
-- for the table `0`, which has no known entries.
theorem good_five_of_front (h : ∀ b ∈ frontBatches, ∀ c ∈ b, Good 5 (cells 5) c) :
    Good 5 (cells 5) 0 := by
  refine good_of_run (K := []) (F := frontBatches.flatten)
    (l := eval% Certificate.frontSearch.map (·.2)) (by omega) (by simp) (fun c hc => ?_)
    (by decide +kernel) 0 (List.mem_singleton_self 0)
  obtain ⟨b, hb, hc⟩ := List.mem_flatten.1 hc
  exact h b hb c hc

end MathlibExt.Algebra.SemigroupIdentities.Internal
