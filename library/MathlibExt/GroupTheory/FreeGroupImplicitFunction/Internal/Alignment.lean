/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Refinement
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Aligning a cut equation at a twisted solution

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`. In this file
`[x, y]` is `x⁻¹ y⁻¹ x y`.

A solution as in `SmallBase` is twisted. The exponents of the twists are chosen so that long words
have anchors and the heights have a good scale for every list of at most `K` lengths
(`AnchoredScale`). Let `K` be large enough for the lengths of the first solution and for the size of
a cut equation. If the cut equation holds without cancellation at the twisted solution, then it has
a refinement with aligned data, in which each long unknown is cut at its two anchors. Hence there is
one solution at which every cut equation of a finite list that holds without cancellation has a
solution in the coordinate group (`exists_solution_with_coordCut`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open CutNetwork Transport
open FreeGroup hiding map_mul map_one map_inv

variable {r : ℕ}

/-! ### Scales with anchors -/

-- The heights of the words of the solution have a good scale for every list of at most `K` lengths,
-- and words of length at least `T` have anchors at distance at most `S` from their ends.
private def AnchoredScale (K : ℕ) (x : Env r) (p : ℕ → ℕ) (l : ℕ) : Prop :=
  let a := Scales.up p l
  let b := Scales.down p l
  0 < a ∧ 0 < b ∧ (∃ c : ℤ, c * a ≡ 1 [ZMOD a + b]) ∧
  ∀ L : List ℕ, L.length ≤ K → ∃ S T : ℕ, ∃ ε : ℤ,
    K ≤ S ∧ 4 * S ≤ T ∧ (∀ n ∈ L, n ≤ S ∨ T ≤ n) ∧ 1 ≤ ε ∧
    (∀ M ≤ K * K * (S + 2), CutNetwork.Gap a b (2 * ε) M ∧ (M : ℤ) + 1 < a + b) ∧
    Scales.Shared a b K T ε ∧ RawAnchors x p l S T

-- Every solution whose entries do not commute and have little cancellation has twists with this
-- property, for all large `K`.
private theorem exists_anchoredScale {d : FreeGroup (Fin r)} {x : Env r} (hx : SmallBase d x) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∃ (p : ℕ → ℕ) (l : ℕ), AnchoredScale K x p l := by
  let a := 6 * Marking.vol x + 3
  refine ⟨40 * Marking.vol x, fun K hK => ⟨Scales.powers K a, 3 * (K + 3), ?_⟩⟩
  let p := Scales.powers K a
  have hp : p 0 = a := rfl
  have hp' : 0 < p 1 := by
    change 0 < Scales.powers K a (0 + 1)
    rw [Scales.powers_next]
    omega
  obtain ⟨h₁, h₂, h₃, hg⟩ := Scales.good_powers K a
  refine ⟨h₁, h₂, h₃, fun L hL => ?_⟩
  obtain ⟨S, T, ε, hS, hT, hcut, hε, hgap, hshared⟩ := hg L hL
  change K * (p 0 + 1) ≤ S at hS
  have h₄ : K ≤ S := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hS
  have hr : 4 * Marking.radius x (p 0) ≤ S := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hK).trans hS)
    unfold Marking.radius
    calc
      _ ≤ 4 * ((10 * (p 0 + 1)) * Marking.vol x) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  exact ⟨S, T, ε, h₄, hT, hcut, hε, hgap, hshared,
    Marking.raw_anchors_of_powers hx p (by omega) hp' _ (by omega) S T hr hT⟩

/-! ### Positions of the cut points -/

-- The position of the `m`-th cut point of an interval in the reduced word of its entry, counted
-- from the end if the interval describes the inverse.
private def rawPos (x : Env r) (p : ℕ → ℕ) (l : ℕ) (z : Env r) (e : Interval r)
    (m : ℕ) : ℕ :=
  bif e.2.1 then (spelling z (e.2.2.take m)).length
  else (raw x p l e.1).length - (spelling z (e.2.2.take m)).length

private theorem rawPos_zero (x : Env r) (p : ℕ → ℕ) (l : ℕ) (z : Env r)
    (e : Interval r) : rawPos x p l z e 0 = bif e.2.1 then 0 else (raw x p l e.1).length := by
  simp [rawPos, spelling]

variable {x : ℕ → FreeGroup (Fin r)} {p : ℕ → ℕ} {l : ℕ} {z : ℕ → FreeGroup (Fin r)}
  {e : Fin 2 × Bool × Equation r}

private theorem rawPos_full_length
    (he : (face (generic x p l) e.1 e.2.1).toWord = spelling z e.2.2) :
    (spelling z e.2.2).length = (raw x p l e.1).length := by
  rw [← he]
  cases hb : e.2.1 <;> simp [raw, face]

private theorem rawPos_length (he : (face (generic x p l) e.1 e.2.1).toWord = spelling z e.2.2) :
    rawPos x p l z e e.2.2.length = bif e.2.1 then (raw x p l e.1).length else 0 := by
  rw [rawPos, List.take_length, rawPos_full_length he, Nat.sub_self]

private theorem rawPos_le (he : (face (generic x p l) e.1 e.2.1).toWord = spelling z e.2.2)
    (m : ℕ) :
    rawPos x p l z e m ≤ (raw x p l e.1).length := by
  cases hb : e.2.1
  · rw [rawPos, hb, Bool.cond_false]
    exact Nat.sub_le _ _
  rw [rawPos, hb, Bool.cond_true, ← rawPos_full_length he]
  have h := spelling_append z (e.2.2.take m) (e.2.2.drop m)
  rw [List.take_append_drop] at h
  rw [h, List.length_append]
  exact Nat.le_add_right _ _

-- The middle part of a word occurs in it.
private theorem occ_of_append {j : Fin 2} {A B C : List (Fin r × Bool)}
    (h : raw x p l j = A ++ B ++ C) : Occ x p l j A.length B := by
  rw [Occ, h, List.length_append, List.length_append, List.append_assoc, List.drop_left,
    List.take_left]
  exact ⟨Nat.le_add_right _ _, rfl⟩

-- The letters from the `m`-th to the `m'`-th cut point spell the part of the entry between these
-- points, or its inverse.
private theorem occ_rawPos (he : (face (generic x p l) e.1 e.2.1).toWord = spelling z e.2.2)
    {m m' : ℕ} (h : m ≤ m') :
    (e.2.1 = true → rawPos x p l z e m' = rawPos x p l z e m +
        (spelling z ((e.2.2.drop m).take (m' - m))).length ∧
      Occ x p l e.1 (rawPos x p l z e m) (spelling z ((e.2.2.drop m).take (m' - m)))) ∧
    (e.2.1 = false → rawPos x p l z e m = rawPos x p l z e m' +
        (spelling z ((e.2.2.drop m).take (m' - m))).length ∧
      Occ x p l e.1 (rawPos x p l z e m')
        (FreeGroup.invRev (spelling z ((e.2.2.drop m).take (m' - m))))) := by
  let A := spelling z (e.2.2.take m)
  let B := spelling z ((e.2.2.drop m).take (m' - m))
  let C := spelling z (e.2.2.drop m')
  have ht : spelling z (e.2.2.take m') = A ++ B := by
    unfold A B
    rw [← spelling_append, ← List.take_add, Nat.add_sub_of_le h]
  have hfull : spelling z e.2.2 = A ++ B ++ C := by
    rw [← ht, show C = spelling z (e.2.2.drop m') from rfl, ← spelling_append,
      List.take_append_drop]
  rw [rawPos, rawPos, ht, List.length_append]
  rw [hfull, face] at he
  constructor
  · intro hb
    rw [hb, Bool.cond_true] at he ⊢
    exact ⟨rfl, occ_of_append he⟩
  · intro hb
    rw [hb, Bool.cond_false, toWord_inv] at he
    have hr : raw x p l e.1 = invRev C ++ invRev B ++ invRev A := by
      have hr := congrArg invRev he
      rwa [invRev_invRev, invRev_append, invRev_append, ← List.append_assoc] at hr
    have hl : (raw x p l e.1).length = C.length + B.length + A.length := by
      rw [hr, List.length_append, List.length_append, invRev_length, invRev_length, invRev_length]
    rw [hb, Bool.cond_false]
    change (raw x p l e.1).length - A.length = (raw x p l e.1).length - (A.length + B.length) +
      B.length ∧ Occ x p l e.1 ((raw x p l e.1).length - (A.length + B.length)) (invRev B)
    refine ⟨by omega, ?_⟩
    rw [show (raw x p l e.1).length - (A.length + B.length) = (invRev C).length by
      rw [invRev_length]; omega]
    exact occ_of_append hr

-- The value of an occurrence.
private theorem rawPos_value {j : Fin 2} {s t : ℕ} {W : List (Fin r × Bool)}
    (h : Occ x p l j s W) (ht : t = s + W.length) :
    mk W = (mk ((raw x p l j).take s))⁻¹ * mk ((raw x p l j).take t) := by
  rw [← mk_segment _ (by omega : s ≤ t), List.drop_take, ht, Nat.add_sub_cancel_left, h.2]

-- The value of a letter of an interval is the part between its two cut points.
private theorem val_rawPos (hx : Positive (x 0) (x 1))
    (he : (face (generic x p l) e.1 e.2.1).toWord = spelling z e.2.2) {m : ℕ}
    (hm : m < e.2.2.length) :
    value z [e.2.2[m]] = (ptVal x p l (blockPt x p l e.1 (rawPos x p l z e m)))⁻¹ *
      ptVal x p l (blockPt x p l e.1 (rawPos x p l z e (m + 1))) := by
  rw [ptVal_blockPt hx p l e.1 (rawPos_le he _), ptVal_blockPt hx p l e.1 (rawPos_le he _)]
  have hs := occ_rawPos (m' := m + 1) he (Nat.le_succ m)
  rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hm, List.take_succ_cons, List.take_zero,
    spelling_single] at hs
  cases hb : e.2.1 with
  | true =>
    obtain ⟨ht, ho⟩ := hs.1 hb
    simpa only [mk_toWord] using rawPos_value ho ht
  | false =>
    obtain ⟨ht, ho⟩ := hs.2 hb
    have h := rawPos_value (t := rawPos x p l z e m) ho (by rwa [invRev_length])
    rw [← inv_mk, mk_toWord] at h
    rw [← inv_inj, h, mul_inv_rev, inv_inv]

-- The value of an unknown, or its inverse, occurs in an entry.
private theorem occ_of_var {x : Env r} {p : ℕ → ℕ} {l : ℕ} {C : Cuts r}
    {z : Env r} (hz : LiteralCut C (generic x p l) z) {e : Interval r}
    (he : e ∈ C.intervals) {k : ℕ} {b : Bool} (hk : (Sum.inr k, b) ∈ e.2.2) :
    ∃ (j : Fin 2) (s : ℕ), Occ x p l j s (z k).toWord ∨
      Occ x p l j s (FreeGroup.invRev (z k).toWord) := by
  obtain ⟨m, hm, ht⟩ := List.mem_iff_getElem.mp hk
  have hs := occ_rawPos (m' := m + 1) (hz e he) (Nat.le_succ m)
  rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hm, List.take_succ_cons, List.take_zero,
    spelling_single, ht, value_var] at hs
  cases hd : e.2.1 with
  | true =>
    have ho := (hs.1 hd).2
    refine ⟨e.1, rawPos x p l z e m, ?_⟩
    cases b
    · right; simpa using ho
    · exact Or.inl ho
  | false =>
    have ho := (hs.2 hd).2
    refine ⟨e.1, rawPos x p l z e (m + 1), ?_⟩
    cases b
    · left; simpa using ho
    · exact Or.inr ho

/-! ### Places at anchors -/

private theorem cheight_append (a b : ℤ) (u v : List (Fin 2)) :
    cheight a b (u ++ v) = cheight a b u + cheight a b v := by
  simp only [cheight, List.count_append]
  push_cast
  ring

-- If the same long word of `0` and `1` occurs at two places, then the heights of the two places
-- differ by at most `ε`.
private theorem anchor_height {p : ℕ → ℕ} {l K T : ℕ} {ε : ℤ}
    (hS : Scales.Shared (Scales.up p l) (Scales.down p l) K T ε) {j j' : Fin 2} {i i' n : ℕ}
    (hn : i + n ≤ (genLetters p l j).length)
    (hmid : ((genLetters p l j).drop i).take n = ((genLetters p l j').drop i').take n)
    (hT : T ≤ K * (n + 2)) (t t' : ℕ) :
    |ptH p l (Scales.up p l) (Scales.down p l) (j, i, t) -
      ptH p l (Scales.up p l) (Scales.down p l) (j', i', t')| ≤ ε := by
  set w := ((genLetters p l j).drop i).take n with hw
  have hwlen : w.length = n := by
    simp only [w, List.length_take, List.length_drop]
    omega
  have band : ∀ (jj : Fin 2) (ii : ℕ), ((genLetters p l jj).drop ii).take n = w →
      ∀ s ≤ w.length,
        -Scales.up p l ≤ ptH p l (Scales.up p l) (Scales.down p l) (jj, ii, 0) +
            cheight (Scales.up p l) (Scales.down p l) (w.take s) ∧
          ptH p l (Scales.up p l) (Scales.down p l) (jj, ii, 0) +
            cheight (Scales.up p l) (Scales.down p l) (w.take s) ≤ Scales.down p l := by
    intro jj ii hwj s hs
    have he : ptH p l (Scales.up p l) (Scales.down p l) (jj, ii, 0) +
        cheight (Scales.up p l) (Scales.down p l) (w.take s) =
        cheight (Scales.up p l) (Scales.down p l) ((genLetters p l jj).take (ii + s)) := by
      rw [← hwj, List.take_take, min_eq_left (by omega), ptH, ← cheight_append, ← List.take_add]
    rw [he]
    exact (genLetters_height p l).2.2 jj (ii + s)
  have h := hS w _ _ (by rw [hwlen]; exact hT) (band j i rfl) (band j' i' hmid.symm)
  simpa [ptH] using h

-- The same for the places after the word.
private theorem anchor_height_end {p : ℕ → ℕ} {l K T : ℕ} {ε : ℤ}
    (hS : Scales.Shared (Scales.up p l) (Scales.down p l) K T ε) {j j' : Fin 2} {i i' n : ℕ}
    (hn : i + n ≤ (genLetters p l j).length)
    (hmid : ((genLetters p l j).drop i).take n = ((genLetters p l j').drop i').take n)
    (hT : T ≤ K * (n + 2)) (t t' : ℕ) :
    |ptH p l (Scales.up p l) (Scales.down p l) (j, i + n, t) -
      ptH p l (Scales.up p l) (Scales.down p l) (j', i' + n, t')| ≤ ε := by
  have h := anchor_height hS hn hmid hT 0 0
  have e1 : ∀ (jj : Fin 2) (ii : ℕ), ptH p l (Scales.up p l) (Scales.down p l) (jj, ii + n, 0) =
      ptH p l (Scales.up p l) (Scales.down p l) (jj, ii, 0) +
        cheight (Scales.up p l) (Scales.down p l) (((genLetters p l jj).drop ii).take n) := by
    intro jj ii
    simp only [ptH]
    rw [← cheight_append, ← List.take_add]
  have e2 : ∀ (jj : Fin 2) (ii tt : ℕ), ptH p l (Scales.up p l) (Scales.down p l) (jj, ii, tt) =
      ptH p l (Scales.up p l) (Scales.down p l) (jj, ii, 0) := fun _ _ _ => rfl
  rw [e2 j, e2 j', e1, e1, hmid, add_sub_add_right_eq_sub]
  exact h

-- A bound for the length of a block.
private theorem block_le {x : Env r} (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i : ℕ) :
    ((trimSeq 0 (letters x p l j)).getD i []).length ≤ norm (x 0) + norm (x 1) := by
  rcases Nat.lt_or_ge i (letters x p l j).length with h | h
  · rw [trimSeq_getD 0 _ i h, length_trim]
    have hn : norm ((letters x p l j).getD i 1) ≤ norm (x 0) + norm (x 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      simp only [letters, List.getElem_map, baseOf]
      generalize ((genLetters p l j)[i]'(by simpa [letters] using h)) = c
      fin_cases c
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_trimSeq]; exact h)]
    simp

-- A bound for the length of `d` blocks.
private theorem blockStart_le_add {x : Env r} (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i : ℕ) :
    ∀ d, i + d ≤ (genLetters p l j).length →
      blockStart x p l j (i + d) ≤ blockStart x p l j i + d * (norm (x 0) + norm (x 1))
  | 0, _ => by simp
  | d + 1, h => by
    have ih := blockStart_le_add (x := x) p l j i d (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega, blockStart_succ p l j (by omega), add_mul,
      one_mul]
    have := block_le (x := x) p l j (i + d)
    omega

-- The letters between two indices.
private theorem pre_sub (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    (pre p l j i₁)⁻¹ * pre p l j i₂ =
      ((((genLetters p l j).drop i₁).take (i₂ - i₁)).map FreeGroup.of).prod := by
  have e : (genLetters p l j).take i₂ =
      (genLetters p l j).take i₁ ++ ((genLetters p l j).drop i₁).take (i₂ - i₁) := by
    rw [← List.take_add, Nat.add_sub_cancel' h]
  rw [pre, pre, e, List.map_append, List.prod_append, inv_mul_cancel_left]

private theorem canonical_lt {x : Env r} {p : ℕ → ℕ} {l : ℕ} {j : Fin 2} {q i : ℕ}
    (h : Canonical x p l j q i) : i < (genLetters p l j).length := by
  by_contra hc
  push Not at hc
  have := h.2.2.1
  rw [List.getElem?_eq_none hc] at this
  exact absurd this (by simp)

-- The place at a canonical position.
private theorem blockPt_canonical {x : Env r} (hx : Positive (x 0) (x 1)) {p : ℕ → ℕ}
    {l : ℕ} {j : Fin 2} {q i : ℕ} (h : Canonical x p l j q i) :
    blockPt x p l j q = (j, i, joinLen (x 0) (x 0)) := by
  have hlt := canonical_lt h
  obtain ⟨hi0, hprev, hcur, rfl⟩ := h
  have hL : (letters x p l j).length = (genLetters p l j).length := by simp [letters]
  have hJ : jAt 0 (letters x p l j) i = joinLen (x 0) (x 0) := by
    rw [jAt, ite_eq_right (by omega), ite_eq_left (by rw [hL]; exact hlt)]
    have h1 : (letters x p l j).getD (i - 1) 1 = x 0 := by
      simp [letters, List.getD_eq_getElem?_getD, List.getElem?_map, hprev, baseOf]
    have h2 : (letters x p l j).getD i 1 = x 0 := by
      simp [letters, List.getD_eq_getElem?_getD, List.getElem?_map, hcur, baseOf]
    rw [h1, h2]
  simp only [blockPt, blockOf_blockStart hx p l j hlt.le, Nat.sub_self, Nat.add_zero, hJ]

private theorem blockPt_zero {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) : blockPt x p l j 0 = (j, 0, 0) := by
  have h0 := blockOf_blockStart hx p l j (i := 0) (Nat.zero_le _)
  have hb : blockStart x p l j 0 = 0 := by simp [blockStart]
  rw [hb] at h0
  simp [blockPt, h0, hb, jAt]

private theorem blockPt_end {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) :
    blockPt x p l j (raw x p l j).length = (j, (genLetters p l j).length, 0) := by
  have hL : (letters x p l j).length = (genLetters p l j).length := by simp [letters]
  rw [raw_length_eq hx]
  simp only [blockPt, blockOf_blockStart hx p l j le_rfl, Nat.sub_self, Nat.add_zero, jAt, hL,
    lt_irrefl, ite_false]
  split_ifs <;> rfl

-- In a refined interval, the middle part of a long unknown has the same sign as the interval, lies
-- between the other two parts of the unknown, and starts and ends at the canonical positions that
-- the anchors give.
private theorem anchor_of_middle {x : Env r} {p : ℕ → ℕ} {l : ℕ} (isLong σ : ℕ → Bool)
    (z : Env r) (W : ℕ → List (Fin r × Bool)) (q₁ q₂ : ℕ → ℕ) (mid : ℕ → List (Fin 2))
    (hWred : ∀ k, FreeGroup.IsReduced (W k))
    (hq : ∀ k, isLong k = true → q₁ k ≤ q₂ k ∧ q₂ k ≤ (W k).length)
    (hinv : ∀ k, isLong k = true → ∀ j s, ¬ Occ x p l j s (FreeGroup.invRev (W k)))
    (hanch : ∀ k, isLong k = true → ∀ j s, Occ x p l j s (W k) → ∃ i₁ i₂, i₁ ≤ i₂ ∧
      Canonical x p l j (s + q₁ k) i₁ ∧ Canonical x p l j (s + q₂ k) i₂ ∧
      ((genLetters p l j).drop i₁).take (i₂ - i₁) = mid k)
    {e : Interval r}
    (he : (face (generic x p l) e.1 e.2.1).toWord = spelling (pieces isLong z W q₁ q₂) e.2.2)
    {w : Equation r} (hw : e.2.2 = substVars (refine3 isLong σ) w)
    {m k : ℕ} {b : Bool} (hm : e.2.2[m]? = some (Sum.inr (3 * k + 1), b)) :
    isLong k = true ∧ 0 < m ∧ m + 1 < e.2.2.length ∧ b = e.2.1 ∧
      e.2.2[m - 1]? = some (Sum.inr (bif b then 3 * k else 3 * k + 2), b) ∧
      e.2.2[m + 1]? = some (Sum.inr (bif b then 3 * k + 2 else 3 * k), b) ∧
      ∃ i₁ i₂, i₁ ≤ i₂ ∧
        Canonical x p l e.1 (rawPos x p l (pieces isLong z W q₁ q₂) e (bif b then m else m + 1))
          i₁ ∧
        Canonical x p l e.1 (rawPos x p l (pieces isLong z W q₁ q₂) e (bif b then m + 1 else m))
          i₂ ∧
        ((genLetters p l e.1).drop i₁).take (i₂ - i₁) = mid k := by
  rw [hw] at hm
  obtain ⟨hk, A, B, hAB, rfl⟩ := group_of_middle isLong σ w m k b hm
  rw [← hw] at hAB
  obtain ⟨p0, p1, p2⟩ := pieces_toWord isLong z W q₁ q₂ hk (hWred k)
  obtain ⟨hq1, hq2⟩ := hq k hk
  have hg3 : (grp (r := r) k b).length = 3 := by cases b <;> rfl
  have hlen : e.2.2.length = A.length + 3 + B.length := by
    rw [hAB]
    simp only [List.length_append, hg3]
  have hdrop : ∀ t ≤ 3, e.2.2.drop (A.length + t) = (grp k b).drop t ++ B := by
    intro t ht
    rw [hAB, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
      List.nil_append, show A.length + t - A.length = t by omega, List.drop_append_of_le_length
        (by omega)]
  have htake : ∀ t ≤ 3, ∀ u, t + u ≤ 3 →
      (e.2.2.drop (A.length + t)).take u = ((grp k b).drop t).take u := by
    intro t ht u htu
    rw [hdrop t ht, List.take_append_of_le_length (by simp [hg3]; omega)]
  have ht0 : ∀ u ≤ 3, (e.2.2.drop A.length).take u = (grp k b).take u := fun u hu => by
    simpa using htake 0 (by omega) u (by omega)
  have hl0 : ((W k).take (q₁ k)).length = q₁ k := by simp; omega
  have hl1 : (((W k).drop (q₁ k)).take (q₂ k - q₁ k)).length = q₂ k - q₁ k := by simp; omega
  have hspell := spelling_grp isLong z W q₁ q₂ hk (hWred k) hq1 b
  refine ⟨hk, by omega, by omega, ?_⟩
  have hn0 : e.2.2[A.length + 1 - 1]? = (grp k b)[0]? := by
    rw [show A.length + 1 - 1 = A.length by omega, hAB, List.append_assoc,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_append_left (by omega)]
  have hn2 : e.2.2[A.length + 1 + 1]? = (grp k b)[2]? := by
    rw [hAB, List.append_assoc, List.getElem?_append_right (by omega),
      show A.length + 1 + 1 - A.length = 2 by omega, List.getElem?_append_left (by omega)]
  have hocc3 := occ_rawPos he (m := A.length) (m' := A.length + 3) (by omega)
  have hocc1 := occ_rawPos he (m := A.length) (m' := A.length + 1) (by omega)
  have hocc2 := occ_rawPos he (m := A.length) (m' := A.length + 2) (by omega)
  have hoccb1 := occ_rawPos he (m := A.length + 2) (m' := A.length + 3) (by omega)
  have hoccb2 := occ_rawPos he (m := A.length + 1) (m' := A.length + 3) (by omega)
  rw [show A.length + 3 - A.length = 3 by omega, ht0 3 le_rfl, List.take_of_length_le
    (by omega), hspell] at hocc3
  rw [show A.length + 1 - A.length = 1 by omega, ht0 1 (by omega)] at hocc1
  rw [show A.length + 2 - A.length = 2 by omega, ht0 2 (by omega)] at hocc2
  rw [show A.length + 3 - (A.length + 2) = 1 by omega, htake 2 (by omega) 1 (by omega)] at hoccb1
  rw [show A.length + 3 - (A.length + 1) = 2 by omega, htake 1 (by omega) 2 (by omega)] at hoccb2
  cases hdir : e.2.1 <;> cases b
  · -- an inverse interval reading the piece backwards
    obtain ⟨-, hocc⟩ := hocc3.2 hdir
    rw [Bool.cond_false, FreeGroup.invRev_invRev] at hocc
    obtain ⟨i₁, i₂, hle, hc1, hc2, hmid⟩ := hanch k hk e.1 _ hocc
    have e1 : rawPos x p l (pieces isLong z W q₁ q₂) e (A.length + 2) =
        rawPos x p l (pieces isLong z W q₁ q₂) e (A.length + 3) + q₁ k := by
      simpa [grp, spelling, value_var, p0, hl0] using (hoccb1.2 hdir).1
    have e2 : rawPos x p l (pieces isLong z W q₁ q₂) e (A.length + 1) =
        rawPos x p l (pieces isLong z W q₁ q₂) e (A.length + 3) + (q₂ k - q₁ k + q₁ k) := by
      simpa [grp, spelling, value_var, p0, p1, hl0, hl1] using (hoccb2.2 hdir).1
    refine ⟨rfl, by rw [hn0]; rfl, by rw [hn2]; rfl, i₁, i₂, hle, ?_, ?_, hmid⟩
    · rw [Bool.cond_false, show A.length + 1 + 1 = A.length + 2 by omega, e1]
      exact hc1
    · rw [Bool.cond_false, e2, show q₂ k - q₁ k + q₁ k = q₂ k by omega]
      exact hc2
  · -- an inverse interval reading the piece forwards: impossible
    obtain ⟨-, hocc⟩ := hocc3.2 hdir
    rw [Bool.cond_true] at hocc
    exact absurd hocc (hinv k hk _ _)
  · -- a direct interval reading the piece backwards: impossible
    obtain ⟨-, hocc⟩ := hocc3.1 hdir
    rw [Bool.cond_false] at hocc
    exact absurd hocc (hinv k hk _ _)
  · -- a direct interval reading the piece forwards
    obtain ⟨-, hocc⟩ := hocc3.1 hdir
    rw [Bool.cond_true] at hocc
    obtain ⟨i₁, i₂, hle, hc1, hc2, hmid⟩ := hanch k hk e.1 _ hocc
    have e1 : rawPos x p l (pieces isLong z W q₁ q₂) e (A.length + 1) =
        rawPos x p l (pieces isLong z W q₁ q₂) e A.length + q₁ k := by
      simpa [grp, spelling, value_var, p0, hl0] using (hocc1.1 hdir).1
    have e2 : rawPos x p l (pieces isLong z W q₁ q₂) e (A.length + 2) =
        rawPos x p l (pieces isLong z W q₁ q₂) e A.length + (q₁ k + (q₂ k - q₁ k)) := by
      simpa [grp, spelling, value_var, p0, p1, hl0, hl1] using (hocc2.1 hdir).1
    refine ⟨rfl, by rw [hn0]; rfl, by rw [hn2]; rfl, i₁, i₂, hle, ?_, ?_, hmid⟩
    · rw [Bool.cond_true, e1]
      exact hc1
    · rw [Bool.cond_true, show A.length + 1 + 1 = A.length + 2 by omega, e2,
        show q₁ k + (q₂ k - q₁ k) = q₂ k by omega]
      exact hc2

/-! ### Vertices of the cut points -/

-- The residual inside a factor `x 0`.
private theorem ptRes_of_zero (x : Env r) {p : ℕ → ℕ} {l : ℕ} {j : Fin 2} {i : ℕ}
    (t : ℕ) (h : (genLetters p l j)[i]? = some 0) :
    ptRes x p l (j, i, t) = FreeGroup.mk ((x 0).toWord.take t) := by
  simp [ptRes, List.getD_eq_getElem?_getD, List.getElem?_map, h, baseOf]

-- The whole words have heights of absolute value `1`.
private theorem abs_height_end (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) :
    |cheight (Scales.up p l) (Scales.down p l) (genLetters p l j)| = 1 := by
  have h := genLetters_height p l
  match j with
  | 0 =>
    have h1 : cheight (Scales.up p l) (Scales.down p l) (genLetters p l 0) = 1 := h.1
    rw [h1]
    decide
  | 1 =>
    have h1 : cheight (Scales.up p l) (Scales.down p l) (genLetters p l 1) = -1 := h.2.1
    rw [h1]
    decide

-- The two cut points of a letter are at most as many blocks apart as its value has letters.
private theorem span_le {x : Env r} (hx : Positive (x 0) (x 1)) {p : ℕ → ℕ} {l : ℕ}
    {e : Interval r} {z : Env r}
    (he : (face (generic x p l) e.1 e.2.1).toWord = spelling z e.2.2) {m : ℕ}
    (hm : m < e.2.2.length) :
    max (blockPt x p l e.1 (rawPos x p l z e m)).2.1
        (blockPt x p l e.1 (rawPos x p l z e (m + 1))).2.1 -
      min (blockPt x p l e.1 (rawPos x p l z e m)).2.1
        (blockPt x p l e.1 (rawPos x p l z e (m + 1))).2.1 ≤ norm (value z [e.2.2[m]]) := by
  have hocc := occ_rawPos he (m := m) (m' := m + 1) (by omega)
  have h1 : (e.2.2.drop m).take (m + 1 - m) = [e.2.2[m]] := by
    rw [Nat.add_sub_cancel_left]
    rw [List.drop_eq_getElem_cons hm]
    rfl
  rw [h1] at hocc
  have hlen : (spelling z [e.2.2[m]]).length = norm (value z [e.2.2[m]]) := by
    simp [spelling, norm]
  have key : ∀ q q', q ≤ q' → q' = q + norm (value z [e.2.2[m]]) →
      max (blockOf x p l e.1 q) (blockOf x p l e.1 q') -
        min (blockOf x p l e.1 q) (blockOf x p l e.1 q') ≤ norm (value z [e.2.2[m]]) := by
    intro q q' hqq' hq'
    have h1 := blockOf_span hx p l e.1 hqq'
    have h2 := blockOf_mono x p l e.1 hqq'
    rw [max_eq_right h2, min_eq_left h2]
    omega
  simp only [blockPt]
  cases hdir : e.2.1
  · obtain ⟨h, -⟩ := hocc.2 hdir
    rw [hlen] at h
    rw [max_comm, min_comm]
    exact key _ _ (by omega) h
  · obtain ⟨h, -⟩ := hocc.1 hdir
    rw [hlen] at h
    exact key _ _ (by omega) h

private theorem length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (g : α → ℕ)
    (h : ∀ a ∈ L, (f a).length ≤ g a) : (L.flatMap f).length ≤ (L.map g).sum := by
  rw [List.length_flatMap]
  exact List.sum_le_sum h

-- The vertex at the first or the last end of a letter, if the letter is a long unknown.
private def atEnd (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) (first : Bool)
    (t : (Fin r ⊕ ℕ) × Bool) : Option Pt :=
  Sum.elim (fun _ => none)
    (fun k => if longR k then some (bif (t.2 == first) then startPt k else stopPt k) else none) t.1

-- The vertex of the `m`-th cut point: the root at both ends of the interval, the vertex of a long
-- unknown next to it, and a vertex of its own otherwise.
private def cutVertex (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) (e : Interval r) (m : ℕ) :
    Pt ⊕ (Interval r × ℕ) :=
  if m = 0 ∨ m = e.2.2.length then Sum.inl (0, 0, 0)
  else (((e.2.2[m]?).bind (atEnd longR startPt stopPt true)).orElse
    fun _ => (e.2.2[m - 1]?).bind (atEnd longR startPt stopPt false)).elim (Sum.inr (e, m))
      Sum.inl

-- The vertices that the short letters need: the root, the cut points, and the places inside the
-- short letters.
private def suppList (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) (pt : Interval r → ℕ → Pt)
    (C : Cuts r) : List (Pt ⊕ (Interval r × ℕ)) :=
  Sum.inl (0, 0, 0) :: C.intervals.flatMap fun e =>
    (List.range (e.2.2.length + 1)).map (cutVertex longR startPt stopPt e) ++
    (List.range e.2.2.length).flatMap fun m =>
      if (e.2.2[m]?).map (isLongAtom longR) = some true then [] else
        (List.range (max (pt e m).2.1 (pt e (m + 1)).2.1 - min (pt e m).2.1 (pt e (m + 1)).2.1)).map
          fun t => Sum.inl (e.1, min (pt e m).2.1 (pt e (m + 1)).2.1 + t + 1, 0)

private theorem atEnd_of_short (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) (first : Bool)
    {t : (Fin r ⊕ ℕ) × Bool} (h : isLongAtom longR t = false) :
    atEnd longR startPt stopPt first t = none := by
  obtain ⟨c | k, b⟩ := t
  · rfl
  · simp only [isLongAtom] at h
    simp [atEnd, h]

private theorem atEnd_long (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) (first : Bool) {k : ℕ}
    {b : Bool} (hk : longR k = true) :
    atEnd (r := r) longR startPt stopPt first (Sum.inr k, b) =
      some (bif (b == first) then startPt k else stopPt k) := by
  simp [atEnd, hk]

private theorem long_atom {longR : ℕ → Bool} {t : (Fin r ⊕ ℕ) × Bool}
    (h : isLongAtom longR t = true) : ∃ k b, t = (Sum.inr k, b) ∧ longR k = true := by
  obtain ⟨c | k, b⟩ := t
  · simp [isLongAtom] at h
  · exact ⟨k, b, rfl, h⟩

private theorem cutVertex_first (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) {e : Interval r}
    {m k : ℕ} {b : Bool} (hm0 : m ≠ 0) (hmn : m ≠ e.2.2.length)
    (h : e.2.2[m]? = some (Sum.inr k, b)) (hk : longR k = true) :
    cutVertex longR startPt stopPt e m = Sum.inl (bif b then startPt k else stopPt k) := by
  have hne : ¬ (m = 0 ∨ m = e.2.2.length) := by omega
  simp only [cutVertex, ite_eq_right hne, h, Option.bind_some,
    atEnd_long longR startPt stopPt true hk, Option.orElse_some, Option.elim_some]
  cases b <;> rfl

private theorem cutVertex_second (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) {e : Interval r}
    {m k : ℕ} {b : Bool} {t : (Fin r ⊕ ℕ) × Bool} (hm0 : m ≠ 0) (hmn : m ≠ e.2.2.length)
    (ht : e.2.2[m]? = some t) (hts : isLongAtom longR t = false)
    (h : e.2.2[m - 1]? = some (Sum.inr k, b)) (hk : longR k = true) :
    cutVertex longR startPt stopPt e m = Sum.inl (bif b then stopPt k else startPt k) := by
  have hne : ¬ (m = 0 ∨ m = e.2.2.length) := by omega
  simp only [cutVertex, ite_eq_right hne, ht, h, Option.bind_some,
    atEnd_of_short longR startPt stopPt true hts, Option.orElse_none,
    atEnd_long longR startPt stopPt false hk, Option.elim_some]
  cases b <;> rfl

private theorem cutVertex_own (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt) {e : Interval r}
    {m : ℕ} {t t' : (Fin r ⊕ ℕ) × Bool} (hm0 : m ≠ 0) (hmn : m ≠ e.2.2.length)
    (ht : e.2.2[m]? = some t) (hts : isLongAtom longR t = false)
    (ht' : e.2.2[m - 1]? = some t') (hts' : isLongAtom longR t' = false) :
    cutVertex longR startPt stopPt e m = Sum.inr (e, m) := by
  have hne : ¬ (m = 0 ∨ m = e.2.2.length) := by omega
  simp only [cutVertex, ite_eq_right hne, ht, ht', Option.bind_some,
    atEnd_of_short longR startPt stopPt _ hts, atEnd_of_short longR startPt stopPt _ hts',
    Option.orElse_none, Option.elim_none]

-- The places at the anchors of an occurrence have the residuals of the places at the anchors of a
-- fixed occurrence, and nearly the same heights.
private theorem anchor_close {x : Env r} (hx : Positive (x 0) (x 1)) {p : ℕ → ℕ}
    {l K T : ℕ} {ε : ℤ} (hS : Scales.Shared (Scales.up p l) (Scales.down p l) K T ε)
    {mid : List (Fin 2)} {j₀ : Fin 2} {i₀ : ℕ} (h0 : (genLetters p l j₀)[i₀]? = some 0)
    (h0' : (genLetters p l j₀)[i₀ + mid.length]? = some 0)
    (hm0 : ((genLetters p l j₀).drop i₀).take mid.length = mid)
    (hT : T ≤ K * (mid.length + 2)) {j : Fin 2} {q₁ q₂ i₁ i₂ : ℕ} (hle : i₁ ≤ i₂)
    (hc1 : Canonical x p l j q₁ i₁) (hc2 : Canonical x p l j q₂ i₂)
    (hmid : ((genLetters p l j).drop i₁).take (i₂ - i₁) = mid) :
    (ptRes x p l (j₀, i₀, joinLen (x 0) (x 0)) = ptRes x p l (blockPt x p l j q₁) ∧
      |ptH p l (Scales.up p l) (Scales.down p l) (j₀, i₀, joinLen (x 0) (x 0)) -
        ptH p l (Scales.up p l) (Scales.down p l) (blockPt x p l j q₁)| ≤ ε) ∧
    (ptRes x p l (j₀, i₀ + mid.length, joinLen (x 0) (x 0)) = ptRes x p l (blockPt x p l j q₂) ∧
      |ptH p l (Scales.up p l) (Scales.down p l) (j₀, i₀ + mid.length, joinLen (x 0) (x 0)) -
        ptH p l (Scales.up p l) (Scales.down p l) (blockPt x p l j q₂)| ≤ ε) := by
  rw [blockPt_canonical hx hc1, blockPt_canonical hx hc2]
  have hlt2 := canonical_lt hc2
  have hlen : mid.length = i₂ - i₁ := by
    rw [← hmid]
    simp only [List.length_take, List.length_drop]
    omega
  have hn0 : i₀ + mid.length ≤ (genLetters p l j₀).length := by
    by_contra hc
    push Not at hc
    rw [List.getElem?_eq_none (by omega)] at h0'
    exact absurd h0' (by simp)
  have hmid' : ((genLetters p l j₀).drop i₀).take mid.length =
      ((genLetters p l j).drop i₁).take mid.length := by
    rw [hm0, hlen, hmid]
  refine ⟨⟨?_, anchor_height hS hn0 hmid' hT _ _⟩, ⟨?_, ?_⟩⟩
  · rw [ptRes_of_zero x _ h0, ptRes_of_zero x _ hc1.2.2.1]
  · rw [ptRes_of_zero x _ h0', ptRes_of_zero x _ hc2.2.2.1]
  · have := anchor_height_end hS hn0 hmid' hT (joinLen (x 0) (x 0)) (joinLen (x 0) (x 0))
    rwa [show i₁ + mid.length = i₂ by omega] at this

-- Let a cut equation hold without cancellation at a twist of a `Positive` pair, and let the scale
-- be good and large enough for its vertices. The cut equation has aligned data if its short letters
-- have values of length at most `S`, and every occurrence of a long unknown has the direction of
-- its interval, lies between two short letters, and starts and ends at canonical positions that
-- match those of a fixed occurrence, with the same long word of `0` and `1` between them.
private theorem aligned_data_of {x : Env r} (hx : Positive (x 0) (x 1)) {p : ℕ → ℕ}
    {l K S T : ℕ} {ε : ℤ} (C' : Cuts r) (z' : Env r)
    (hz' : LiteralCut C' (generic x p l) z') (longR : ℕ → Bool) (startPt stopPt : ℕ → Pt)
    (mid : ℕ → List (Fin 2)) (ha : 0 < Scales.up p l) (hb : 0 < Scales.down p l) {c : ℤ}
    (hc : c * Scales.up p l ≡ 1 [ZMOD Scales.up p l + Scales.down p l]) (hε : 1 ≤ ε)
    (hgap : ∀ M ≤ K * K * (S + 2), CutNetwork.Gap (Scales.up p l) (Scales.down p l)
      (2 * ε) M ∧ (M : ℤ) + 1 < Scales.up p l + Scales.down p l)
    (hS : Scales.Shared (Scales.up p l) (Scales.down p l) K T ε)
    (hcard : 1 + (C'.intervals.map fun e => (e.2.2.length + 1) * (S + 1)).sum ≤ K * K * (S + 2))
    (hshort : ∀ e ∈ C'.intervals, ∀ t ∈ e.2.2, isLongAtom longR t = false →
      norm (value z' [t]) ≤ S)
    (href : ∀ k, longR k = true → ∃ (j₀ : Fin 2) (i₀ : ℕ), (genLetters p l j₀)[i₀]? = some 0 ∧
      (genLetters p l j₀)[i₀ + (mid k).length]? = some 0 ∧
      ((genLetters p l j₀).drop i₀).take (mid k).length = mid k ∧
      T ≤ K * ((mid k).length + 2) ∧ startPt k = (j₀, i₀, joinLen (x 0) (x 0)) ∧
      stopPt k = (j₀, i₀ + (mid k).length, joinLen (x 0) (x 0)))
    (hlongAt : ∀ e ∈ C'.intervals, ∀ m k b, e.2.2[m]? = some (Sum.inr k, b) → longR k = true →
      0 < m ∧ m + 1 < e.2.2.length ∧ b = e.2.1 ∧
      (∀ t, e.2.2[m - 1]? = some t → isLongAtom longR t = false) ∧
      (∀ t, e.2.2[m + 1]? = some t → isLongAtom longR t = false) ∧
      ∃ i₁ i₂, i₁ ≤ i₂ ∧ Canonical x p l e.1 (rawPos x p l z' e (bif b then m else m + 1)) i₁ ∧
        Canonical x p l e.1 (rawPos x p l z' e (bif b then m + 1 else m)) i₂ ∧
        ((genLetters p l e.1).drop i₁).take (i₂ - i₁) = mid k) :
    AlignedData x p l C' z' := by
  classical
  let pt : Interval r → ℕ → Pt := fun e m => blockPt x p l e.1 (rawPos x p l z' e m)
  let posOf : Pt ⊕ (Interval r × ℕ) → Pt := Sum.elim id fun em => pt em.1 em.2
  let L := suppList longR startPt stopPt pt C'
  have hLlen : L.length ≤ 1 + (C'.intervals.map fun e => (e.2.2.length + 1) * (S + 1)).sum := by
    simp only [L, suppList, List.length_cons]
    rw [Nat.add_comm]
    refine Nat.add_le_add_left (length_flatMap_le _ _ _ fun e he => ?_) 1
    simp only [List.length_append, List.length_map, List.length_range]
    refine le_trans (Nat.add_le_add_left (length_flatMap_le _ _ (fun _ => S) fun m hm => ?_) _) ?_
    · have hm' : m < e.2.2.length := List.mem_range.1 hm
      split_ifs with hl
      · simp
      · rw [List.length_map, List.length_range]
        have hs := hshort e he e.2.2[m] (List.getElem_mem hm') (by
          simpa [List.getElem?_eq_getElem hm'] using hl)
        exact (span_le hx (hz' e he) hm').trans hs
    · simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
      have e1 : (e.2.2.length + 1) * (S + 1) = e.2.2.length * S + e.2.2.length + S + 1 := by
        ring
      omega
  have hcardL : L.toFinset.card ≤ K * K * (S + 2) :=
    (List.toFinset_card_le L).trans (hLlen.trans hcard)
  obtain ⟨hgap', hlt⟩ := hgap _ hcardL
  have hband : ∀ π : Pt, -Scales.up p l ≤ ptH p l (Scales.up p l) (Scales.down p l) π ∧
      ptH p l (Scales.up p l) (Scales.down p l) π ≤ Scales.down p l := fun π =>
    (genLetters_height p l).2.2 π.1 π.2.1
  have hmemL : ∀ e ∈ C'.intervals, ∀ v ∈ (List.range (e.2.2.length + 1)).map
      (cutVertex longR startPt stopPt e) ++ (List.range e.2.2.length).flatMap (fun m =>
      if (e.2.2[m]?).map (isLongAtom longR) = some true then [] else
        (List.range (max (pt e m).2.1 (pt e (m + 1)).2.1 - min (pt e m).2.1 (pt e (m + 1)).2.1)).map
          fun t => Sum.inl (e.1, min (pt e m).2.1 (pt e (m + 1)).2.1 + t + 1, 0)),
      v ∈ L.toFinset := by
    intro e he v hv
    rw [List.mem_toFinset]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, he, hv⟩)
  refine ⟨Pt ⊕ (Interval r × ℕ), posOf, Sum.inl, pt, cutVertex longR startPt stopPt,
    Sum.inl (0, 0, 0), longR, fun k => Sum.inl (startPt k), fun k => Sum.inl (stopPt k),
    fun k => ((mid k).map FreeGroup.of).prod, L.toFinset, Scales.up p l, Scales.down p l, c, ε,
    ha, hb, hc, hlt, by omega, hgap', by simp [L, suppList], fun v _ => hband _,
    fun π => rfl, rfl, fun e he => ?_⟩
  have he' := hz' e he
  have hends : ∀ m, (m = 0 ∨ m = e.2.2.length) → ∃ i, pt e m = (e.1, i, 0) ∧
      |ptH p l (Scales.up p l) (Scales.down p l) (e.1, i, 0)| ≤ 1 := by
    intro m hm
    have h0 : ∀ q, q = 0 ∨ q = (raw x p l e.1).length → ∃ i, blockPt x p l e.1 q = (e.1, i, 0) ∧
        |ptH p l (Scales.up p l) (Scales.down p l) (e.1, i, 0)| ≤ 1 := by
      rintro q (rfl | rfl)
      · exact ⟨0, blockPt_zero hx p l e.1, by simp [ptH, cheight]⟩
      · refine ⟨_, blockPt_end hx p l e.1, ?_⟩
        simp only [ptH, List.take_length]
        rw [abs_height_end]
    rcases hm with rfl | rfl
    · apply h0
      rw [rawPos_zero]
      cases e.2.1 <;> simp
    · apply h0
      rw [rawPos_length he']
      cases e.2.1 <;> simp
  have hcut : ∀ m ≤ e.2.2.length,
      ptRes x p l (posOf (cutVertex longR startPt stopPt e m)) = ptRes x p l (pt e m) ∧
      |ptH p l (Scales.up p l) (Scales.down p l) (posOf (cutVertex longR startPt stopPt e m)) -
        ptH p l (Scales.up p l) (Scales.down p l) (pt e m)| ≤ ε := by
    intro m hm
    by_cases hend : m = 0 ∨ m = e.2.2.length
    · rw [show cutVertex longR startPt stopPt e m = Sum.inl (0, 0, 0) by
        simp only [cutVertex, ite_eq_left hend]]
      obtain ⟨i, hi, hh⟩ := hends m hend
      rw [hi]
      refine ⟨by simp [ptRes, posOf], ?_⟩
      have h00 : ptH p l (Scales.up p l) (Scales.down p l) ((0 : Fin 2), 0, 0) = 0 := by
        simp [ptH, cheight]
      simp only [posOf, Sum.elim_inl, id, h00, zero_sub, abs_neg]
      omega
    · have hmn : m < e.2.2.length := by omega
      have hm0 : m ≠ 0 := fun h => hend (Or.inl h)
      have hmn' : m ≠ e.2.2.length := fun h => hend (Or.inr h)
      have ht : e.2.2[m]? = some e.2.2[m] := List.getElem?_eq_getElem hmn
      have ht' : e.2.2[m - 1]? = some e.2.2[m - 1] := List.getElem?_eq_getElem (by omega)
      cases hl : isLongAtom longR e.2.2[m]
      · cases hl' : isLongAtom longR e.2.2[m - 1]
        · rw [cutVertex_own longR startPt stopPt hm0 hmn' ht hl ht' hl']
          exact ⟨rfl, by simp only [posOf, Sum.elim_inr, sub_self, abs_zero]; omega⟩
        · obtain ⟨k, b, hkb, hk⟩ := long_atom hl'
          rw [hkb] at ht'
          rw [cutVertex_second longR startPt stopPt hm0 hmn' ht hl ht' hk]
          obtain ⟨-, -, hbe, -, -, i₁, i₂, hle, hc1, hc2, hmid⟩ :=
            hlongAt e he (m - 1) k b ht' hk
          obtain ⟨j₀, i₀, h0, h0', hm0', hT, hsP, htP⟩ := href k hk
          have hac := anchor_close hx hS h0 h0' hm0' hT hle hc1 hc2 hmid
          rw [show m - 1 + 1 = m by omega] at hac
          cases b
          · simp only [Bool.cond_false, posOf, Sum.elim_inl, id, hsP] at hac ⊢
            exact hac.1
          · simp only [Bool.cond_true, posOf, Sum.elim_inl, id, htP] at hac ⊢
            exact hac.2
      · obtain ⟨k, b, hkb, hk⟩ := long_atom hl
        rw [hkb] at ht
        rw [cutVertex_first longR startPt stopPt hm0 hmn' ht hk]
        obtain ⟨-, -, hbe, -, -, i₁, i₂, hle, hc1, hc2, hmid⟩ := hlongAt e he m k b ht hk
        obtain ⟨j₀, i₀, h0, h0', hm0', hT, hsP, htP⟩ := href k hk
        have hac := anchor_close hx hS h0 h0' hm0' hT hle hc1 hc2 hmid
        cases b
        · simp only [Bool.cond_false, posOf, Sum.elim_inl, id, htP] at hac ⊢
          exact hac.2
        · simp only [Bool.cond_true, posOf, Sum.elim_inl, id, hsP] at hac ⊢
          exact hac.1
  refine ⟨fun m hm => ⟨rfl, blockOf_le _ _ _ _ _, (hcut m hm).1, (hcut m hm).2, hmemL e he _
    (List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_range.2 (by omega), rfl⟩))⟩,
    by simp [cutVertex], by simp [cutVertex], ?_, ?_, fun m hm => ⟨val_rawPos hx he' hm, ?_, ?_⟩⟩
  · obtain ⟨i, hi, -⟩ := hends 0 (Or.inl rfl)
    rw [hi]
    simp only [pt, rawPos_zero] at hi
    cases hdir : e.2.1 <;> rw [hdir] at hi <;> simp only [Bool.cond_true, Bool.cond_false] at hi ⊢
    · rw [blockPt_end hx] at hi
      exact (Prod.mk.inj (Prod.mk.inj hi).2).1.symm
    · rw [blockPt_zero hx] at hi
      exact (Prod.mk.inj (Prod.mk.inj hi).2).1.symm
  · obtain ⟨i, hi, -⟩ := hends e.2.2.length (Or.inr rfl)
    rw [hi]
    simp only [pt, rawPos_length he'] at hi
    cases hdir : e.2.1 <;> rw [hdir] at hi <;> simp only [Bool.cond_true, Bool.cond_false] at hi ⊢
    · rw [blockPt_zero hx] at hi
      exact (Prod.mk.inj (Prod.mk.inj hi).2).1.symm
    · rw [blockPt_end hx] at hi
      exact (Prod.mk.inj (Prod.mk.inj hi).2).1.symm
  · -- the letter boundaries inside a short atom are in the support
    intro hl q hq1 hq2
    apply hmemL e he
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, ?_⟩)
    rw [ite_eq_right (by simp [List.getElem?_eq_getElem hm, hl])]
    exact List.mem_map.2 ⟨q - min (pt e m).2.1 (pt e (m + 1)).2.1 - 1,
      List.mem_range.2 (by omega), by
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, and_true]
        omega⟩
  · -- a long atom joins the anchors of its variable
    intro k b hkb hk
    have ht : e.2.2[m]? = some (Sum.inr k, b) := by rw [List.getElem?_eq_getElem hm, hkb]
    obtain ⟨hm0, hm1, hbe, -, hnext, i₁, i₂, hle, hc1, hc2, hmid⟩ := hlongAt e he m k b ht hk
    have ht1 : e.2.2[m + 1]? = some e.2.2[m + 1] := List.getElem?_eq_getElem hm1
    have hs1 := hnext _ ht1
    have hlen : mid k = ((genLetters p l e.1).drop i₁).take (i₂ - i₁) := hmid.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [cutVertex_first longR startPt stopPt (by omega) (by omega) ht hk]
      cases b <;> rfl
    · rw [cutVertex_second longR startPt stopPt (by omega) (by omega) ht1 hs1
        (by rw [Nat.add_sub_cancel]; exact ht) hk]
      cases b <;> rfl
    · change (pre p l e.1 (blockPt x p l e.1 (rawPos x p l z' e m)).2.1)⁻¹ *
        pre p l e.1 (blockPt x p l e.1 (rawPos x p l z' e (m + 1))).2.1 = _
      cases b
      · simp only [Bool.cond_false] at hc1 hc2 ⊢
        rw [blockPt_canonical hx hc1, blockPt_canonical hx hc2]
        simp only
        rw [← inv_inj, mul_inv_rev, inv_inv, inv_inv, pre_sub p l e.1 hle, hlen]
      · simp only [Bool.cond_true] at hc1 hc2 ⊢
        rw [blockPt_canonical hx hc1, blockPt_canonical hx hc2]
        simp only
        rw [pre_sub p l e.1 hle, hlen]

-- The word of `0` and `1` between the anchors of a long word is long enough for `Shared`.
private theorem mid_long {x : Env r} {p : ℕ → ℕ} {l K S T : ℕ} {W : List (Fin r × Bool)}
    {j : Fin 2} {s q₁ q₂ i₁ i₂ : ℕ} (hTW : T ≤ W.length) (h4 : 4 * S ≤ T) (hq₁ : q₁ ≤ S)
    (hq₂ : W.length ≤ q₂ + S) (hle : i₁ ≤ i₂)
    (hc1 : Canonical x p l j (s + q₁) i₁) (hc2 : Canonical x p l j (s + q₂) i₂)
    (hK : 2 * (norm (x 0) + norm (x 1)) ≤ K) :
    T ≤ K * ((i₂ - i₁) + 2) := by
  have hspan := blockStart_le_add (x := x) p l j i₁ (i₂ - i₁)
    (by rw [Nat.add_sub_cancel' hle]; exact (canonical_lt hc2).le)
  rw [Nat.add_sub_cancel' hle, ← hc1.2.2.2, ← hc2.2.2.2] at hspan
  refine le_trans ?_ (Nat.mul_le_mul hK (Nat.le_add_right (i₂ - i₁) 2))
  rw [Nat.mul_assoc, Nat.mul_comm (norm (x 0) + norm (x 1))]
  omega

-- **Alignment.** Let `x` be a solution as in `SmallBase`, and let its twist have the property
-- `AnchoredScale K`, where `K` is large enough for the size of a cut equation and for the lengths
-- of `x`. If the cut equation holds without cancellation at the twist, then it has a refinement
-- with aligned data.
private theorem aligned_of_anchors {d : FreeGroup (Fin r)} {x : Env r}
    (hx : SmallBase d x) (p : ℕ → ℕ) (l K : ℕ) (C : Cuts r)
    (hK : (cutSize C + 4) * (norm (x 0) + norm (x 1) + 4) ≤ K) (z : Env r)
    (hz : LiteralCut C (generic x p l) z) (hs : AnchoredScale K x p l) :
    ∃ (rw : ℕ → Equation r) (z' : Env r), (∀ k, spelling z' (rw k) = (z k).toWord) ∧
      AlignedData x p l (substCuts rw C) z' := by
  classical
  have hKc : (cutSize C + 4) * 1 ≤ K :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hK
  have hK2 : 2 * (norm (x 0) + norm (x 1)) ≤ K := by
    have : 4 * (norm (x 0) + norm (x 1) + 4) ≤ (cutSize C + 4) * (norm (x 0) + norm (x 1) + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨ha, hb, ⟨c, hc⟩, hL⟩ := hs
  -- the variables of the cut
  set vs : List ℕ := (C.intervals.flatMap fun e => e.2.2).filterMap
    fun t => Sum.elim (fun _ => none) some t.1 with hvs_def
  have hvs : ∀ e ∈ C.intervals, ∀ k b, (Sum.inr k, b) ∈ e.2.2 → k ∈ vs := by
    intro e he k b hkb
    exact List.mem_filterMap.2 ⟨(Sum.inr k, b), List.mem_flatMap.2 ⟨e, he, hkb⟩, rfl⟩
  have hvs' : ∀ k ∈ vs, ∃ e ∈ C.intervals, ∃ b, (Sum.inr k, b) ∈ e.2.2 := by
    intro k hk
    obtain ⟨⟨c' | k', b⟩, ht, hk'⟩ := List.mem_filterMap.1 hk
    · simp at hk'
    · simp only [Sum.elim_inr, Option.some.injEq] at hk'
      subst hk'
      obtain ⟨e, he, hte⟩ := List.mem_flatMap.1 ht
      exact ⟨e, he, b, hte⟩
  have hvslen : (vs.map fun k => norm (z k)).length ≤ K := by
    rw [List.length_map]
    refine le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_flatMap]
    have : cutSize C = C.intervals.length + (C.intervals.map fun e => e.2.2.length).sum := rfl
    omega
  obtain ⟨S, T, ε, hKS, h4, hsep, hε, hgap, hsh, hra⟩ := hL _ hvslen
  -- the long variables, their orientation and their anchors
  let isLong : ℕ → Bool := fun k => decide (k ∈ vs ∧ T ≤ norm (z k))
  let σ : ℕ → Bool := fun k => decide (∃ (j : Fin 2) (s : ℕ), Occ x p l j s (z k).toWord)
  let W : ℕ → List (Fin r × Bool) := fun k =>
    bif σ k then (z k).toWord else FreeGroup.invRev (z k).toWord
  have hWred : ∀ k, FreeGroup.IsReduced (W k) := by
    intro k
    simp only [W]
    cases σ k
    · rw [Bool.cond_false, ← FreeGroup.toWord_inv]
      exact FreeGroup.isReduced_toWord
    · exact FreeGroup.isReduced_toWord
  have hWlen : ∀ k, (W k).length = norm (z k) := by
    intro k
    simp only [W]
    cases σ k <;> simp [norm, FreeGroup.invRev_length]
  have hWocc : ∀ k, isLong k = true → ∃ (j : Fin 2) (s : ℕ), Occ x p l j s (W k) := by
    intro k hk
    have hk' := of_decide_eq_true hk
    obtain ⟨e, he, b, hkb⟩ := hvs' k hk'.1
    obtain ⟨j, s, h | h⟩ := occ_of_var hz he hkb
    · have hσ : σ k = true := decide_eq_true ⟨j, s, h⟩
      exact ⟨j, s, by simp only [W, hσ, Bool.cond_true]; exact h⟩
    · cases hσ : σ k
      · exact ⟨j, s, by simp only [W, hσ, Bool.cond_false]; exact h⟩
      · obtain ⟨j', s', h'⟩ := of_decide_eq_true hσ
        exact ⟨j', s', by simp only [W, hσ, Bool.cond_true]; exact h'⟩
  have hTW : ∀ k, isLong k = true → T ≤ (W k).length := fun k hk => by
    rw [hWlen]
    exact (of_decide_eq_true hk).2
  have hRA : ∀ k, isLong k = true → ∃ (q₁ q₂ : ℕ) (mid : List (Fin 2)),
      (∀ j s, ¬ Occ x p l j s (FreeGroup.invRev (W k))) ∧ 1 ≤ q₁ ∧ q₁ ≤ S ∧ q₁ ≤ q₂ ∧
      q₂ + 1 ≤ (W k).length ∧ (W k).length ≤ q₂ + S ∧
      ∀ j s, Occ x p l j s (W k) → ∃ i₁ i₂, i₁ ≤ i₂ ∧ Canonical x p l j (s + q₁) i₁ ∧
        Canonical x p l j (s + q₂) i₂ ∧ ((genLetters p l j).drop i₁).take (i₂ - i₁) = mid := by
    intro k hk
    obtain ⟨hinv, q₁, q₂, mid, h1, h2, h3, h5, h6, h7⟩ := hra (W k) (hTW k hk) (hWocc k hk)
    exact ⟨q₁, q₂, mid, hinv, h1, h2, h3, h5, h6, h7⟩
  choose! q₁ q₂ mid hinv hq1 hq1S hq12 hq2 hq2S hanch using hRA
  choose! j₀ s₀ hocc0 using hWocc
  have hRef : ∀ k, isLong k = true → ∃ i₁ i₂, i₁ ≤ i₂ ∧
      Canonical x p l (j₀ k) (s₀ k + q₁ k) i₁ ∧ Canonical x p l (j₀ k) (s₀ k + q₂ k) i₂ ∧
      ((genLetters p l (j₀ k)).drop i₁).take (i₂ - i₁) = mid k :=
    fun k hk => hanch k hk _ _ (hocc0 k hk)
  choose! ia ib hiab hca hcb hmidr using hRef
  -- the refinement
  have hq' : ∀ k, isLong k = true → q₁ k ≤ q₂ k ∧ q₂ k ≤ (W k).length :=
    fun k hk => ⟨hq12 k hk, by have := hq2 k hk; omega⟩
  have hspell : ∀ k, spelling (pieces isLong z W q₁ q₂) (refine3 isLong σ k) = (z k).toWord :=
    spelling_refine3 isLong σ z q₁ q₂ hq12
  refine ⟨refine3 isLong σ, pieces isLong z W q₁ q₂, hspell, ?_⟩
  have hz' := literalCut_substCuts (refine3 isLong σ) hz hspell
  have hS1 : 1 ≤ S := by omega
  refine aligned_data_of hx.2.2 _ _ hz' (fun k' => decide (k' % 3 = 1) && isLong (k' / 3))
    (fun k' => (j₀ (k' / 3), ia (k' / 3), joinLen (x 0) (x 0)))
    (fun k' => (j₀ (k' / 3), ia (k' / 3) + (mid (k' / 3)).length, joinLen (x 0) (x 0)))
    (fun k' => mid (k' / 3)) ha hb hc hε hgap hsh (refined_size isLong σ C hK) ?_ ?_ ?_
  · -- short atoms are short
    intro e he t ht hts
    refine norm_short_atom isLong σ W q₁ q₂ hS1 hWred
      (fun k hk => ⟨hq1S k hk, hq12 k hk, by have := hq2 k hk; omega, hq2S k hk⟩)
      (fun e₀ he₀ k b hkb hk => ?_) he ht hts
    have hkv := hvs e₀ he₀ k b hkb
    have hlt : ¬ T ≤ norm (z k) := fun h => by simp [isLong, hkv, h] at hk
    rcases hsep _ (List.mem_map.2 ⟨k, hkv, rfl⟩) with h | h
    · exact h
    · exact absurd h hlt
  · -- the reference anchors
    intro k' hk'
    have hk : isLong (k' / 3) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
      exact hk'.2
    have hlenm : (mid (k' / 3)).length = ib (k' / 3) - ia (k' / 3) := by
      rw [← hmidr _ hk]
      simp only [List.length_take, List.length_drop]
      have := canonical_lt (hcb _ hk)
      omega
    refine ⟨j₀ (k' / 3), ia (k' / 3), (hca _ hk).2.2.1, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hlenm, Nat.add_sub_cancel' (hiab _ hk)]
      exact (hcb _ hk).2.2.1
    · rw [hlenm]
      exact hmidr _ hk
    · rw [hlenm]
      exact mid_long (hTW _ hk) h4 (hq1S _ hk) (hq2S _ hk) (hiab _ hk)
        (hca _ hk) (hcb _ hk) hK2
  · -- the long atoms are anchored
    intro e he m k' b hm hk'
    have hk'' : k' % 3 = 1 ∧ isLong (k' / 3) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hk'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    have hk3 : k' = 3 * (k' / 3) + 1 := by omega
    rw [hk3] at hm
    obtain ⟨-, h0, h1, hbe, hp, hn, i₁, i₂, hle, hc1, hc2, hmid⟩ :=
      anchor_of_middle isLong σ z W q₁ q₂ mid hWred hq' hinv hanch (hz' _ he) rfl hm
    refine ⟨h0, h1, hbe, ?_, ?_, i₁, i₂, hle, hc1, hc2, hmid⟩
    · intro t ht
      rw [hp] at ht
      obtain rfl := Option.some.inj ht
      simp only [isLongAtom, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · intro t ht
      rw [hn] at ht
      obtain rfl := Option.some.inj ht
      simp only [isLongAtom, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-! ### One solution for a finite list of cut equations -/

-- **One solution for a finite list of cut equations.** If `d ≠ 1` and `[x, y] d = 1` has a
-- solution, then for every finite list of cut equations it has a solution at which every cut
-- equation of the list that holds without cancellation has a solution in the coordinate group.
theorem exists_solution_with_coordCut {d : FreeGroup (Fin r)} (hd : d ≠ 1)
    (hsol : ∃ x, CommSolves d x) (B : List (Cuts r)) :
    ∃ x, CommSolves d x ∧ ∀ C ∈ B, ∀ z, LiteralCut C x z →
      ∃ Z : ℕ → FreeGroup (Fin r ⊕ Fin 2), CoordCut d C Z := by
  obtain ⟨x, hx⟩ := small_base hd hsol
  obtain ⟨K₀, hK₀⟩ := exists_anchoredScale hx
  let bound : Cuts r → ℕ := fun C => (cutSize C + 4) * (norm (x 0) + norm (x 1) + 4)
  let K := K₀ + (B.map bound).sum
  obtain ⟨p, l, hs⟩ := hK₀ K (Nat.le_add_right _ _)
  refine ⟨generic x p l, generic_solves hx.1 _ _, fun C hC z hz => ?_⟩
  have hK : bound C ≤ K :=
    (List.le_sum_of_mem (List.mem_map.2 ⟨C, hC, rfl⟩)).trans (Nat.le_add_left _ _)
  obtain ⟨rw, z', -, h⟩ := aligned_of_anchors hx p l K C hK z hz hs
  obtain ⟨Z, hZ⟩ := exists_coordCut_of_alignedData hx.1 h
  exact ⟨_, coordCut_of_substCuts rw hZ⟩

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
