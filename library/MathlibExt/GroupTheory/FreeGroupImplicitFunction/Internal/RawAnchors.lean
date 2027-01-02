/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.PeriodMarkers
public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.TwistedSolutions
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FreeGroupLemmas

/-!
# Anchors in the reduced words of twisted solutions

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

The reduced word of an entry of a twisted solution is cut into blocks, one for each letter of its
word in `0` and `1`. Take a solution as in `SmallBase`, and twist it at least twice, with a large
first and a positive second exponent. If a long word `W` occurs in an entry of the result, then it
has two indices near its ends at which every occurrence of `W`, in either entry, has the start of a
block, and the letters `0` and `1` between them are the same for all occurrences
(`raw_anchors_of_powers`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup (norm norm_eq_zero)

variable {r : ℕ}

/-! ### Points of an entry -/

-- A place in an entry: the entry, the index of a factor, and the number of letters of the reduced
-- word of this factor that come before the place.
abbrev Pt := Fin 2 × ℕ × ℕ

-- The part of the current factor before the place.
def ptRes (x : Env r) (p : ℕ → ℕ) (l : ℕ) (π : Pt) : FreeGroup (Fin r) :=
  FreeGroup.mk ((((genLetters p l π.1).map (baseOf x)).getD π.2.1 1).toWord.take π.2.2)

-- The value of a place: the product of the factors before it, times the part of the current factor.
def ptVal (x : Env r) (p : ℕ → ℕ) (l : ℕ) (π : Pt) : FreeGroup (Fin r) :=
  (((genLetters p l π.1).take π.2.1).map (baseOf x)).prod * ptRes x p l π

/-! ### Blocks of an entry -/

-- The reduced word of an entry.
def raw (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) : List (Fin r × Bool) :=
  (generic x p l j.val).toWord

-- The factors of an entry.
def letters (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) :
    List (FreeGroup (Fin r)) :=
  (genLetters p l j).map (baseOf x)

-- The position in the reduced word at which the block of the `i`-th factor starts.
def blockStart (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i : ℕ) : ℕ :=
  (((trimSeq 0 (letters x p l j)).take i).flatten).length

-- A prefix of a concatenation that ends inside the `i`-th list.
private theorem flatten_take_add {α : Type} (L : List (List α)) {i o : ℕ} (hi : i ≤ L.length)
    (ho : o ≤ (L.getD i []).length) :
    L.flatten.take ((L.take i).flatten.length + o) =
      (L.take i).flatten ++ (L.getD i []).take o := by
  have hsplit : L.flatten = (L.take i).flatten ++ (L.drop i).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [hsplit, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  congr 1
  rcases Nat.lt_or_ge i L.length with h | h
  · rw [List.drop_eq_getElem_cons h, List.flatten_cons, List.take_append_of_le_length
      (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] using ho)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have hiL : i = L.length := by omega
    subst hiL
    simp [List.getD_eq_getElem?_getD] at ho ⊢

-- The factors are nontrivial, and neighbours have little cancellation.
private theorem blocks_ok {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ) (l : ℕ)
    (j : Fin 2) :
    (∀ g ∈ letters x p l j, g ≠ 1) ∧ (letters x p l j).IsChain SmallJoin :=
  hx.chain _ (by
    intro g hg
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
    fin_cases k
    · exact .inl rfl
    · exact .inr rfl)

-- The reduced word is the concatenation of the blocks.
private theorem raw_eq_flatten {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ) (l : ℕ)
    (j : Fin 2) : raw x p l j = (trimSeq 0 (letters x p l j)).flatten := by
  have := generic_toWord hx p l j
  exact this

-- The index of the block at the position `q`.
def blockOf (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (q : ℕ) : ℕ :=
  Nat.findGreatest (fun i => blockStart x p l j i ≤ q) (genLetters p l j).length

-- The place at the position `q`.
def blockPt (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (q : ℕ) : Pt :=
  (j, blockOf x p l j q, jAt 0 (letters x p l j) (blockOf x p l j q) +
    (q - blockStart x p l j (blockOf x p l j q)))

theorem blockStart_succ {x : Env r} (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) {i : ℕ}
    (hi : i < (genLetters p l j).length) :
    blockStart x p l j (i + 1) =
      blockStart x p l j i + ((trimSeq 0 (letters x p l j)).getD i []).length := by
  have hl : i < (trimSeq 0 (letters x p l j)).length := by
    rw [length_trimSeq]; simpa [letters] using hi
  rw [List.getD_eq_getElem _ [] hl, blockStart, List.take_succ_eq_append_getElem hl,
    List.flatten_append, List.length_append, List.flatten_singleton, blockStart]

-- Blocks are nonempty.
private theorem block_pos {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ) (l : ℕ)
    (j : Fin 2) {i : ℕ} (hi : i < (genLetters p l j).length) :
    1 ≤ ((trimSeq 0 (letters x p l j)).getD i []).length := by
  obtain ⟨hne, hch⟩ := blocks_ok hx p l j
  have hil : i < (letters x p l j).length := by simpa [letters] using hi
  have h := (trimSeq_long (letters x p l j) hch 0 (by simp)).2 i hil
  have hn : (letters x p l j).getD i 1 ≠ 1 := hne _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    exact List.getElem_mem hil)
  have : 1 ≤ norm ((letters x p l j).getD i 1) := by
    rcases Nat.eq_zero_or_pos (norm ((letters x p l j).getD i 1)) with h0 | h0
    · exact absurd (FreeGroup.norm_eq_zero.mp h0) hn
    · exact h0
  omega

private theorem blockStart_add {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) {i : ℕ} : ∀ d, i + d ≤ (genLetters p l j).length →
      blockStart x p l j i + d ≤ blockStart x p l j (i + d)
  | 0, _ => le_rfl
  | d + 1, h => by
    have := blockStart_add hx p l j (i := i) d (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega, blockStart_succ p l j (by omega)]
    have := block_pos hx p l j (i := i + d) (by omega)
    omega

private theorem blockStart_le_blockOf (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (q : ℕ) :
    blockStart x p l j (blockOf x p l j q) ≤ q :=
  Nat.findGreatest_spec (P := fun i => blockStart x p l j i ≤ q) (Nat.zero_le _)
    (by simp [blockStart])

theorem blockOf_le (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (q : ℕ) :
    blockOf x p l j q ≤ (genLetters p l j).length := Nat.findGreatest_le _

private theorem lt_blockStart_succ (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (q : ℕ)
    (h : blockOf x p l j q < (genLetters p l j).length) :
    q < blockStart x p l j (blockOf x p l j q + 1) := by
  have h' : ¬ blockStart x p l j (blockOf x p l j q + 1) ≤ q :=
    Nat.findGreatest_is_greatest (P := fun i => blockStart x p l j i ≤ q)
      (Nat.lt_succ_self (blockOf x p l j q)) (by omega)
  omega

theorem blockOf_blockStart {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) {i : ℕ} (hi : i ≤ (genLetters p l j).length) :
    blockOf x p l j (blockStart x p l j i) = i := by
  unfold blockOf
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hi, fun _ => le_rfl, fun k hk hkn => ?_⟩
  have := blockStart_add hx p l j (i := i) (k - i) (by omega)
  rw [Nat.add_sub_cancel' hk.le] at this
  omega

-- Two positions at distance `n` are at most `n` blocks apart.
theorem blockOf_span {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) {q q' : ℕ} (hq : q ≤ q') :
    blockOf x p l j q' ≤ blockOf x p l j q + (q' - q) := by
  by_contra hc
  push Not at hc
  have h1 : blockOf x p l j q < (genLetters p l j).length := by
    have := blockOf_le x p l j q'
    omega
  have h2 := lt_blockStart_succ x p l j q h1
  have h3 := blockStart_add hx p l j (i := blockOf x p l j q + 1)
    (blockOf x p l j q' - (blockOf x p l j q + 1)) (by
      have := blockOf_le x p l j q'
      omega)
  rw [Nat.add_sub_cancel' (by omega)] at h3
  have h4 := blockStart_le_blockOf x p l j q'
  omega

theorem blockOf_mono (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) {q q' : ℕ}
    (hq : q ≤ q') : blockOf x p l j q ≤ blockOf x p l j q' :=
  Nat.findGreatest_mono_left (fun _ h => h.trans hq) _

-- The value of the place at the position `q` is the value of the first `q` letters.
theorem ptVal_blockPt {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) {q : ℕ} (hq : q ≤ (raw x p l j).length) :
    ptVal x p l (blockPt x p l j q) = FreeGroup.mk ((raw x p l j).take q) := by
  obtain ⟨-, hch⟩ := blocks_ok hx p l j
  have hLG : (letters x p l j).length = (genLetters p l j).length := by simp [letters]
  have hTS : (trimSeq 0 (letters x p l j)).length = (genLetters p l j).length := by
    rw [length_trimSeq, hLG]
  have hiL := blockOf_le x p l j q
  have hbs := blockStart_le_blockOf x p l j q
  have hlt := lt_blockStart_succ x p l j q
  have hlen : (raw x p l j).length = blockStart x p l j (genLetters p l j).length := by
    rw [raw_eq_flatten hx, blockStart, List.take_of_length_le hTS.le]
  have hbsucc : ∀ k < (genLetters p l j).length, blockStart x p l j (k + 1) =
      blockStart x p l j k + ((trimSeq 0 (letters x p l j)).getD k []).length :=
    fun k hk => blockStart_succ p l j hk
  simp only [blockPt]
  generalize blockOf x p l j q = i at hiL hbs hlt ⊢
  set L := letters x p l j with hL
  have hiL' : i ≤ L.length := by rw [hLG]; exact hiL
  have ho : q - blockStart x p l j i ≤ ((trimSeq 0 L).getD i []).length := by
    rcases Nat.lt_or_ge i (genLetters p l j).length with h | h
    · have := hlt h
      rw [hbsucc i h] at this
      omega
    · have hi : i = (genLetters p l j).length := by omega
      subst hi
      omega
  have hq' : q = (((trimSeq 0 L).take i).flatten).length + (q - blockStart x p l j i) := by
    have : blockStart x p l j i = (((trimSeq 0 L).take i).flatten).length := rfl
    omega
  rw [raw_eq_flatten hx, hq', flatten_take_add _ (by rw [length_trimSeq]; exact hiL') ho,
    ← FreeGroup.mul_mk, mk_take_trimSeq L hch i hiL', ← hq']
  have hpre : ((genLetters p l j).take i).map (baseOf x) = L.take i := List.map_take ..
  rcases Nat.lt_or_ge i L.length with h | h
  · have ho' := ho
    rw [trimSeq_getD 0 L i h, length_trim] at ho'
    rw [trimSeq_getD 0 L i h, trim, List.take_take, min_eq_left ho', mul_assoc, FreeGroup.mul_mk,
      ← List.take_add]
    simp only [ptVal, ptRes]
    rw [hpre]
    rfl
  · have hi : i = L.length := by omega
    have ho0 : q - blockStart x p l j i = 0 := by
      have := ho
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_trimSeq]; omega),
        Option.getD_none, List.length_nil] at this
      omega
    simp only [ptVal, ptRes]
    rw [hpre, ho0, Nat.add_zero]
    have hd : (trimSeq 0 L).getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_trimSeq]; omega),
        Option.getD_none]
    rw [hd, List.take_nil, ← FreeGroup.one_eq_mk, mul_one]
    rfl

/-! ### Occurrences and canonical positions -/

-- The word `W` occurs in the entry `j` at the position `s`.
def Occ (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (s : ℕ)
    (W : List (Fin r × Bool)) : Prop :=
  s + W.length ≤ (raw x p l j).length ∧ ((raw x p l j).drop s).take W.length = W

-- The position `q` is the start of the block of the `i`-th factor, and the factors `i - 1` and `i`
-- are both `x 0`.
def Canonical (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (q i : ℕ) : Prop :=
  0 < i ∧ (genLetters p l j)[i - 1]? = some 0 ∧ (genLetters p l j)[i]? = some 0 ∧
    q = blockStart x p l j i

private theorem blockStart_mono {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) {i i' : ℕ} (h : i ≤ i') (hi' : i' ≤ (genLetters p l j).length) :
    blockStart x p l j i ≤ blockStart x p l j i' := by
  have := blockStart_add hx p l j (i := i) (i' - i) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  omega

theorem raw_length_eq {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (l : ℕ) (j : Fin 2) :
    (raw x p l j).length = blockStart x p l j (genLetters p l j).length := by
  rw [raw_eq_flatten hx, blockStart, List.take_of_length_le]
  rw [length_trimSeq]
  simp [letters]

-- The place at a canonical position.
private theorem ptVal_canonical {x : Env r} (hx : Positive (x 0) (x 1)) {p : ℕ → ℕ}
    {l : ℕ} {j : Fin 2} {q i : ℕ} (h : Canonical x p l j q i) :
    ptVal x p l (j, i, joinLen (x 0) (x 0)) = FreeGroup.mk ((raw x p l j).take q) := by
  obtain ⟨hi0, hprev, hcur, rfl⟩ := h
  have hlt : i < (genLetters p l j).length := by
    by_contra hc
    push Not at hc
    rw [List.getElem?_eq_none hc] at hcur
    exact absurd hcur (by simp)
  have hq : blockStart x p l j i ≤ (raw x p l j).length := by
    rw [raw_length_eq hx]
    exact blockStart_mono hx p l j hlt.le le_rfl
  have hL : (letters x p l j).length = (genLetters p l j).length := by simp [letters]
  have hJ : jAt 0 (letters x p l j) i = joinLen (x 0) (x 0) := by
    rw [jAt, ite_eq_right (by omega), ite_eq_left (by rw [hL]; exact hlt)]
    have h1 : (letters x p l j).getD (i - 1) 1 = x 0 := by
      simp [letters, List.getD_eq_getElem?_getD, List.getElem?_map, hprev, baseOf]
    have h2 : (letters x p l j).getD i 1 = x 0 := by
      simp [letters, List.getD_eq_getElem?_getD, List.getElem?_map, hcur, baseOf]
    rw [h1, h2]
  rw [← ptVal_blockPt hx p l j hq]
  simp only [blockPt, blockOf_blockStart hx p l j hlt.le, Nat.sub_self, Nat.add_zero, hJ]

-- If a word `W` of length at least `T` occurs in an entry, then its inverse occurs in neither
-- entry, and `W` has two indices, possibly equal and at distance at most `E` from its two ends, at
-- which every occurrence of `W` in either entry is canonical. The letters `0` and `1` between them
-- are the same for all occurrences.
def RawAnchors (x : Env r) (p : ℕ → ℕ) (l : ℕ) (E T : ℕ) : Prop :=
  ∀ W : List (Fin r × Bool), T ≤ W.length → (∃ j s, Occ x p l j s W) →
    (∀ j s, ¬ Occ x p l j s (FreeGroup.invRev W)) ∧
    ∃ (q₁ q₂ : ℕ) (mid : List (Fin 2)), 1 ≤ q₁ ∧ q₁ ≤ E ∧ q₁ ≤ q₂ ∧ q₂ + 1 ≤ W.length ∧
      W.length ≤ q₂ + E ∧ ∀ j s, Occ x p l j s W → ∃ i₁ i₂, i₁ ≤ i₂ ∧
        Canonical x p l j (s + q₁) i₁ ∧ Canonical x p l j (s + q₂) i₂ ∧
        ((genLetters p l j).drop i₁).take (i₂ - i₁) = mid

/-! ### Entries as block words -/

namespace Marking

open Markers

-- The number of letters that cancel at each end of a factor `A` between two factors `A`.
private def j (A : FreeGroup (Fin r)) := joinLen A A
-- The block of a factor `A` between two factors `A`.
private def repeater (A : FreeGroup (Fin r)) := trim A (j A) (j A)
-- The blocks of the factors `A`, `B`, `A` between two factors `A`.
private def debris (A B : FreeGroup (Fin r)) :=
  [trim A (j A) (joinLen A B), trim B (joinLen A B) (joinLen B A), trim A (joinLen B A) (j A)]

-- The value of the first `n` letters of `A`.
private def res (A : FreeGroup (Fin r)) (n : ℕ) := FreeGroup.mk (A.toWord.take n)

-- The value of a block.
private theorem trim_value {A B : FreeGroup (Fin r)} {i : ℕ}
    (hi : i + joinLen A B ≤ norm A) :
    FreeGroup.mk (trim A i (joinLen A B)) = (res A i)⁻¹ * A * res B (joinLen A B) := by
  obtain ⟨p, q, u, hA, hB, _, hq⟩ := split_joinLen A B
  have hnorm : norm A = p.length + q.length := by rw [norm, hA, List.length_append]
  have hl : i ≤ p.length := by omega
  have h₁ : res A i = FreeGroup.mk (p.take i) := by
    rw [res, hA, List.take_append_of_le_length hl]
  have h₂ : res B (joinLen A B) = (FreeGroup.mk q)⁻¹ := by
    rw [res, hB, FreeGroup.inv_mk, List.take_left' (by rw [FreeGroup.invRev_length, hq])]
  have ht : trim A i (joinLen A B) = p.drop i := by
    rw [← trim_drop, trim, List.drop_zero, Nat.sub_zero, hnorm, ← hq, Nat.add_sub_cancel,
      hA, List.take_left' rfl]
  have hmul : FreeGroup.mk (p.take i) * FreeGroup.mk (p.drop i) * FreeGroup.mk q = A := by
    rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mul_mk, ← hA, FreeGroup.mk_toWord]
  rw [ht, h₁, h₂, ← hmul]
  group

-- If `A` and `B` do not commute and have little cancellation, then `repeater A` has a nontrivial
-- value, and as a word it does not commute with the concatenation of `debris A B`.
private theorem noncommute {A B : FreeGroup (Fin r)} (h : Positive A B) (hn : ¬ Commute A B) :
    FreeGroup.mk (repeater A) ≠ 1 ∧
      repeater A ++ (debris A B).flatten ≠ (debris A B).flatten ++ repeater A := by
  have h₀ := joinLen_small h.2.2.1
  have h₁ := joinLen_small h.2.2.2.1
  have h₂ := joinLen_small h.2.2.2.2.1
  let c := res A (j A)
  have hr : FreeGroup.mk (repeater A) = c⁻¹ * A * c :=
    trim_value (A := A) (B := A) (i := j A) (by unfold j; omega)
  have hd : FreeGroup.mk (debris A B).flatten = c⁻¹ * (A * B * A) * c := by
    simp only [debris, List.flatten_cons, List.flatten_nil, List.append_nil, ← FreeGroup.mul_mk]
    unfold c j
    rw [trim_value (A := A) (B := B) (i := joinLen A A) (by omega),
      trim_value (A := B) (B := A) (i := joinLen A B) (by omega),
      trim_value (A := A) (B := A) (i := joinLen B A) (by omega)]
    group
  constructor
  · rw [hr]
    intro he
    apply h.1
    calc
      A = c * (c⁻¹ * A * c) * c⁻¹ := by group
      _ = 1 := by rw [he]; group
  · intro he
    have hm := congrArg FreeGroup.mk he
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hr, hd] at hm
    apply hn
    change A * B = B * A
    calc
      A * B = (A⁻¹ * c) * (c⁻¹ * A * c * (c⁻¹ * (A * B * A) * c)) * (c⁻¹ * A⁻¹) := by group
      _ = B * A := by rw [hm]; group

-- After two twists or more, with a positive second exponent, both words are nonempty concatenations
-- of `0ᵖ 1` and `0ᵖ 1 0`, where `p` is the first exponent.
private theorem gen_blocks {p : ℕ → ℕ} (hp : 0 < p 1) {l : ℕ} (hl : 2 ≤ l) (k : Fin 2) :
    Blocks (p 0) (genLetters p l k) := by
  induction l, hl using Nat.le_induction generalizing k with
  | base =>
    have h₀ : genLetters p 1 0 = [0] := by simp [genLetters]
    have h₁ : genLetters p 1 1 = List.replicate (p 0) 0 ++ [1] := by simp [genLetters]
    rw [show 2 = 1 + 1 by rfl, genLetters]
    fin_cases k
    · change Blocks _ ((List.replicate (p 1) (genLetters p 1 1)).flatten ++ genLetters p 1 0)
      rw [h₀, h₁]
      exact blocks_left _ _ hp
    · change Blocks _ (genLetters p 1 1)
      rw [h₁]
      exact blocks_right _
  | succ l _ ih =>
    rw [genLetters]
    split <;> dsimp only
    · split
      · exact (ih 1).shear (ih 0) _
      · exact ih 1
    · split
      · exact (ih 0).shear (ih 1) _
      · exact ih 0

-- The blocks of a word that starts with `0` and comes after a letter `0`: the first factor loses
-- `j (x 0)` letters at its start.
private def factors (x : Env r) (u : List (Fin 2)) :=
  trimSeq (j (x 0)) (u.map (baseOf x))

-- The blocks that belong to a block word of `0` and `0 1 0`.
private def mask (x : Env r) := blockWord [repeater (x 0)] (debris (x 0) (x 1))

private theorem factors_run (x : Env r) (n : ℕ) (u : List (Fin 2)) :
    factors x (List.replicate n 0 ++ 0 :: u) =
      run [repeater (x 0)] n ++ factors x (0 :: u) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have hs : ∀ l : List (Fin 2), l ≠ [] → l.head? = some 0 →
        factors x (0 :: l) = repeater (x 0) :: factors x l := by
      rintro (_ | ⟨a, l⟩) h ha
      · contradiction
      · obtain rfl : a = 0 := Option.some.inj ha
        rfl
    rw [hs _ (by simp) (by cases n <;> simp [List.replicate_succ]), ih]
    simp [run, List.replicate_succ]

private theorem factors_extreme (x : Env r) (u : List (Fin 2)) :
    factors x (0 :: 1 :: 0 :: 0 :: u) = debris (x 0) (x 1) ++ factors x (0 :: u) := rfl

-- The block word of `0` and `0 1 0` starts with `0`, if there is a run and all exponents are
-- positive.
private theorem core_starts (ns : List ℕ) (h : ns ≠ []) (hn : ∀ n ∈ ns, 1 ≤ n) :
    ∃ v, Markers.core ns = 0 :: v := by
  cases ns with
  | nil => contradiction
  | cons n ns =>
    have hp := hn n List.mem_cons_self
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    cases ns <;> simp [Markers.core, blockWord, run, List.replicate_succ]

-- Under the same conditions it ends with `0`.
private theorem core_ends (ns : List ℕ) (h : ns ≠ []) (hn : ∀ n ∈ ns, 1 ≤ n) :
    ∃ v, Markers.core ns = v ++ [0] := by
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    cases ns with
    | nil =>
      have hp := hn n List.mem_cons_self
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      exact ⟨List.replicate n 0, by simp [Markers.core, blockWord, run, List.replicate_succ']⟩
    | cons m ns =>
      obtain ⟨v, hv⟩ := ih (List.cons_ne_nil _ _) (fun n hn' => hn n (List.mem_cons_of_mem _ hn'))
      refine ⟨List.replicate n 0 ++ [0, 1, 0] ++ v, ?_⟩
      rw [show Markers.core (n :: m :: ns) =
        List.replicate n 0 ++ [0, 1, 0] ++ Markers.core (m :: ns) by
          simp [Markers.core, blockWord, run], hv]
      simp only [List.append_assoc]

-- The blocks of such a block word before a letter `0`.
private theorem factors_core (x : Env r) (ns : List ℕ) (hn : ∀ n ∈ ns, 1 ≤ n)
    (u : List (Fin 2)) :
    factors x (Markers.core ns ++ 0 :: u) = mask x ns ++ factors x (0 :: u) := by
  induction ns with
  | nil => simp [Markers.core, blockWord, mask]
  | cons n ns ih =>
    cases ns with
    | nil =>
      rw [show Markers.core [n] = List.replicate n 0 by simp [Markers.core, blockWord, run]]
      exact factors_run _ _ _
    | cons m ns =>
      have htail := fun t ht => hn t (List.mem_cons_of_mem n ht)
      obtain ⟨v, hv⟩ := core_starts (m :: ns) (List.cons_ne_nil _ _) htail
      have ht := ih htail
      rw [hv, List.cons_append] at ht
      rw [show Markers.core (n :: m :: ns) =
        List.replicate n 0 ++ [0, 1, 0] ++ Markers.core (m :: ns) by
          simp [Markers.core, blockWord, run], hv]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [factors_run, factors_extreme, ht]
      simp only [mask, blockWord, List.append_assoc]

private theorem mask_length (x : Env r) (ns : List ℕ) :
    (mask x ns).length = (Markers.core ns).length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => simp [mask, Markers.core, blockWord, run_length]
    | cons m ns =>
      simp only [mask, Markers.core, blockWord, List.length_append, run_length] at ih ⊢
      rw [ih]; rfl

private theorem mask_flatten (x : Env r) (ns : List ℕ) :
    (mask x ns).flatten = blockWord (repeater (x 0)) (debris (x 0) (x 1)).flatten ns := by
  have h (n : ℕ) : (run [repeater (x 0)] n).flatten = run (repeater (x 0)) n := by
    simp [run]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => exact h n
    | cons m ns =>
      rw [mask, blockWord, List.flatten_append, List.flatten_append, h, ← mask, ih, blockWord]

-- The blocks of `0`, a block word, and a word that starts with `0`.
private theorem split_blocks (x : Env r) (ns : List ℕ) (h : ns ≠ [])
    (hn : ∀ n ∈ ns, 1 ≤ n) (u : List (Fin 2)) :
    trimSeq 0 (([0] ++ Markers.core ns ++ 0 :: u).map (baseOf x)) =
      [trim (x 0) 0 (j (x 0))] ++ mask x ns ++ factors x (0 :: u) := by
  have h₁ := factors_core x ns hn u
  obtain ⟨v, hv⟩ := core_starts ns h hn
  rw [hv, List.cons_append] at h₁
  rw [List.append_assoc, hv, List.cons_append, List.append_assoc]
  exact congrArg (List.cons (trim (x 0) 0 (j (x 0)))) h₁

/-! ### Common anchors -/

-- A bound for the lengths of the blocks.
def vol (x : Env r) := norm (x 0) + norm (x 1) + 1
-- A bound for the lengths of the runs and of the two ends.
def radius (x : Env r) (n : ℕ) := (n + 10) * vol x
-- The position `q` is the start of the `i`-th block of `W`, between two letters `0`.
private def mark (x : Env r) (W : List (Fin 2)) (q i : ℕ) : Prop :=
  0 < i ∧ W[i - 1]? = some 0 ∧ W[i]? = some 0 ∧
    q = (((trimSeq 0 (W.map (baseOf x))).take i).flatten).length

-- If all exponents in `l` are at least two, then a start in the block word of `repeater` and
-- `debris` gives a mark in `[0] ++ core l ++ u`, shifted by the length of the block of the first
-- `0`.
private theorem locate (x : Env r) (l : List ℕ) (u : List (Fin 2))
    (hn : ∀ n ∈ l, 2 ≤ n) (i : ℕ)
    (hi : starts (repeater (x 0)).length (debris (x 0) (x 1)).flatten.length l i) :
    ∃ k, mark x ([0] ++ Markers.core l ++ u) ((trim (x 0) 0 (j (x 0))).length + i) k := by
  obtain ⟨ns, tail, hs, h₁, hcore, hi⟩ := decode_anchor _ _ _ hn hi
  let a := [0] ++ Markers.core ns
  have ha : 0 < a.length := by simp [a]
  have hp : ∃ c, a = c ++ [0] := by
    obtain ⟨v, hv⟩ := core_ends ns hs h₁
    exact ⟨0 :: v, by simp [a, hv]⟩
  have he : [0] ++ Markers.core l ++ u = a ++ 0 :: (tail ++ u) := by
    simp [a, hcore]
  refine ⟨a.length, ha, ?_, ?_, ?_⟩
  · rw [he, List.getElem?_append_left (by omega)]
    obtain ⟨c, hc⟩ := hp
    rw [hc, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [he, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [he]
    have e := split_blocks x ns hs h₁ (tail ++ u)
    change trimSeq 0 ((a ++ 0 :: (tail ++ u)).map (baseOf x)) = _ at e
    have hlen : ([trim (x 0) 0 (j (x 0))] ++ mask x ns).length = a.length := by
      simp only [a, List.length_append, mask_length, List.length_singleton]
    rw [e, List.take_left' hlen, List.flatten_append, List.flatten_singleton, List.length_append,
      mask_flatten, hi]

-- Bounds for the lengths of the blocks.
private theorem lengths (x : Env r) (h : Positive (x 0) (x 1)) (b : Bool) :
    let A := x 0
    let B := x 1
    1 ≤ (repeater A).length ∧ (repeater A).length ≤ vol x ∧
      (debris A B).flatten.length ≤ 2 * vol x ∧
      (trim A 0 (j A)).length ≤ vol x ∧
      (factors x (tailPiece b)).flatten.length ≤ 2 * vol x := by
  intro A B
  have hne : 0 < norm A := Nat.pos_of_ne_zero (mt norm_eq_zero.mp h.1)
  have h₁ := (joinLen_small h.2.2.1).1
  change 24 * j A ≤ norm A at h₁
  have hv : vol x = norm A + norm B + 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [repeater, length_trim]; omega
  · rw [repeater, length_trim]; omega
  · simp only [debris, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
      length_trim]
    omega
  · rw [length_trim]; omega
  · change (trimSeq (j A) ((tailPiece b).map (baseOf x))).flatten.length ≤ 2 * vol x
    have hA : baseOf x 0 = A := rfl
    have hB : baseOf x 1 = B := rfl
    cases b <;> simp only [tailPiece, Bool.cond_true, Bool.cond_false, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, hA, hB, trimSeq, List.flatten_cons,
      List.flatten_nil, List.length_append, length_trim, List.length_nil] <;> omega

-- The reduced word of an entry is a code, and its anchors are marks.
private theorem coded (x : Env r) (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ)
    (hp : 6 * vol x + 3 ≤ p 0) (hp' : 0 < p 1) (l : ℕ) (hl : 2 ≤ l) (z : Fin 2) :
    ∃ C : Code (repeater (x 0)) (debris (x 0) (x 1)).flatten (radius x (p 0)),
      C.raw = (generic x p l z.val).toWord ∧ (∀ n ∈ C.runs, 6 * vol x + 1 ≤ n) ∧
      ∀ q, C.Anchor q → ∃ i, mark x (genLetters p l z) q i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p 0 by omega)
  have hb := gen_blocks hp' hl z
  rw [hm, Nat.add_comm 2] at hb
  obtain ⟨ns, b, hns, hn, hword⟩ := hb.decompose
  let R := repeater (x 0)
  let D := (debris (x 0) (x 1)).flatten
  let pre := trim (x 0) 0 (j (x 0))
  let post := (factors x (tailPiece b)).flatten
  let M := radius x (p 0)
  obtain ⟨hr, hr', hd, hl', ht⟩ := lengths x hx b
  change 1 ≤ R.length at hr
  change R.length ≤ vol x at hr'
  change D.length ≤ 2 * vol x at hd
  change pre.length ≤ vol x at hl'
  change post.length ≤ 2 * vol x at ht
  have hm' : M = p 0 * vol x + 10 * vol x := by unfold M radius; rw [Nat.add_mul]
  have hmin (n : ℕ) (h : n ∈ ns) : 6 * vol x + 1 ≤ n := by
    rcases hn _ h with h | h <;> omega
  have hlen (n : ℕ) (h : n ∈ ns) : 2 ≤ n := by
    have := hmin n h
    omega
  have hsize (n : ℕ) (h : n ∈ ns) : 1 ≤ n ∧ 2 * (R.length + D.length) ≤ n * R.length ∧
      n * R.length + R.length + D.length ≤ M := by
    have h₁ := hmin n h
    have h₂ := Nat.le_mul_of_pos_right n hr
    have h₃ : n ≤ p 0 := by rcases hn _ h with he | he <;> omega
    have h₄ := Nat.mul_le_mul h₃ hr'
    omega
  let C : Code R D M := ⟨pre, post, ns, by omega, by omega, by omega, hsize⟩
  refine ⟨C, ?_, hmin, ?_⟩
  · rw [generic_toWord hx, hword]
    have e := split_blocks x ns hns (fun n h => (hsize n h).1) (1 :: (bif b then [0] else []))
    change trimSeq 0 (([0] ++ Markers.core ns ++ tailPiece b).map (baseOf x)) = _ at e
    rw [e, List.flatten_append, List.flatten_append, List.flatten_singleton, mask_flatten]
    rfl
  · rintro _ ⟨i, hi, rfl⟩
    rw [hword]
    exact locate x ns _ hlen i hi

-- A long word `W` that occurs in an entry does not occur inverted, and it has two indices near its
-- ends which are marks in all its occurrences.
private theorem common_marks {d : FreeGroup (Fin r)} {x : Env r}
    (hx : SmallBase d x) (p : ℕ → ℕ) (hp : 6 * vol x + 3 ≤ p 0) (hp' : 0 < p 1)
    (l : ℕ) (hl : 2 ≤ l) (W : List (Fin r × Bool)) (hw : 12 * radius x (p 0) + 1 ≤ W.length)
    (hocc : ∃ z : Fin 2, ∃ s, At (generic x p l z.val).toWord s W) :
    (∀ z : Fin 2, ∀ s, ¬ At (generic x p l z.val).toWord s (FreeGroup.invRev W)) ∧
    ∃ q₁ q₂, 1 ≤ q₁ ∧ q₁ ≤ 4 * radius x (p 0) ∧ q₁ < q₂ ∧ q₂ + 1 ≤ W.length ∧
      W.length ≤ q₂ + 4 * radius x (p 0) ∧
      ∀ z : Fin 2, ∀ s, At (generic x p l z.val).toWord s W → ∃ i₁ i₂,
        mark x (genLetters p l z) (s + q₁) i₁ ∧ mark x (genLetters p l z) (s + q₂) i₂ := by
  have hpos : Positive (x 0) (x 1) := hx.2.2
  choose C hraw hmin hmark using coded x hpos p hp hp' l hl
  obtain ⟨hr, hn⟩ := noncommute hpos hx.2.1
  obtain ⟨z, s, hs⟩ := hocc
  rw [← hraw z] at hs
  have H : 0 < radius x (p 0) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  constructor
  · intro k t ht
    rw [← hraw k] at ht
    refine Code.no_inverse (C z) (C k) hr ?_ (hmin z) hs ht hw
    obtain ⟨h₁, h₂, h₃, _⟩ := lengths x hpos false
    have hu := Nat.le_mul_of_pos_right (6 * vol x) h₁
    omega
  · obtain ⟨i, j, hi, hi', hij, hj, hj', h⟩ := (C z).common hn hs hw
    refine ⟨i, j, by omega, by omega, hij, by omega, hj', fun k t ht => ?_⟩
    rw [← hraw k] at ht
    obtain ⟨ha, hb⟩ := h (C k) t ht
    obtain ⟨m, hm⟩ := hmark k _ ha
    obtain ⟨n, hnn⟩ := hmark k _ hb
    exact ⟨m, n, hm, hnn⟩

-- If `x 0` and `x 1` do not commute, then different words in `0` and `1` have different values.
private theorem eval_injective {x : Env r} (hx : ¬ Commute (x 0) (x 1))
    {L M : List (Fin 2)} (h : (L.map (baseOf x)).prod = (M.map (baseOf x)).prod) : L = M := by
  let encode := fun L : List (Fin 2) => L.map fun c => (c, true)
  have hread (u : List (Fin 2)) : FreeGroup.lift ![x 0, x 1] (FreeGroup.mk (encode u)) =
      (u.map (baseOf x)).prod := by
    simp only [FreeGroup.lift_mk, encode, List.map_map, Function.comp_def, Bool.cond_true]
    congr 1
    apply List.map_congr_left
    intro c _
    fin_cases c <;> rfl
  have hred (u : List (Fin 2)) : FreeGroup.IsReduced (encode u) := by
    induction u with
    | nil => exact .nil
    | cons a u ih =>
      cases u with
      | nil => exact .singleton
      | cons b l => exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, ih⟩
  have he := lift_pair_injective hx ((hread L).trans (h.trans (hread M).symm))
  have ht := congrArg FreeGroup.toWord he
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hred L).reduce_eq, (hred M).reduce_eq] at ht
  simpa [encode, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) ht

private theorem take_two {α : Type} (W : List α) {i j : ℕ} (hi : i ≤ j) :
    W.take j = W.take i ++ (W.drop i).take (j - i) := by
  rw [← List.take_add, Nat.add_sub_cancel' hi]

private theorem occ_at {x : Env r} {p : ℕ → ℕ} {l : ℕ} {j : Fin 2} {s : ℕ}
    {W : List (Fin r × Bool)} (h : Occ x p l j s W) : At (generic x p l j.val).toWord s W := by
  refine ⟨h.1, fun i hi => ?_⟩
  have he := congrArg (fun u => u[i]?) h.2
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at he
  exact he

-- The value of the letters before a canonical position.
private theorem canonical_val {x : Env r} (hx : Positive (x 0) (x 1))
    {p : ℕ → ℕ} {l : ℕ} {j : Fin 2} {q i : ℕ} (h : Canonical x p l j q i) :
    FreeGroup.mk ((raw x p l j).take q) =
      ((genLetters p l j).take i |>.map (baseOf x)).prod * res (x 0) (joinLen (x 0) (x 0)) := by
  rw [← ptVal_canonical hx h]
  simp only [ptVal, ptRes, List.getD_eq_getElem?_getD, List.getElem?_map, h.2.2.1,
    Option.map_some, Option.getD_some]
  rfl

-- The value of the letters between two canonical positions.
private theorem middle_val {x : Env r} (hx : Positive (x 0) (x 1))
    {p : ℕ → ℕ} {l : ℕ} {j : Fin 2} {s i₁ i₂ q₁ q₂ : ℕ} {W : List (Fin r × Bool)}
    (ho : Occ x p l j s W) (h₁ : Canonical x p l j (s + q₁) i₁)
    (h₂ : Canonical x p l j (s + q₂) i₂) (hle : q₁ < q₂) (hbound : q₂ ≤ W.length) :
    let c := res (x 0) (joinLen (x 0) (x 0))
    i₁ ≤ i₂ ∧ ((((genLetters p l j).drop i₁).take (i₂ - i₁)).map (baseOf x)).prod =
      c * FreeGroup.mk ((W.drop q₁).take (q₂ - q₁)) * c⁻¹ := by
  intro c
  have hle' : i₁ ≤ i₂ := by
    by_contra! hb
    have hi : i₁ < (genLetters p l j).length := by
      by_contra! hn
      have hh := h₁.2.2.1
      rw [List.getElem?_eq_none hn] at hh
      contradiction
    have hm := blockStart_mono hx p l j hb.le hi.le
    rw [← h₁.2.2.2, ← h₂.2.2.2] at hm
    omega
  refine ⟨hle', ?_⟩
  have hprod : FreeGroup.mk ((raw x p l j).take (s + q₂)) =
      FreeGroup.mk ((raw x p l j).take (s + q₁)) * FreeGroup.mk ((W.drop q₁).take (q₂ - q₁)) := by
    have he (q : ℕ) (hq : q ≤ W.length) :
        (raw x p l j).take (s + q) = (raw x p l j).take s ++ W.take q := by
      rw [List.take_add]
      exact congrArg ((raw x p l j).take s ++ ·) (by
        simpa only [List.take_take, min_eq_left hq, min_eq_right hq] using
          congrArg (List.take q) ho.2)
    rw [he _ hbound, he _ (hle.le.trans hbound), take_two W hle.le, FreeGroup.mul_mk,
      List.append_assoc]
  rw [canonical_val hx h₁, canonical_val hx h₂, take_two (genLetters p l j) hle',
    List.map_append, List.prod_append, mul_assoc, mul_assoc, mul_left_cancel_iff] at hprod
  unfold c
  rw [← hprod, mul_inv_cancel_right]

-- **Anchors.** At a solution whose entries do not commute and have little cancellation, if the
-- first exponent is large and the second is positive, then long words have anchors after two twists
-- or more.
theorem raw_anchors_of_powers {d : FreeGroup (Fin r)} {x : Env r}
    (hx : SmallBase d x) (p : ℕ → ℕ) (hp : 6 * vol x + 3 ≤ p 0) (hp' : 0 < p 1)
    (l : ℕ) (hl : 2 ≤ l) (E T : ℕ) (hE : 4 * radius x (p 0) ≤ E) (hT : 4 * E ≤ T) :
    RawAnchors x p l E T := by
  intro W hw occ
  have hp₀ : 0 < radius x (p 0) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hx' : Positive (x 0) (x 1) := hx.2.2
  obtain ⟨j, s, hs⟩ := occ
  obtain ⟨hinv, q₁, q₂, hl₁, hu₁, hq, hl₂, hu₂, ha⟩ :=
    common_marks hx p hp hp' l hl W (by omega) ⟨j, s, occ_at hs⟩
  refine ⟨fun j' s' ho => hinv j' s' (occ_at ho), q₁, q₂, ?_⟩
  obtain ⟨u, v, h₁, h₂⟩ := ha j s (occ_at hs)
  have hv := middle_val hx' hs (i₁ := u) (i₂ := v) (q₁ := q₁) (q₂ := q₂) h₁ h₂ hq (by omega)
  refine ⟨((genLetters p l j).drop u).take (v - u), hl₁, hu₁.trans hE, hq.le, hl₂,
    by omega, fun z t ht => ?_⟩
  obtain ⟨a, b, h₃, h₄⟩ := ha z t (occ_at ht)
  have he := middle_val hx' ht (i₁ := a) (i₂ := b) (q₁ := q₁) (q₂ := q₂) h₃ h₄ hq (by omega)
  exact ⟨a, b, he.1, h₃, h₄, eval_injective hx.2.1 (he.2.trans hv.2.symm)⟩

end Marking

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
