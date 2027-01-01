/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCompleteResearchProgramDefs
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage

/-!
# VERTEX COVER reduces to MINIMUM COMPLETE RESEARCH PROGRAM

Use a two-level order. For each vertex `i`, put `i` and a leaf under a common cap. For each
edge, put its two endpoints below an edge problem. A cover pays for both lower problems at
its vertices (HARD) and just the cap (EASY) elsewhere. Conversely, every leaf costs one
selection among the leaf and its cap. The remaining selections give a cover, charging a
selected edge problem to one of its endpoints.

We use the checked graph parser and edge-list conversion from DENSEST k-SUBGRAPH. All new
computations on bit strings are built from polynomial-time operations, including a bounded
iteration that emits one block per vertex or edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open BitstringEncoding ComplexityTheory

/-- Given `n`, an endpoint list `es` and `k`, the instance has `3n + |es|` problems and
budget `n + k`. List `(i, 2n + i)` and `(n + i, 2n + i)` for `i = 0, …, n - 1`, then
`(u, 3n + j)` and `(v, 3n + j)` for each entry `(u, v)` in order, numbering entries from
`j = 0`. Endpoints are copied without a range check. -/
@[expose] public def coverProgram (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    MinimumCompleteResearchProgramInstance :=
  (3 * n + es.length,
    ((List.range n).flatMap fun i => [(i, 2 * n + i), (n + i, 2 * n + i)]) ++
    ((List.range es.length).flatMap fun j =>
      let e := es.getD j (0, 0)
      [(e.1, 3 * n + j), (e.2, 3 * n + j)]), n + k)

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private theorem pair_iff {a b : ℕ} : (a, b) ∈ (coverProgram n es k).2.1 ↔
    (∃ i < n, (a = i ∨ a = n + i) ∧ b = 2 * n + i) ∨
    (∃ j < es.length, (a = (es.getD j (0, 0)).1 ∨ a = (es.getD j (0, 0)).2) ∧
      b = 3 * n + j) := by
  simp only [coverProgram, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, or_and_right]

private theorem wellFormed_coverProgram (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (coverProgram n es k) := by
  have bounds {a b : ℕ} (h : (a, b) ∈ (coverProgram n es k).2.1) :
      a < 2 * n ∧ 2 * n ≤ b ∧ b < 3 * n + es.length := by
    rcases pair_iff.mp h with ⟨i, hi, ha, rfl⟩ | ⟨j, hj, ha, rfl⟩
    · omega
    · rw [List.getD_eq_getElem _ _ hj] at ha
      have := hb _ (List.getElem_mem hj)
      omega
  constructor
  · rintro ⟨a, b⟩ h
    have := bounds h
    change a < 3 * n + es.length ∧ b < 3 * n + es.length
    omega
  · exact { irrefl := fun _ h => (bounds h).1.not_ge (bounds h).2.1
            trans := fun _ _ _ h g => False.elim ((bounds g).1.not_ge (bounds h).2.1) }

private theorem feasible_of_cover (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (s : Finset ℕ) (hs : s.card ≤ k) (hc : ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s) :
    MinimumCompleteResearchProgramFeasible (coverProgram n es k) := by
  classical
  let I := coverProgram n es k
  let base (i : ℕ) := if i ∈ s then n + i else 2 * n + i
  let picks := (Finset.range n).image base ∪ (s ∩ Finset.range n)
  let X := picks.preimage (Fin.val : Fin I.1 → ℕ) Fin.val_injective.injOn
  have size : X.card ≤ n + k := by
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range n).le)
        ((Finset.card_le_card Finset.inter_subset_left).trans hs)))
  have vertex {i : ℕ} (hi : i < n) (h : i ∈ s) : i ∈ picks :=
    Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, Finset.mem_range.mpr hi⟩)
  have extra {i : ℕ} (hi : i < n) : base i ∈ picks :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  refine ⟨X, size, fun a => decide (a.val < 2 * n), fun y => ⟨?_, ?_⟩⟩
  · have hard (a : ℕ) (ha : a < 2 * n) (hp : a ∈ picks)
        (hy : a = y.val ∨ (a, y.val) ∈ I.2.1) :
        ForcedHard I X (fun x => decide (x.val < 2 * n)) y :=
      ⟨⟨a, by change a < 3 * n + es.length; omega⟩, Finset.mem_preimage.mpr hp,
        decide_eq_true ha, hy.imp_left Fin.ext⟩
    have hy : y.val < 3 * n + es.length := y.isLt
    by_cases he : 3 * n ≤ y.val
    · let j := y.val - 3 * n
      have hj : j < es.length := by unfold j; omega
      have hm : es.getD j (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
      obtain ⟨hu, hv⟩ := hb _ hm
      left
      rcases hc _ hm with h | h
      · exact hard _ (by omega) (vertex hu h)
          (.inr (pair_iff.mpr (.inr ⟨j, hj, .inl rfl, (Nat.add_sub_of_le he).symm⟩)))
      · exact hard _ (by omega) (vertex hv h)
          (.inr (pair_iff.mpr (.inr ⟨j, hj, .inr rfl, (Nat.add_sub_of_le he).symm⟩)))
    · obtain ⟨i, hi, hi'⟩ : ∃ i < n, y.val = i ∨ y.val = n + i ∨ y.val = 2 * n + i := by
        by_cases h : y.val < n
        · exact ⟨_, h, .inl rfl⟩
        by_cases h' : y.val < 2 * n
        · exact ⟨y.val - n, by omega, by omega⟩
        exact ⟨y.val - 2 * n, by omega, by omega⟩
      have hp := extra hi
      by_cases h : i ∈ s
      · left
        simp only [base, h, ↓reduceIte] at hp
        rcases hi' with h' | h' | h'
        · exact hard i (by omega) (vertex hi h) (.inl h'.symm)
        · exact hard (n + i) (by omega) hp (.inl h'.symm)
        · exact hard i (by omega) (vertex hi h) (.inr (pair_iff.mpr (.inl ⟨i, hi, .inl rfl, h'⟩)))
      · right
        simp only [base, h, ↓reduceIte] at hp
        refine ⟨⟨2 * n + i, by change 2 * n + i < 3 * n + es.length; omega⟩,
          Finset.mem_preimage.mpr hp, decide_eq_false (by dsimp; omega), ?_⟩
        rcases hi' with h' | h' | h'
        · exact .inr (pair_iff.mpr (.inl ⟨i, hi, .inl h', rfl⟩))
        · exact .inr (pair_iff.mpr (.inl ⟨i, hi, .inr h', rfl⟩))
        · exact .inl (Fin.ext h')
  · rintro ⟨⟨a, ha, hla, hay⟩, b, hb', hlb, hyb⟩
    have hab : Lt I a b := by
      rcases hay with rfl | hay <;> rcases hyb with rfl | hyb
      · exact absurd (hla.symm.trans hlb) (by decide)
      · exact hyb
      · exact hay
      · exact (wellFormed_coverProgram (k := k) hb).2.trans _ _ _ hay hyb
    -- A chosen cap can only sit over an unchosen vertex and an unchosen leaf.
    have ha' := Finset.mem_preimage.mp ha
    have hb'' := Finset.mem_preimage.mp hb'
    simp only [picks, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_inter, base] at ha' hb''
    have hhigh : ¬ b.val < 2 * n := of_decide_eq_false hlb
    rcases hb'' with ⟨i, hi, hbi⟩ | hbi
    · split at hbi
      · omega
      next hnot =>
        rcases pair_iff.mp hab with ⟨j, hj, hj', hj''⟩ | ⟨j, _, _, hj⟩
        · rcases ha' with ⟨l, hl, hla'⟩ | h
          · split at hla'
            next h => exact hnot ((show l = i by omega) ▸ h)
            · omega
          · exact hnot ((show a.val = i by omega) ▸ h.1)
        · omega
    · omega

private theorem cover_of_feasible (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : MinimumCompleteResearchProgramFeasible (coverProgram n es k)) :
    ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  obtain ⟨X, hX, c, hc⟩ := h
  change X.card ≤ n + k at hX
  let I := coverProgram n es k
  have reach (y : ℕ) (hy : y < 3 * n + es.length) :
      ∃ x ∈ X, x.val = y ∨ (x.val, y) ∈ I.2.1 ∨ (y, x.val) ∈ I.2.1 := by
    rcases (hc ⟨y, hy⟩).1 with ⟨x, hx, _, hx'⟩ | ⟨x, hx, _, hx'⟩
    · exact ⟨x, hx, hx'.imp (congrArg Fin.val) Or.inl⟩
    · exact ⟨x, hx, hx'.imp (fun e => congrArg Fin.val e.symm) Or.inr⟩
  let reserved (x : Fin I.1) := n ≤ x.val ∧ x.val < 3 * n
  have cost : n ≤ (X.filter reserved).card := by
    let index (x : Fin I.1) := if x.val < 2 * n then x.val - n else x.val - 2 * n
    suffices Finset.range n ⊆ (X.filter reserved).image index by
      simpa using (Finset.card_le_card this).trans Finset.card_image_le
    intro i hi
    replace hi := Finset.mem_range.mp hi
    obtain ⟨x, hx, h⟩ := reach (n + i) (by omega)
    have h' : x.val = n + i ∨ x.val = 2 * n + i := by
      rcases h with h | h | h
      · exact Or.inl h
      · rcases pair_iff.mp h with ⟨j, _, _, hj⟩ | ⟨j, _, _, hj⟩ <;> omega
      · rcases pair_iff.mp h with ⟨j, hj, ha, hb'⟩ | ⟨j, hj, ha, _⟩
        · omega
        · rw [List.getD_eq_getElem _ _ hj] at ha
          have := hb _ (List.getElem_mem hj)
          omega
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by unfold reserved; omega⟩,
      by unfold index; split <;> omega⟩
  let charge (x : Fin I.1) := if x.val < n then x.val else (es.getD (x.val - 3 * n) (0, 0)).1
  refine ⟨(X.filter (fun x => ¬ reserved x)).image charge, Finset.card_image_le.trans ?_, ?_⟩
  · apply Nat.le_of_add_le_add_left (a := n)
    exact (Nat.add_le_add_right cost _).trans
      ((Finset.card_filter_add_card_filter_not (s := X) reserved).le.trans hX)
  · intro e he
    obtain ⟨hu, hv⟩ := hb _ he
    obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp he
    have heq : es.getD j (0, 0) = e := (List.getD_eq_getElem _ _ hj).trans hj'
    obtain ⟨x, hx, h⟩ := reach (3 * n + j) (by omega)
    have pick (hn : ¬ reserved x) (ha : charge x = e.1 ∨ charge x = e.2) :
        e.1 ∈ (X.filter (fun x => ¬ reserved x)).image charge ∨
        e.2 ∈ (X.filter (fun x => ¬ reserved x)).image charge := by
      have hm : charge x ∈ (X.filter (fun x => ¬ reserved x)).image charge :=
        Finset.mem_image_of_mem charge (Finset.mem_filter.mpr ⟨hx, hn⟩)
      rcases ha with ha | ha
      · exact Or.inl (ha ▸ hm)
      · exact Or.inr (ha ▸ hm)
    rcases h with h | h | h
    · apply pick (by unfold reserved; omega)
      left
      simp [charge, h, List.getElem?_eq_getElem hj, hj', show ¬ 3 * n + j < n by omega]
    · rcases pair_iff.mp h with ⟨l, hl, _, h⟩ | ⟨l, hl, ha, h⟩
      · omega
      · rw [show l = j by omega, heq] at ha
        exact pick (by unfold reserved; omega) (by simpa [charge, show x.val < n by omega] using ha)
    · rcases pair_iff.mp h with ⟨l, hl, ha, _⟩ | ⟨l, hl, ha, _⟩
      · omega
      · rw [List.getD_eq_getElem _ _ hl] at ha
        have := hb _ (List.getElem_mem hl)
        omega

private theorem encoded_iff {bits : List Bool} (hl : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) = true ↔
      minimumCompleteResearchProgramDec
        (bitEncode (coverProgram n (edgesOfBits n bits) k)) = true := by
  classical
  have hb : ∀ e ∈ edgesOfBits n bits, e.1 < n ∧ e.2 < n := fun _ he =>
    ⟨(edge_increasing he).1.trans (edge_increasing he).2, (edge_increasing he).2⟩
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
  simp only [minimumCompleteResearchProgramDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (wellFormed_coverProgram hb)]
  constructor
  · rintro ⟨s, rfl, hc⟩
    refine feasible_of_cover hb (s.image Fin.val) Finset.card_image_le ?_
    rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := edge_increasing he
    have hadj : (toGraph n bits).Adj ⟨u, huv.trans hv⟩ ⟨v, hv⟩ :=
      ⟨fun h => huv.ne (congrArg Fin.val h), (mem_edges hl huv hv).mp he⟩
    exact (hc hadj).imp (fun h => Finset.mem_image_of_mem _ h)
      (fun h => Finset.mem_image_of_mem _ h)
  · intro h
    obtain ⟨s, hs, hc⟩ := cover_of_feasible hb h
    let t := s.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have ht : t.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨u, htu, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ht
      (by simpa using hk : k ≤ (Finset.univ : Finset (Fin n)).card)
    have hit (i j : Fin n) (hij : i.val < j.val) (ha : adjBits n bits i j = true) :
        i ∈ u ∨ j ∈ u := by
      have hm := hc (i.val, j.val) ((mem_edges hl hij j.isLt).mpr ha)
      exact hm.imp (fun h => htu (Finset.mem_preimage.mpr h))
        (fun h => htu (Finset.mem_preimage.mpr h))
    refine ⟨u, hu, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne (fun h => hij.1 (Fin.ext h)) with h | h
    · exact hit i j h hij.2
    · exact (hit j i h (by rw [adjBits_comm]; exact hij.2)).symm

/-- On a VERTEX COVER encoding with `n` vertices, the right number of pair bits and `k ≤ n`,
return the canonical encoding of `coverProgram` using the true pairs in encoding order.
On all other bit strings return the empty string. -/
@[expose] public def vertexCoverMap (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (coverProgram n (edgesOfBits n bits) k)
    else []
  | none => []

/-- On every bit string, including malformed ones, VERTEX COVER gives the same answer as
MINIMUM COMPLETE RESEARCH PROGRAM on its image under `vertexCoverMap`. -/
public theorem vertexCoverDec_eq_program (x : List Bool) :
    vertexCoverDec x = minimumCompleteResearchProgramDec (vertexCoverMap x) := by
  have hempty : minimumCompleteResearchProgramDec [] = false := rfl
  cases hd : decodeKG x with
  | none =>
    rw [vertexCoverMap, hd, hempty]
    exact kgDec_of_decodeKG_eq_none hd
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    simp only [vertexCoverMap, hd]
    rw [decodeKG_eq_some_iff.mp hd]
    apply Bool.eq_iff_iff.mpr
    split
    next h => exact encoded_iff h.1 h.2
    next h =>
      rw [hempty, vertexCoverDec, kgDec_encodeKG_eq_true]
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨hl, s, rfl, _⟩
      exact h ⟨hl, by simpa using Finset.card_le_univ s⟩

/-! ### Emitting polynomially many blocks -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The loop counts down in unary and prepends one block at a time. If the block at counter
-- length `m` has length at most `p(L)` for `L = |delimit x| + m`, then decreasing the
-- counter from `m + 1` to `m` frees at least that much padding: (L+1)p(L+1) ≥ Lp(L) + p(L).
-- The length guard makes the step nonexpanding even on strings not encoding loop states.
private theorem polyBlocksUpTo {count : Bits → Bits} (hc : IsPolyTime count)
    (f : Bits → ℕ → Bits)
    (hf : ∀ {x i : Bits → Bits}, IsPolyTime x → IsPolyTime i →
      IsPolyTime (fun t => f (x t) (i t).length)) :
    IsPolyTime (fun x => (List.range (count x).length).flatMap (f x)) := by
  have hid : IsPolyTime (fun t : Bits => t) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  obtain ⟨p, hp⟩ := (hf polyFirstFrame polyAfterFrame).length_bound
  let pad (x i : Bits) := List.replicate
    ((Polynomial.X * p).eval (delimit x ++ i).length) false
  let state (x i out : Bits) :=
    delimit x ++ (delimit i ++ (delimit (pad x i) ++ out))
  have build {x i out : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i)
      (ho : IsPolyTime out) : IsPolyTime (fun t => state (x t) (i t) (out t)) :=
    polyPack hx (polyPack hi (polyPack ((polyPack hx hi).comp (polySize _)) ho))
  let ctr (t : Bits) := firstFrame (afterFrame t)
  let output (t : Bits) := afterFrame (afterFrame (afterFrame t))
  let next (t : Bits) := state (firstFrame t) (ctr t).tail
    (f (firstFrame t) (ctr t).tail.length ++ output t)
  let step (t : Bits) := if (ctr t).isEmpty then t else
    if decide ((next t).length ≤ t.length) then next t else t
  have hi : IsPolyTime ctr := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hn : IsPolyTime next := build polyFirstFrame (hi.comp polyTail)
    (polyAppend (hf polyFirstFrame (hi.comp polyTail)) ho)
  have hstep : IsPolyTime step := polyIte (hi.comp polyIsEmpty) hid
    (polyIte ((polyPair hid hn).comp polyLengthLe) hn hid)
  have hloop := hstep.iterate 0 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · exact le_rfl
    split
    next h => exact Nat.mul_le_mul_left _ (of_decide_eq_true h)
    · exact le_rfl)
  have advance (x i out : Bits) (b : Bool) :
      step (state x (b :: i) out) = state x i (f x i.length ++ out) := by
    have h := hp (delimit x ++ i)
    simp only [firstFrame_delimit, afterFrame_delimit] at h
    have budget := Nat.mul_le_mul_left ((delimit x ++ i).length + 1)
      (TM2Composition.eval_mono p (Nat.le_succ (delimit x ++ i).length))
    rw [Nat.add_mul, one_mul] at budget
    have len : (state x i (f x i.length ++ out)).length ≤ (state x (b :: i) out).length := by
      simp only [state, pad, List.length_append, length_delimit, List.length_cons,
        List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X, Nat.succ_eq_add_one,
        ← Nat.add_assoc] at h budget ⊢
      omega
    have hn' : next (state x (b :: i) out) = state x i (f x i.length ++ out) := by
      simp only [next, output, ctr, state, firstFrame_delimit, afterFrame_delimit, List.tail_cons]
    unfold step
    rw [hn', decide_eq_true len]
    simp [ctr, state]
  have run (x i out : Bits) (r : ℕ) (hr : i.length ≤ r) :
      output (step^[r] (state x i out)) = (List.range i.length).flatMap (f x) ++ out := by
    induction i generalizing r out with
    | nil =>
      have hfix : step (state x [] out) = state x [] out := by simp [step, ctr, state]
      rw [Function.iterate_fixed hfix]
      simp [output, state]
    | cons b i ih =>
      cases r with
      | zero => simp at hr
      | succ r =>
        rw [Function.iterate_succ_apply, advance, ih _ r (by simpa using hr)]
        simp [List.range_succ, List.flatMap_append, List.append_assoc]
  have hstart := build hid hc (polyConst [])
  convert (hstart.comp hloop).comp ho using 2 with x
  simp only [Function.comp_apply]
  rw [run, List.append_nil]
  simp only [state, length_bitEncode_bits, List.length_append, length_delimit]
  omega

/-! ### Assembling the canonical encoding -/

open Computability (encodeNat decode_encodeNat)

-- Emit the two order pairs which share upper problem `c`, given three binary labels.
private def forkCode (a b c : Bits) : Bits :=
  delimit (delimit a ++ c) ++ delimit (delimit b ++ c)

private def assemble (ns es ks : Bits) : Bits :=
  let n := ns.length
  let m := (marks [false] es).length
  let caps := (List.range n).flatMap fun i =>
    forkCode (encodeNat i) (encodeNat (n + i)) (encodeNat (2 * n + i))
  let edges := (List.range m).flatMap fun j =>
    let e := frameAt (encodeNat j) es
    forkCode (firstFrame e) (afterFrame e) (encodeNat (3 * n + j))
  delimit (encodeNat (3 * n + m)) ++ (delimit (caps ++ edges) ++ encodeNat (n + ks.length))

private theorem assemble_encode (ns ks : Bits) (es : List (ℕ × ℕ)) :
    assemble ns (bitEncode es) ks = bitEncode (coverProgram ns.length es ks.length) := by
  have hm : (marks [false] (bitEncode es)).length = es.length := by
    change (marks [false] ((es.map bitEncode).map delimit).flatten).length = _
    rw [marks_frames, List.flatten_replicate_singleton, List.length_replicate, List.length_map]
  have he (j : ℕ) (hj : j < es.length) :
      frameAt (encodeNat j) (bitEncode es) = bitEncode (es.getD j (0, 0)) := by
    change frameAt (encodeNat j) ((es.map bitEncode).map delimit).flatten = _
    rw [frameAt, undelimitBlocks_flatten_delimit]
    simp only [decode_encodeNat, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show j < (es.map bitEncode).length by simpa using hj),
      List.getElem_map]
  let ps := (coverProgram ns.length es ks.length).2.1
  change assemble ns (bitEncode es) ks = delimit (encodeNat (3 * ns.length + es.length)) ++
    (delimit (bitEncode ps) ++ encodeNat (ns.length + ks.length))
  unfold assemble
  rw [hm]
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap ps]
  dsimp only [ps, coverProgram]
  rw [List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
  congr 4
  · apply List.flatMap_congr
    intro i _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  · apply List.flatMap_congr
    intro j hj
    rw [he j (List.mem_range.mp hj)]
    have hp (p : ℕ × ℕ) : bitEncode p = delimit (encodeNat p.1) ++ encodeNat p.2 := rfl
    simp only [hp, firstFrame_delimit, afterFrame_delimit, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, forkCode]

private theorem polyAssemble {ns es ks : Bits → Bits} (hn : IsPolyTime ns) (he : IsPolyTime es)
    (hk : IsPolyTime ks) : IsPolyTime (fun t => assemble (ns t) (es t) (ks t)) := by
  have num {x : Bits → Bits} (hx : IsPolyTime x) :
      IsPolyTime (fun t => encodeNat (x t).length) := by
    have h := (hx.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
    have hd (l : Bits) : firstFrame (delimit l) = l := by simpa using firstFrame_delimit l []
    simpa only [Function.comp_def, hd] using h
  have plus {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime (fun t => encodeNat ((x t).length + (y t).length)) := by
    simpa only [List.length_append] using num (polyAppend hx hy)
  have offset (d : ℕ) {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime (fun t => encodeNat (d * (x t).length + (y t).length)) := by
    convert plus (hx.comp (polySize (Polynomial.C d * Polynomial.X))) hy using 2 with t
    simp only [Function.comp_apply, List.length_replicate]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have fork {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
      IsPolyTime (fun t => forkCode (a t) (b t) (c t)) :=
    polyPack (polyPack ha hc) ((polyPack hb hc).comp polyDelimit)
  have hm : IsPolyTime (fun t => marks [false] (es t)) := he.comp (polyBlocks _ _ _)
  unfold assemble
  refine polyPack (offset 3 hn hm) (polyPack (polyAppend ?_ ?_) (plus hn hk))
  · apply polyBlocksUpTo hn
    intro x i hx hi
    exact fork (num hi) (plus (hx.comp hn) hi) (offset 2 (hx.comp hn) hi)
  · apply polyBlocksUpTo hm
    intro x i hx hi
    have hedge := polyFrameAt (num hi) (hx.comp he)
    exact fork (hedge.comp polyFirstFrame) (hedge.comp polyAfterFrame) (offset 3 (hx.comp hn) hi)

-- Split off a unary number; the state records whether its terminator has passed.
private def unaryStep (rest seen b : Bool) : Bool × Bits :=
  if seen then (true, if rest then [b] else []) else
    (!b, if !rest && b then [true] else [])

private def unaryPart (rest : Bool) := scan (unaryStep rest) (fun _ => []) false

private theorem unaryPart_encode (rest : Bool) (m : ℕ) (t : Bits) :
    unaryPart rest (List.replicate m true ++ false :: t) =
      if rest then t else List.replicate m true := by
  have h (x : Bits) : scan (unaryStep rest) (fun _ => []) true x = if rest then x else [] := by
    induction x with
    | nil => cases rest <;> rfl
    | cons b x ih => cases rest <;> simp [scan, unaryStep, ih]
  unfold unaryPart
  induction m with
  | zero => simp [scan, unaryStep, h]
  | succ m ih => cases rest <;> simp [List.replicate_succ, scan, unaryStep, ih]

private theorem poly_vertexCoverMap : IsPolyTime vertexCoverMap := by
  let ks := unaryPart false
  let ns := unaryPart false ∘ unaryPart true
  let es := firstFrame ∘ afterFrame ∘ cliqueToDensest
  have hd := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hk : IsPolyTime ks := polyScan _ _ _
  have hn : IsPolyTime ns := (polyScan (unaryStep true) (fun _ => []) false).comp hk
  have he : IsPolyTime es := (hd.comp polyAfterFrame).comp polyFirstFrame
  have h := polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyIte ((polyPair hn hk).comp polyLengthLe) (polyAssemble hn he hk) (polyConst []))
  convert h using 2 with x
  simp only [Function.comp_apply]
  cases hx : decodeKG x with
  | none => simp [cliqueToDensest, hx, vertexCoverMap]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    have hns : ns x = List.replicate n true := by
      rw [decodeKG_eq_some_iff.mp hx]
      simp only [ns, Function.comp_apply, encodeKG, unaryPart_encode, ↓reduceIte,
        Bool.false_eq_true]
    have hks : ks x = List.replicate k true := by
      rw [decodeKG_eq_some_iff.mp hx]
      simp [ks, encodeKG, unaryPart_encode]
    simp only [vertexCoverMap, hx, es, Function.comp_apply, cliqueToDensest, hns, hks,
      List.length_replicate, decide_eq_true_eq]
    by_cases hl : bits.length = (pairs n).length
    · have tuple (edges : List (ℕ × ℕ)) : bitEncode (n, edges, k, k.choose 2) =
          delimit (encodeNat n) ++ (delimit (bitEncode edges) ++ bitEncode (k, k.choose 2)) := rfl
      have nonempty (a b : Bits) : (delimit a ++ b).isEmpty = false := by
        cases a <;> rfl
      simp only [hl, true_and, ↓reduceIte, tuple, nonempty, Bool.false_eq_true, afterFrame_delimit,
        firstFrame_delimit, assemble_encode, List.length_replicate]
    · simp [hl]

/-- **VERTEX COVER reduces to MINIMUM COMPLETE RESEARCH PROGRAM.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1983), problem [4]; Lageweg, Lawler, Lenstra and
Rinnooy Kan (1982). -/
public theorem vertexCoverDec_polyManyOneRed_minimumCompleteResearchProgram :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec minimumCompleteResearchProgramDec :=
  ⟨vertexCoverMap, poly_vertexCoverMap, vertexCoverDec_eq_program⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram
