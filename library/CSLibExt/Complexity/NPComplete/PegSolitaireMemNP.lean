/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP

The verifier checks that the input board is square and plays a list of jumps from its initial
position. An illegal jump clears the board, which stays empty thereafter. The verifier accepts
exactly when the board is square and one peg remains. A step adds at most the target hole to
the list of pegs, so the encoding grows by no more than the space the jump takes in the list.
This gives a polynomial-time simulation by `PolyRaw.foldl_delimit`.

For a well-formed solvable board of side `n`, `check_complete` constructs a passing list of
jumps encoded in at most `n² (30 n + 15)` bits: each jump removes one peg and its three holes
are on the board. `mem_NP_of_polyRaw` handles the bit-string encodings of boards and moves.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaire

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-- A jump `(x, y, z)` between holes `(row, column)`: the peg on `x` jumps over the peg on `y`
to `z`. -/
private abbrev Move := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private abbrev Position := List (ℕ × ℕ)

/-- The occupied holes within the square of side `i.length`, in row-major order. -/
private def pegs (i : PegSolitaireInstance) : Position :=
  ((List.range i.length).flatMap fun r => (List.range i.length).map fun c => (r, c)).filter
    fun p => (i.getD p.1 []).getD p.2 false

private instance instDecidableInLine (x y z : ℕ × ℕ) : Decidable (InLine x y z) := by
  unfold InLine
  infer_instance

private def legal (n : ℕ) (P : Position) (m : Move) : Bool :=
  decide (InLine m.1 m.2.1 m.2.2) && decide (m.2.2.1 < n) && decide (m.2.2.2 < n) &&
    decide (m.1 ∈ P) && decide (m.2.1 ∈ P) && !decide (m.2.2 ∈ P)

/-- Play a legal jump from `P`, returning the empty position on an illegal jump. -/
private def step (n : ℕ) (P : Position) (m : Move) : Position :=
  if legal n P m then m.2.2 :: P.filter (fun p => !decide (p = m.1) && !decide (p = m.2.1))
  else []

private def check (i : PegSolitaireInstance) (ms : List Move) : Bool :=
  i.all (fun row => decide (row.length = i.length)) &&
    decide ((ms.foldl (step i.length) (pegs i)).dedup.length = 1)

/-! ### Simulation of jumps -/

private theorem pegs_toFinset (i : PegSolitaireInstance) : (pegs i).toFinset = initial i := by
  ext ⟨r, c⟩
  simp [pegs, initial, size]

private theorem legal_iff {n : ℕ} {P : Position} {x y z : ℕ × ℕ} :
    legal n P (x, y, z) = true ↔ InLine x y z ∧ z.1 < n ∧ z.2 < n ∧
      x ∈ P.toFinset ∧ y ∈ P.toFinset ∧ z ∉ P.toFinset := by
  simp [legal, and_assoc]

private theorem step_toFinset {n : ℕ} {P : Position} {x y z : ℕ × ℕ}
    (h : legal n P (x, y, z) = true) :
    (step n P (x, y, z)).toFinset = insert z ((P.toFinset.erase x).erase y) := by
  ext p
  simp [step, h, and_assoc, and_left_comm, and_comm]

private theorem foldl_empty (n : ℕ) (ms : List Move) : ms.foldl (step n) [] = [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa [step, legal] using ih

private theorem chain_sound {n : ℕ} {P : Position} {ms : List Move}
    (h : (ms.foldl (step n) P).toFinset.card = 1) :
    Relation.ReflTransGen (Jump n) P.toFinset (ms.foldl (step n) P).toFinset := by
  induction ms generalizing P with
  | nil => exact .refl
  | cons m ms ih =>
    obtain ⟨x, y, z⟩ := m
    rw [List.foldl_cons] at h ⊢
    by_cases hl : legal n P (x, y, z) = true
    · obtain ⟨hline, hz₁, hz₂, hx, hy, hz⟩ := legal_iff.mp hl
      exact .head ⟨x, y, z, hline, hz₁, hz₂, hx, hy, hz, step_toFinset hl⟩ (ih h)
    · simp [step, hl, foldl_empty] at h

private theorem check_iff {i : PegSolitaireInstance} {ms : List Move} :
    check i ms = true ↔ WellFormed i ∧ (ms.foldl (step (size i)) (pegs i)).toFinset.card = 1 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, WellFormed, size,
    List.card_toFinset]

private theorem check_sound {i : PegSolitaireInstance} {ms : List Move}
    (h : check i ms = true) : WellFormed i ∧ PegSolitaireFeasible i := by
  obtain ⟨hw, hc⟩ := check_iff.mp h
  exact ⟨hw, _, pegs_toFinset i ▸ chain_sound hc, hc⟩

/-! ### Constructing a witness from a solution -/

private theorem length_bitEncode_coord {n : ℕ} {p : ℕ × ℕ} (h : p.1 < n ∧ p.2 < n) :
    (bitEncode p).length ≤ 3 * n + 1 := by
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have h₁ := Nat.size_le.2 (h.1.trans Nat.lt_two_pow_self)
  have h₂ := Nat.size_le.2 (h.2.trans Nat.lt_two_pow_self)
  omega

/-- If all pegs of `S` lie on the `n × n` board and a sequence of jumps from `S` leaves one
peg, then for each list representing `S` there is a move list that leaves one peg and uses
at most `30 n + 15` bits per initial peg. -/
private theorem chain_complete {n : ℕ} {Q : Finset (ℕ × ℕ)} (hQ : Q.card = 1)
    {S : Finset (ℕ × ℕ)} (hr : Relation.ReflTransGen (Jump n) S Q) :
    (∀ p ∈ S, p.1 < n ∧ p.2 < n) → ∀ P : Position, P.toFinset = S →
      ∃ ms : List Move, (ms.foldl (step n) P).toFinset.card = 1 ∧
        (bitEncode ms).length ≤ S.card * (30 * n + 15) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ P hP
    exact ⟨[], by rwa [List.foldl_nil, hP], Nat.zero_le _⟩
  | @head S T hj _ ih =>
    intro hS P hP
    obtain ⟨x, y, z, hline, hz₁, hz₂, hx, hy, hz, rfl⟩ := hj
    have hl : legal n P (x, y, z) = true := by
      rw [legal_iff, hP]
      exact ⟨hline, hz₁, hz₂, hx, hy, hz⟩
    have hS' : ∀ p ∈ insert z ((S.erase x).erase y), p.1 < n ∧ p.2 < n := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨hz₁, hz₂⟩
      · exact hS p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    obtain ⟨ms, hms, hlen⟩ := ih hS' (step n P (x, y, z)) (by rw [step_toFinset hl, hP])
    refine ⟨(x, y, z) :: ms, hms, ?_⟩
    have hxy : x ≠ y := by rintro rfl; simp [InLine] at hline
    have hy' : y ∈ S.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
    have hz' : z ∉ (S.erase x).erase y := fun h => hz (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase h))
    have hcard : (insert z ((S.erase x).erase y)).card + 1 = S.card := by
      rw [Finset.card_insert_of_notMem hz', Finset.card_erase_of_mem hy',
        Finset.card_erase_of_mem hx]
      have := Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
      omega
    have h₁ := length_bitEncode_coord (hS x hx)
    have h₂ := length_bitEncode_coord (hS y hy)
    have h₃ := length_bitEncode_coord (p := z) ⟨hz₁, hz₂⟩
    rw [length_bitEncode_cons, length_bitEncode_prod (x, y, z), length_bitEncode_prod (y, z),
      ← hcard, Nat.add_mul, Nat.one_mul]
    dsimp only
    omega

private theorem check_complete {i : PegSolitaireInstance} (hw : WellFormed i)
    (hf : PegSolitaireFeasible i) :
    ∃ ms : List Move, check i ms = true ∧
      (bitEncode ms).length ≤ size i ^ 2 * (30 * size i + 15) := by
  obtain ⟨Q, hr, hQ⟩ := hf
  have hS : ∀ p ∈ initial i, p.1 < size i ∧ p.2 < size i := by
    intro p hp
    simpa using (Finset.mem_filter.mp hp).1
  obtain ⟨ms, hms, hlen⟩ := chain_complete hQ hr hS (pegs i) (pegs_toFinset i)
  have hcard : (initial i).card ≤ size i ^ 2 := by
    calc (initial i).card ≤ (Finset.range (size i) ×ˢ Finset.range (size i)).card :=
          Finset.card_filter_le _ _
      _ = size i ^ 2 := by simp [sq]
  exact ⟨ms, check_iff.mpr ⟨hw, hms⟩, hlen.trans (Nat.mul_le_mul_right _ hcard)⟩

/-! ### Polynomial time -/

private theorem polyCheck :
    PolyRaw (fun a : PegSolitaireInstance × List Move => check a.1 a.2) := by
  have hp : PolyRaw (fun a : PegSolitaireInstance × List Move => pegs a.1) := by
    unfold pegs
    fun_prop
  have hs : PolyRaw (fun a : (PegSolitaireInstance × List Move) × Position × Move =>
      step a.1.1.length a.2.1 a.2.2) := by
    simp only [step, legal, InLine, Bool.decide_or, Bool.decide_and]
    fun_prop
  have hrun := PolyRaw.foldl_delimit hp PolyRaw.snd hs fun a P m => by
    dsimp only [step]
    split
    · rw [length_bitEncode_cons, length_bitEncode_prod m, length_bitEncode_prod m.2]
      have := length_bitEncode_sublist (List.filter_sublist
        (p := fun p => !decide (p = m.1) && !decide (p = m.2.1)) (l := P))
      omega
    · exact Nat.zero_le _
  unfold check
  fun_prop

/-- **PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pegSolitaire_mem_NP :
    pegSolitaireDec ∈ Cslib.Complexity.NP := by
  have hb := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have hb' := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hc' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hm := polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc))
  have hm' := polyDecodable_list (polyDecodable_prod hc' (polyDecodable_prod hc' hc'))
  refine mem_NP_of_polyRaw hb hb' hm hm' (P := fun i => WellFormed i ∧ PegSolitaireFeasible i)
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.X ^ 2 *
      (Polynomial.C 30 * Polynomial.X + Polynomial.C 15)) ?_
  · intro x
    cases hx : bitDecode (α := PegSolitaireInstance) x <;> simp [pegSolitaireDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨ms, hms, hlen⟩ := check_complete hw hf
    refine ⟨ms, hms, hlen.trans ?_⟩
    have hn : size i ≤ (bitEncode i).length := PolyRaw.length_le_encode_list i
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.PegSolitaire
