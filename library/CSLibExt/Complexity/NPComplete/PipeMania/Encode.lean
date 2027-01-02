/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Layout
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PipeManiaMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Encoding the PIPE MANIA construction on arbitrary bit strings

Avoid listing the elements of the universe from its binary size. An exact cover needs at
least `q` triples, so it suffices to test for missing elements in the first `3n` positions,
where `n` is the number of listed triples. Treat the empty universe separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := ExactCoverBy3Sets.ExactCoverBy3SetsInstance

private def triple (q : ℕ) (a : List ℕ) : Bool :=
  let x := a.getD 0 0
  let y := a.getD 1 0
  let z := a.getD 2 0
  decide (a.length = 3) && !decide (x = y) && !decide (x = z) && !decide (y = z) &&
    a.all fun v => decide (v < 3 * q)

private theorem triple_iff (q : ℕ) (a : List ℕ) :
    triple q a = true ↔ a.length = 3 ∧ a.Nodup ∧ ∀ v ∈ a, v < 3 * q := by
  by_cases h : a.length = 3
  · obtain ⟨x, b, rfl, hb⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨y, d, rfl, hd⟩ := List.length_eq_succ_iff.mp hb
    obtain ⟨z, l, rfl, hl⟩ := List.length_eq_succ_iff.mp hd
    obtain rfl := List.length_eq_zero_iff.mp hl
    simp [triple, and_assoc]
  · simp [triple, h]

private def valid (i : Instance) : Bool :=
  let c := i.2
  !(decide (c.length < i.1)) && c.all (triple i.1) &&
    (List.range (c ++ c ++ c).length).all fun x =>
      !decide (x < 3 * i.1) || c.flatten.any fun y => decide (y = x)

private theorem valid_iff (q : ℕ) (c : List (List ℕ)) : valid (q, c) = true ↔
    q ≤ c.length ∧ ExactCoverBy3Sets.WellFormed (q, c) ∧ ∀ x < 3 * q, ∃ a ∈ c, x ∈ a := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [valid, Bool.and_eq_true, neg, decide_eq_false_iff_not, not_lt,
    List.all_eq_true, triple_iff, List.length_append, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq, ExactCoverBy3Sets.WellFormed, and_assoc]
  constructor
  · rintro ⟨hn, hw, h⟩
    refine ⟨hn, hw, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (h x (by omega)).resolve_left (by omega)
    exact List.mem_flatten.mp hy
  · rintro ⟨hn, hw, h⟩
    refine ⟨hn, hw, fun x _ => ?_⟩
    by_cases hx : x < 3 * q
    · exact Or.inr ⟨x, List.mem_flatten.mpr (h x hx), rfl⟩
    · exact Or.inl (by omega)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem inv {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a := by
  apply (hp.ite (.const false) (.const true)).congr
  intro a
  simp

private theorem every {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).all (p a) := by
  apply (inv (any_raw (f := fun a b => !p a b) hl (inv hp))).congr
  exact fun _ => List.all_eq_not_any_not.symm

private theorem poly_triple {n : α → ℕ} {l : α → List ℕ} (hn : PolyRaw n) (hl : PolyRaw l) :
    PolyRaw fun a => triple (n a) (l a) := by
  have x := polyRaw_getD hl (.const 0) 0
  have y := polyRaw_getD hl (.const 1) 0
  have z := polyRaw_getD hl (.const 2) 0
  have h := ((hl.comp .length).pair (.const 3)).comp .natEq
  have b := (PolyRaw.const 3).natMul hn
  have lt := every (p := fun a v => decide (v < 3 * n a)) hl
    ((PolyRaw.snd.pair (PolyRaw.fst.comp b)).comp .natLt)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and h (inv ((x.pair y).comp .natEq)))
    (inv ((x.pair z).comp .natEq))) (inv ((y.pair z).comp .natEq))) lt

private theorem poly_valid : PolyRaw valid := by
  have q : PolyRaw (fun i : Instance => i.1) := .fst
  have c : PolyRaw (fun i : Instance => i.2) := .snd
  have hn := inv (((c.comp .length).pair q).comp .natLt)
  have hrow : PolyRaw (fun z : Instance × List ℕ => triple z.1.1 z.2) :=
    poly_triple (PolyRaw.fst.comp .fst) PolyRaw.snd
  have ht := every (p := fun (i : Instance) l => triple i.1 l) c hrow
  have r := ((c.append c).append c).comp .rangeLength
  have x := PolyRaw.snd (α := Instance) (β := ℕ)
  have n := (PolyRaw.const 3).natMul ((PolyRaw.fst (β := ℕ)).comp q)
  have flat : PolyRaw (fun z : Instance × ℕ => z.1.2.flatten) :=
    PolyRaw.fst.comp (c.comp .flatten)
  have hits := any_raw (f := fun (z : Instance × ℕ) y => decide (y = z.2)) flat
    ((PolyRaw.snd.pair (PolyRaw.fst.comp x)).comp .natEq)
  unfold valid
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hn ht)
    (every r (PolyRaw.boolOp Bool.or (inv ((x.pair n).comp .natLt)) hits))

private def no : PipeManiaInstance := ([], (0, 0, 0), 0)
private def yes : PipeManiaInstance := ([[false]], (0, 0, 0), 0)

private def emit (i : Instance) : PipeManiaInstance :=
  if valid i then (if decide (i.1 = 0) then yes else board i.1 i.2) else no

private theorem poly_emit : PolyRaw emit :=
  poly_valid.ite (((PolyRaw.fst.pair (.const 0)).comp .natEq).ite (.const yes) polyRaw_board)
    (.const no)

private theorem yes_ok : pipeManiaDec (bitEncode yes) = true := by
  have h : WellFormed yes := by unfold WellFormed IsFree rows cols source outlet yes; decide
  have hf : PipeManiaFeasible yes := by
    refine ⟨[], ?_⟩
    simp [Route, target, yes]
  simp [pipeManiaDec, bitDecode_bitEncode, h, hf]

private theorem no_bad : pipeManiaDec (bitEncode no) = false := by
  have h : ¬ WellFormed no := fun hn => (Nat.lt_irrefl 0) hn.1
  simp [pipeManiaDec, bitDecode_bitEncode, h]

/-- A bit-string map from EXACT COVER BY 3-SETS to PIPE MANIA instances. It rejects invalid
inputs, oversized universes and missing elements, and handles a valid empty universe directly. -/
public def encodeBoard (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Instance) x).elim no emit)

/-- The construction sends an undecodable input to a no-instance. -/
public theorem reject_undecodable {x : List Bool}
    (h : bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x = none) :
    pipeManiaDec (encodeBoard x) = false := by
  rw [encodeBoard, h]
  exact no_bad

/-- A valid empty universe needs no selected triple and no board construction. -/
public theorem accept_empty : pipeManiaDec (encodeBoard
    (bitEncode ((0, []) : ExactCoverBy3Sets.ExactCoverBy3SetsInstance))) = true := by
  rw [encodeBoard, bitDecode_bitEncode]
  exact yes_ok

/-- The guarded construction, including the two bit-string conversions, is polynomial-time. -/
public theorem poly_encodeBoard : IsPolyTime encodeBoard :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    poly_emit no).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- Only positive instances with at least `q` triples and every element represented remain
to be checked on the grid. On such inputs `q` switches must splice the wiring into one circuit. -/
public theorem reduction_of_circuit
    (h : ∀ (q : ℕ) (c : List (List ℕ)), 0 < q → q ≤ c.length →
      ExactCoverBy3Sets.WellFormed (q, c) → (∀ x < 3 * q, ∃ a ∈ c, x ∈ a) →
      (PipeManiaFeasible (board q c) ↔
        ∃ s : Finset (Fin c.length), s.card = q ∧ Switch.Single c s)) :
    Cslib.Complexity.PolyManyOneRed ExactCoverBy3Sets.exactCoverBy3SetsDec pipeManiaDec := by
  classical
  refine ⟨encodeBoard, poly_encodeBoard, fun x => ?_⟩
  unfold ExactCoverBy3Sets.exactCoverBy3SetsDec encodeBoard
  cases he : bitDecode (α := Instance) x with
  | none => exact no_bad.symm
  | some i =>
    obtain ⟨q, c⟩ := i
    rw [Option.elim_some, Bool.eq_iff_iff, decide_eq_true_iff, emit]
    split
    · rename_i hv
      obtain ⟨hn, hw, hc⟩ := (valid_iff q c).mp hv
      by_cases hq : q = 0
      · subst q
        have hf : ExactCoverBy3Sets.ExactCoverBy3SetsFeasible (0, c) :=
          ⟨[], List.nil_sublist _, fun x hx => (Nat.not_lt_zero x hx).elim⟩
        simp only [hw, hf, true_and, decide_true, ↓reduceIte, yes_ok]
      have hp := Nat.pos_of_ne_zero hq
      have ht := wellFormed_board (q := q) (hp.trans_le hn)
      simp only [decide_eq_true_eq, hq, ↓reduceIte, pipeManiaDec, bitDecode_bitEncode, hw,
        ht, true_and, Switch.feasible_iff hw, h q c hp hn hw hc]
      exact ⟨fun ⟨_, s, hs, hu⟩ => ⟨s, hu.card_eq hw hc hs, hu⟩,
        fun ⟨s, hs, hu⟩ => ⟨hc, s, hs.le, hu⟩⟩
    · rename_i hv
      rw [no_bad]
      refine iff_of_false ?_ (by decide)
      rintro ⟨hw, hf⟩
      obtain ⟨hc, s, hs, hu⟩ := (Switch.feasible_iff hw).mp hf
      have hq := hu.card_eq hw hc hs
      have hle := s.card_le_univ
      rw [Fintype.card_fin] at hle
      exact hv ((valid_iff q c).mpr ⟨hq ▸ hle, hw, hc⟩)

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
