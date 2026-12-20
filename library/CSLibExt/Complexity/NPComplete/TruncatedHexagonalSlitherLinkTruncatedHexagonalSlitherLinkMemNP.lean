/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Combinatorics.SimpleGraph.Paths
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Simps.Basic

/-!
# TRUNCATED HEXAGONAL SLITHER LINK belongs to NP

A certificate lists the vertices of a closed walk, with no repeated vertex in its tail.
The verifier checks grid adjacency, the shape of the clue grids, the existence of each clued
triangle, and the number of sides of each clued face used by the walk. A bounded list of indices
supports the verifier's loops. The number of grid sides bounds the length of the walk.

Source:
J. Kölker, "Selected Slither Link variants are NP-complete", Journal of Information
Processing 20(3) (2012), 709-712, Theorem 1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- An instance: the dodecagon clue grid (row `r`, entry `c` for dodecagon `(c, r)`) and the
triangle clue grid (row `y`, entry `x` for the triangle at hex vertex `(x, y)`); `0` for no
clue and `v + 1` for clue value `v`. -/
abbrev TruncatedHexagonalSlitherLinkInstance := List (List ℕ) × List (List ℕ)

/-- A vertex of the truncated grid: the pair `(p, q)` is the vertex on the hex side from `p` to
`q` next to `p`. -/
abbrev Point := (ℕ × ℕ) × (ℕ × ℕ)

/-- The number of rows `h`. -/
def height (i : TruncatedHexagonalSlitherLinkInstance) : ℕ := i.1.length

/-- The number `w` of dodecagons in each row (the length of the first row). -/
def width (i : TruncatedHexagonalSlitherLinkInstance) : ℕ := (i.1.headD []).length

/-- The clue entry of dodecagon `(c, r)`. -/
def dodecagonClue (i : TruncatedHexagonalSlitherLinkInstance) (c r : ℕ) : ℕ :=
  (i.1.getD r []).getD c 0

/-- The clue entry of the triangle at hex vertex `(x, y)`. -/
def triangleClue (i : TruncatedHexagonalSlitherLinkInstance) (x y : ℕ) : ℕ :=
  (i.2.getD y []).getD x 0

/-- The twelve sides of dodecagon `(c, r)`, obtained from hexagon `(c, r)` with corners
`p₀, …, p₅`: for each `k`, the side cutting the corner `pₖ` and the rest of the hex side
`pₖpₖ₊₁`. -/
def dodecagonSides (c r : ℕ) : List (Sym2 Point) :=
  let x₀ := 2 * c + r % 2
  let p₀ := (x₀, r)
  let p₁ := (x₀ + 1, r)
  let p₂ := (x₀ + 2, r)
  let p₃ := (x₀ + 2, r + 1)
  let p₄ := (x₀ + 1, r + 1)
  let p₅ := (x₀, r + 1)
  [s((p₀, p₅), (p₀, p₁)), s((p₀, p₁), (p₁, p₀)),
    s((p₁, p₀), (p₁, p₂)), s((p₁, p₂), (p₂, p₁)),
    s((p₂, p₁), (p₂, p₃)), s((p₂, p₃), (p₃, p₂)),
    s((p₃, p₂), (p₃, p₄)), s((p₃, p₄), (p₄, p₃)),
    s((p₄, p₃), (p₄, p₅)), s((p₄, p₅), (p₅, p₄)),
    s((p₅, p₄), (p₅, p₀)), s((p₅, p₀), (p₀, p₅))]

/-- The three sides of the triangle at hex vertex `p = (x, y)`, whose hex neighbours are
`(x - 1, y)`, `(x + 1, y)` and `(x, y + 1)` or `(x, y - 1)` as `x + y` is even or odd. -/
def triangleSides (p : ℕ × ℕ) : List (Sym2 Point) :=
  let a := (p.1 - 1, p.2)
  let b := (p.1 + 1, p.2)
  let d := if (p.1 + p.2) % 2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1)
  [s((p, a), (p, b)), s((p, b), (p, d)), s((p, a), (p, d))]

/-- The truncated hexagonal grid with `h` rows of `w` dodecagons: two vertices are adjacent
when they are the ends of a side of one of its dodecagons. -/
def Graph (i : TruncatedHexagonalSlitherLinkInstance) : SimpleGraph Point :=
  SimpleGraph.fromRel fun u v => ∃ c < width i, ∃ r < height i, s(u, v) ∈ dodecagonSides c r

/-- Well-formedness: `h ≥ 1` rows of `w ≥ 1` dodecagon clue entries, `h + 1` rows of `2w + 2`
triangle clue entries, and clues only on triangles that are faces of the grid. -/
def WellFormed (i : TruncatedHexagonalSlitherLinkInstance) : Prop :=
  0 < height i ∧ 0 < width i ∧ (∀ row ∈ i.1, row.length = width i) ∧
    i.2.length = height i + 1 ∧ (∀ row ∈ i.2, row.length = 2 * width i + 2) ∧
    ∀ y ≤ height i, ∀ x ≤ 2 * width i + 1, 0 < triangleClue i x y →
      ∀ e ∈ triangleSides (x, y), e ∈ (Graph i).edgeSet

/-- Some cycle `cyc` of the grid has, for every clue dodecagon and every clue triangle, exactly
as many of the face's sides among its edges as the clue value. -/
def TruncatedHexagonalSlitherLinkFeasible (i : TruncatedHexagonalSlitherLinkInstance) : Prop :=
  ∃ u, ∃ cyc : (Graph i).Walk u u, cyc.IsCycle ∧
    (∀ r < height i, ∀ c < width i, 0 < dodecagonClue i c r →
      (dodecagonSides c r).countP (· ∈ cyc.edges) + 1 = dodecagonClue i c r) ∧
    ∀ y ≤ height i, ∀ x ≤ 2 * width i + 1, 0 < triangleClue i x y →
      (triangleSides (x, y)).countP (· ∈ cyc.edges) + 1 = triangleClue i x y

open Classical in
/-- TRUNCATED HEXAGONAL SLITHER LINK as a decision problem over bitstrings. -/
noncomputable def truncatedHexagonalSlitherLinkDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TruncatedHexagonalSlitherLinkInstance) x with
  | some i => decide (WellFormed i ∧ TruncatedHexagonalSlitherLinkFeasible i)
  | none => false

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding (decoded_fst_list_length_le decoded_list_length_le
  decoded_pair_parts list_nat_encode_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool

/-- A typed operation implemented on raw bitstrings. Its simulator accepts noncanonical
encodings as well, which lets the frame loops pass payloads through without re-encoding them. -/
private structure Program (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  eval : α → β
  raw : Bits → Bits
  time : IsPolyTime raw
  decode : ∀ {s a}, bitDecode s = some a → bitDecode (raw s) = some (eval a)

namespace Program

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

@[simps eval]
private def id : Program α α :=
  ⟨fun a => a, fun s => s, polyFromRaw (polyBlocks [] (fun b => [b]) (fun _ => []))
    unframeBits_encode, fun h => h⟩

@[simps eval]
private def const (b : β) : Program α β :=
  ⟨fun _ => b, fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

@[simps eval]
private def comp (f : Program β γ) (g : Program α β) : Program α γ :=
  ⟨fun a => f.eval (g.eval a), fun s => f.raw (g.raw s), g.time.comp f.time,
    fun h => f.decode (g.decode h)⟩

@[simps eval]
private def fst : Program (α × β) α :=
  ⟨Prod.fst, firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

@[simps eval]
private def snd : Program (α × β) β :=
  ⟨Prod.snd, afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private theorem decode_pack {s t : Bits} {a : α} {b : β}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some p, some q => some (p, q)
      | _, _ => none) = some (a, b)
  rw [undelimit_delimit]
  simp only [hs, ht]

@[simps eval]
private def pair (f : Program α β) (g : Program α γ) : Program α (β × γ) :=
  ⟨fun a => (f.eval a, g.eval a), fun s => delimit (f.raw s) ++ g.raw s, polyPack f.time g.time,
    fun h => decode_pack (f.decode h) (g.decode h)⟩

private def test (f : Program α Bool) (s : Bits) : Bool := (f.raw s).headD false

private theorem test_decode (f : Program α Bool) {s : Bits} {a : α}
    (h : bitDecode s = some a) : f.test s = f.eval a := by
  simp [test, bool_eq_of_decode (f.decode h)]

@[simps eval]
private def ofTest (f : α → Bool) (r : Bits → Bool) (hr : IsPolyTime r)
    (hf : ∀ {s a}, bitDecode s = some a → r s = f a) : Program α Bool :=
  ⟨f, fun s => [r s], hr.comp isPolyTime_singleton, fun h => congrArg some (hf h)⟩

@[simps! eval]
private def both (f g : Program α Bool) : Program α Bool :=
  ofTest (fun a => f.eval a && g.eval a) (fun s => f.test s && g.test s)
    (combine Bool.and (polyHead f.time) (polyHead g.time))
    (fun h => by rw [f.test_decode h, g.test_decode h])

@[simps! eval]
private def either (f g : Program α Bool) : Program α Bool :=
  ofTest (fun a => f.eval a || g.eval a) (fun s => f.test s || g.test s)
    (combine Bool.or (polyHead f.time) (polyHead g.time))
    (fun h => by rw [f.test_decode h, g.test_decode h])

@[simps! eval]
private def neg (f : Program α Bool) : Program α Bool :=
  ofTest (fun a => !f.eval a) (fun s => !f.test s) (polyNotB (polyHead f.time))
    (fun h => by rw [f.test_decode h])

@[simps eval]
private def select (f : Program α Bool) (t e : Program α β) : Program α β :=
  ⟨fun a => if f.eval a then t.eval a else e.eval a,
    fun s => if f.test s then t.raw s else e.raw s, polyIte (polyHead f.time) t.time e.time,
    fun h => by rw [f.test_decode h]; split <;> first | exact t.decode h | exact e.decode h⟩

private theorem nat_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    decodeNat s = n := Option.some.inj h

@[simps! eval]
private def lt (f g : Program α ℕ) : Program α Bool :=
  ofTest (fun a => decide (f.eval a < g.eval a)) (fun s => decide
    (decodeNat (f.raw s) < decodeNat (g.raw s))) (polyNatLt f.time g.time)
    (fun h => by rw [nat_decode (f.decode h), nat_decode (g.decode h)])

@[simps! eval]
private def eq (f g : Program α ℕ) : Program α Bool :=
  ofTest (fun a => decide (f.eval a = g.eval a)) (fun s => decide
    (decodeNat (f.raw s) = decodeNat (g.raw s))) (polyNatEq f.time g.time)
    (fun h => by rw [nat_decode (f.decode h), nat_decode (g.decode h)])

@[simps eval]
private def add (f g : Program α ℕ) : Program α ℕ :=
  ⟨fun a => f.eval a + g.eval a, fun s => encodeNat (decodeNat (f.raw s) + decodeNat (g.raw s)),
    polyEncodeAdd f.time g.time, fun h => by
      rw [nat_decode (f.decode h), nat_decode (g.decode h)]
      exact bitDecode_bitEncode _⟩

/-- The least significant bit of the canonical encoding detects odd numbers. -/
@[simps eval]
private def parity (f : Program α ℕ) : Program α ℕ :=
  let p : Program α Bool :=
    ofTest (fun a => decide (f.eval a % 2 = 1))
      (fun s => (Cslib.Complexity.FramedCNF.normalizeNat (f.raw s)).headD false)
      (polyHead (f.time.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat))
      fun {s a} h => by
        rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_decode (f.decode h)]
        by_cases hz : f.eval a = 0
        · rw [hz]
          rfl
        · rw [TM2Recursive.encodeNat_eq_cons hz]
          rfl
  ⟨fun a => f.eval a % 2, (select p (const (1 : ℕ)) (const (0 : ℕ))).raw,
    (select p (const (1 : ℕ)) (const (0 : ℕ))).time, fun {s a} h => by
      have hd := (select p (const (1 : ℕ)) (const (0 : ℕ))).decode h
      have he : (select p (const (1 : ℕ)) (const (0 : ℕ))).eval a = f.eval a % 2 := by
        change (if decide (f.eval a % 2 = 1) then 1 else 0) = f.eval a % 2
        by_cases hodd : f.eval a % 2 = 1
        · simp [hodd]
        · have heven : f.eval a % 2 = 0 := by omega
          simp [heven]
      rwa [he] at hd⟩

-- A finite-state implementation of the existing canonical binary predecessor.
private def predStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem predScan (s : Bits) :
    scan predStep (fun _ => []) 0 s = Cslib.Complexity.Karp.CspVerify.decBits s := by
  have copy (t : Bits) : scan predStep (fun _ => []) 2 t = t := by
    induction t with
    | nil => rfl
    | cons b t ih => simp [scan, predStep, ih]
  have after (t : Bits) :
      scan predStep (fun _ => []) 1 t = if t = [] then [] else false :: t := by
    cases t <;> simp [scan, predStep, copy]
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> simp [scan, predStep, ih, after, Cslib.Complexity.Karp.CspVerify.decBits]

@[simps eval]
private def pred (f : Program α ℕ) : Program α ℕ :=
  ⟨fun a => f.eval a - 1,
    fun s => scan predStep (fun _ => []) 0 (Cslib.Complexity.FramedCNF.normalizeNat (f.raw s)),
    (f.time.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
      (polyScan _ _ _),
    fun {s a} h => by
      rw [predScan, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        nat_decode (f.decode h)]
      cases f.eval a with
      | zero => rfl
      | succ n =>
        rw [Cslib.Complexity.Karp.CspVerify.decBits_encodeNat]
        exact bitDecode_bitEncode n⟩

@[simps! eval]
private def lengthEq (xs : Program α (List β)) (n : Program α ℕ) : Program α Bool :=
  ofTest (fun a => decide ((xs.eval a).length = n.eval a))
    (fun s => frameCountEq (n.raw s) (xs.raw s)) (polyFrameCountEq n.time xs.time)
    (fun h => by rw [frameCountEq_decode (xs.decode h), nat_decode (n.decode h)])

@[simps eval]
private def getD (xs : Program α (List β)) (n : Program α ℕ) (d : β) : Program α β :=
  ⟨fun a => (xs.eval a).getD (n.eval a) d,
    fun s => if frameLt (n.raw s) (xs.raw s) then frameAt (n.raw s) (xs.raw s) else bitEncode d,
    polyIte (polyFrameLt n.time xs.time) (polyFrameAt n.time xs.time) (polyConst _),
    fun {s a} h => by
      rw [frameLt_decode (xs.decode h), nat_decode (n.decode h)]
      by_cases hi : n.eval a < (xs.eval a).length
      · simp only [hi, decide_true, ite_true]
        have hn := nat_decode (n.decode h)
        rw [List.getD_eq_getElem _ _ hi]
        have he := frameAt_decode (xs.decode h) (j := n.raw s) (by rwa [hn])
        simpa only [hn] using he
      · simp [hi, bitDecode_bitEncode]⟩

@[simps! eval]
private def every (xs : Program α (List β)) (p : Program (α × β) Bool) : Program α Bool :=
  let q := fun c x => p.test (delimit c ++ x)
  ofTest (fun a => (xs.eval a).all fun b => p.eval (a, b)) (fun s => allF q s (xs.raw s))
    (polyAllF (P := q) ((polyPack polyFirstFrame polyAfterFrame).comp (polyHead p.time))
      (id : Program α α).time xs.time)
    (fun h => allF_decode (xs.decode h) fun _ _ hb => p.test_decode (decode_pack h hb))

@[simps! eval]
private def existsIn (xs : Program α (List β)) (p : Program (α × β) Bool) : Program α Bool :=
  let q := fun c x => p.test (delimit c ++ x)
  ofTest (fun a => (xs.eval a).any fun b => p.eval (a, b)) (fun s => anyF q s (xs.raw s))
    (polyAnyF (P := q) ((polyPack polyFirstFrame polyAfterFrame).comp (polyHead p.time))
      (id : Program α α).time xs.time)
    (fun h => anyF_decode (xs.decode h) fun _ _ hb => p.test_decode (decode_pack h hb))

private def everyBelow (xs : Program α (List ℕ)) (n : Program α ℕ)
    (p : Program (α × ℕ) Bool) : Program α Bool :=
  xs.every ((lt snd (n.comp fst)).neg.either p)

private theorem everyBelow_eval (xs : Program α (List ℕ)) (n : Program α ℕ)
    (p : Program (α × ℕ) Bool) (a : α) :
    (xs.everyBelow n p).eval a = (xs.every ((lt snd (n.comp fst)).neg.either p)).eval a := rfl

private def existsBelow (xs : Program α (List ℕ)) (n : Program α ℕ)
    (p : Program (α × ℕ) Bool) : Program α Bool :=
  xs.existsIn ((lt snd (n.comp fst)).both p)

private theorem existsBelow_eval (xs : Program α (List ℕ)) (n : Program α ℕ)
    (p : Program (α × ℕ) Bool) (a : α) :
    (xs.existsBelow n p).eval a = (xs.existsIn ((lt snd (n.comp fst)).both p)).eval a := rfl

private def pointEq (p q : Program α Point) : Program α Bool :=
  ((eq (fst.comp (fst.comp p)) (fst.comp (fst.comp q))).both
    (eq (snd.comp (fst.comp p)) (snd.comp (fst.comp q)))).both
    ((eq (fst.comp (snd.comp p)) (fst.comp (snd.comp q))).both
      (eq (snd.comp (snd.comp p)) (snd.comp (snd.comp q))))

private theorem pointEq_eval (p q : Program α Point) (a : α) :
    (p.pointEq q).eval a = (((eq (fst.comp (fst.comp p)) (fst.comp (fst.comp q))).both
      (eq (snd.comp (fst.comp p)) (snd.comp (fst.comp q)))).both
      ((eq (fst.comp (snd.comp p)) (fst.comp (snd.comp q))).both
        (eq (snd.comp (snd.comp p)) (snd.comp (snd.comp q))))).eval a := rfl

@[simp]
private theorem pointEq_true (p q : Program α Point) (a : α) :
    (p.pointEq q).eval a = true ↔ p.eval a = q.eval a := by
  simp [pointEq_eval, Prod.ext_iff, decide_eq_true_eq, and_assoc]

end Program

private abbrev Certificate := (ℕ × ℕ × ℕ) × List ℕ × List Point
private abbrev Input := TruncatedHexagonalSlitherLinkInstance × Certificate

namespace Program

variable {α : Type} [BitstringEncoding α]

private theorem everyBelow_true {xs : Program α (List ℕ)} {n : Program α ℕ}
    {p : Program (α × ℕ) Bool} {a : α} (h : ∀ k < n.eval a, k ∈ xs.eval a) :
    (xs.everyBelow n p).eval a = true ↔ ∀ k < n.eval a, p.eval (a, k) = true := by
  simp only [everyBelow_eval, every_eval, either_eval, neg_eval, lt_eval, comp_eval, fst_eval,
    snd_eval, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  classical
  exact ⟨fun hp k hk => (hp k (h k hk)).resolve_left (not_not_intro hk),
    fun hp k _ => or_iff_not_imp_left.mpr fun hk => hp k (not_not.mp hk)⟩

private theorem existsBelow_true {xs : Program α (List ℕ)} {n : Program α ℕ}
    {p : Program (α × ℕ) Bool} {a : α} (h : ∀ k < n.eval a, k ∈ xs.eval a) :
    (xs.existsBelow n p).eval a = true ↔ ∃ k < n.eval a, p.eval (a, k) = true := by
  simp only [existsBelow_eval, existsIn_eval, both_eval, lt_eval, comp_eval, fst_eval, snd_eval,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨k, _, hk, hp⟩ => ⟨k, hk, hp⟩, fun ⟨k, hk, hp⟩ => ⟨k, h k hk, hk, hp⟩⟩

private def edgeEq (p q : Program α (Point × Point)) : Program α Bool :=
  (((fst.comp p).pointEq (fst.comp q)).both ((snd.comp p).pointEq (snd.comp q))).either
    (((fst.comp p).pointEq (snd.comp q)).both ((snd.comp p).pointEq (fst.comp q)))

private theorem edgeEq_eval (p q : Program α (Point × Point)) (a : α) :
    (p.edgeEq q).eval a =
      ((((fst.comp p).pointEq (fst.comp q)).both ((snd.comp p).pointEq (snd.comp q))).either
        (((fst.comp p).pointEq (snd.comp q)).both ((snd.comp p).pointEq (fst.comp q)))).eval a :=
  rfl

private def edge (p : Point × Point) : Sym2 Point := s(p.1, p.2)

@[simp]
private theorem edgeEq_true (p q : Program α (Point × Point)) (a : α) :
    (p.edgeEq q).eval a = true ↔ edge (p.eval a) = edge (q.eval a) := by
  simp only [edgeEq_eval, either_eval, both_eval, Bool.or_eq_true, Bool.and_eq_true, pointEq_true,
    comp_eval, fst_eval, snd_eval, edge, Sym2.eq_iff]

private def dodecagon (c r : Program α ℕ) : List (Program α (Point × Point)) :=
  let x := (c.add c).add r.parity
  let xx := x.add (const 1)
  let xxx := x.add (const 2)
  let y := r.add (const 1)
  let p₀ := x.pair r
  let p₁ := xx.pair r
  let p₂ := xxx.pair r
  let p₃ := xxx.pair y
  let p₄ := xx.pair y
  let p₅ := x.pair y
  [ (p₀.pair p₅).pair (p₀.pair p₁), (p₀.pair p₁).pair (p₁.pair p₀),
    (p₁.pair p₀).pair (p₁.pair p₂), (p₁.pair p₂).pair (p₂.pair p₁),
    (p₂.pair p₁).pair (p₂.pair p₃), (p₂.pair p₃).pair (p₃.pair p₂),
    (p₃.pair p₂).pair (p₃.pair p₄), (p₃.pair p₄).pair (p₄.pair p₃),
    (p₄.pair p₃).pair (p₄.pair p₅), (p₄.pair p₅).pair (p₅.pair p₄),
    (p₅.pair p₄).pair (p₅.pair p₀), (p₅.pair p₀).pair (p₀.pair p₅)]

private theorem dodecagon_eval (c r : Program α ℕ) (a : α) :
    (dodecagon c r).map (fun e => edge (e.eval a)) = dodecagonSides (c.eval a) (r.eval a) := by
  simp only [dodecagon, dodecagonSides, List.map_cons, List.map_nil, edge, pair_eval, add_eval,
    const_eval, parity_eval, two_mul]

private def triangle (x y : Program α ℕ) : List (Program α (Point × Point)) :=
  let p := x.pair y
  let a := p.pair (x.pred.pair y)
  let b := p.pair ((x.add (const 1)).pair y)
  let d := p.pair (x.pair (select ((x.add y).parity.eq (const 0)) (y.add (const 1)) y.pred))
  [a.pair b, b.pair d, a.pair d]

private theorem triangle_eval (x y : Program α ℕ) (a : α) :
    (triangle x y).map (fun e => edge (e.eval a)) = triangleSides (x.eval a, y.eval a) := by
  by_cases h : (x.eval a + y.eval a) % 2 = 0 <;> simp [triangle, triangleSides, edge, h]

private def anyFixed {β : Type} [BitstringEncoding β] (xs : List (Program α β))
    (p : Program α β → Program α Bool) : Program α Bool :=
  xs.foldr (fun x q => (p x).either q) (const false)

private def allFixed {β : Type} [BitstringEncoding β] (xs : List (Program α β))
    (p : Program α β → Program α Bool) : Program α Bool :=
  xs.foldr (fun x q => (p x).both q) (const true)

private def countFixed {β : Type} [BitstringEncoding β] (xs : List (Program α β))
    (p : Program α β → Program α Bool) : Program α ℕ :=
  xs.foldr (fun x q => (select (p x) (const 1) (const 0)).add q) (const 0)

@[simp]
private theorem anyFixed_true {β : Type} [BitstringEncoding β] (xs : List (Program α β))
    (p : Program α β → Program α Bool) (a : α) :
    (anyFixed xs p).eval a = true ↔ ∃ e ∈ xs, (p e).eval a = true := by
  induction xs with
  | nil => simp [anyFixed]
  | cons e xs ih =>
    change ((p e).either (anyFixed xs p)).eval a = true ↔ _
    rw [either_eval, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (he | ⟨j, hj, hp⟩)
      · exact ⟨e, Or.inl rfl, he⟩
      · exact ⟨j, Or.inr hj, hp⟩
    · rintro ⟨j, rfl | hj, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨j, hj, hp⟩

@[simp]
private theorem allFixed_true {β : Type} [BitstringEncoding β] (xs : List (Program α β))
    (p : Program α β → Program α Bool) (a : α) :
    (allFixed xs p).eval a = true ↔ ∀ e ∈ xs, (p e).eval a = true := by
  induction xs with
  | nil => simp [allFixed]
  | cons e xs ih =>
    change ((p e).both (allFixed xs p)).eval a = true ↔ _
    rw [both_eval, Bool.and_eq_true, ih]
    exact ⟨fun ⟨he, ht⟩ _ hj => (List.mem_cons.mp hj).elim (fun h => h.symm ▸ he) (ht _),
      fun h => ⟨h _ List.mem_cons_self, fun j hj => h j (List.mem_cons_of_mem _ hj)⟩⟩

private theorem countFixed_eq {β δ : Type} [BitstringEncoding β] (xs : List (Program α β))
    (p : Program α β → Program α Bool) (a : α) (f : β → δ) (q : δ → Bool)
    (h : ∀ e ∈ xs, (p e).eval a = q (f (e.eval a))) :
    (countFixed xs p).eval a = (xs.map fun e => f (e.eval a)).countP q := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have he := h e (by simp)
    have ht := ih fun d hd => h d (by simp [hd])
    change ((select (p e) (const 1) (const 0)).add (countFixed xs p)).eval a = _
    cases hp : q (f (e.eval a)) <;>
      simp [add_eval, select_eval, const_eval, he, ht, hp, Nat.add_comm]

variable {β : Type} [BitstringEncoding β]

/-- A field from the surrounding context, viewed in the body of a frame loop. -/
private abbrev outer (p : Program α β) {γ : Type} [BitstringEncoding γ] :
    Program (α × γ) β := p.comp fst

private abbrev dGrid : Program Input (List (List ℕ)) := fst.comp fst
private abbrev tGrid : Program Input (List (List ℕ)) := snd.comp fst
private abbrev rows : Program Input ℕ := fst.comp (fst.comp snd)
private abbrev cols : Program Input ℕ := fst.comp (snd.comp (fst.comp snd))
private abbrev steps : Program Input ℕ := snd.comp (snd.comp (fst.comp snd))
private abbrev indices : Program Input (List ℕ) := fst.comp (snd.comp snd)
private abbrev listing : Program Input (List Point) := snd.comp (snd.comp snd)
private abbrev succ (n : Program α ℕ) : Program α ℕ := n.add (const 1)

private abbrev triangleCols : Program Input ℕ := (cols.add cols).add (const 2)

private abbrev bound : Program Input ℕ := (rows.add triangleCols).add steps

private def indexCheck : Program Input Bool :=
  (indices.existsIn (eq snd (const 0))).both <|
    indices.everyBelow bound (indices.outer.existsIn (eq snd (succ (snd.comp fst))))

private theorem indexCheck_true (a : Input) :
    indexCheck.eval a = true ↔ 0 ∈ indices.eval a ∧
      ∀ k ∈ indices.eval a, k < bound.eval a → k + 1 ∈ indices.eval a := by
  simp only [indexCheck, both_eval, everyBelow_eval, every_eval, existsIn_eval, either_eval,
    neg_eval, eq_eval, lt_eval, add_eval, const_eval, comp_eval, fst_eval, snd_eval,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hs⟩
    refine ⟨hz, fun k hk hlt => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hs k hk).resolve_left (not_not_intro hlt)
    exact hj
  · rintro ⟨h₀, hs⟩
    refine ⟨⟨0, h₀, rfl⟩, fun k hk => ?_⟩
    by_cases hlt : k < bound.eval a
    · exact Or.inr ⟨k + 1, hs k hk hlt, rfl⟩
    · exact Or.inl hlt

private theorem index_cover {a : Input} (h : indexCheck.eval a = true) :
    ∀ k ≤ bound.eval a, k ∈ indices.eval a := by
  obtain ⟨h₀, hs⟩ := (indexCheck_true a).mp h
  intro k
  induction k with
  | zero => exact fun _ => h₀
  | succ k ih => exact fun hk => hs k (ih (by omega)) (by omega)

private def shape : Program Input Bool :=
  (lt (const 0) rows).both <| (lt (const 0) cols).both <|
    (dGrid.lengthEq rows).both <| (tGrid.lengthEq rows.succ).both <|
    (dGrid.every (lengthEq snd cols.outer)).both <|
    tGrid.every (lengthEq snd triangleCols.outer)

private theorem shape_true (a : Input) :
    shape.eval a = true ↔
      0 < rows.eval a ∧ 0 < cols.eval a ∧ a.1.1.length = rows.eval a ∧
      a.1.2.length = rows.eval a + 1 ∧
      (∀ row ∈ a.1.1, row.length = cols.eval a) ∧
      ∀ row ∈ a.1.2, row.length = 2 * cols.eval a + 2 := by
  simp [shape, List.all_eq_true, decide_eq_true_eq, two_mul]

private theorem shape_dims {a : Input} (h : shape.eval a = true) :
    rows.eval a = height a.1 ∧ cols.eval a = width a.1 := by
  obtain ⟨hr, _, he, _, hall, _⟩ := (shape_true a).mp h
  refine ⟨he.symm, ?_⟩
  have hne : a.1.1 ≠ [] := fun hn => by rw [hn, List.length_nil] at he; omega
  cases hd : a.1.1 with
  | nil => exact (hne hd).elim
  | cons row rest =>
    have hh := hall row (by simp [hd])
    simpa [width, hd] using hh.symm

/-- All grid edges are sides of dodecagons. Both orientations are allowed. -/
private def gridEdge (ctx : Program α Input) (e : Program α (Point × Point)) : Program α Bool :=
  ((fst.comp e).pointEq (snd.comp e)).neg.both <|
    (indices.comp ctx).existsBelow (rows.comp ctx) <|
      (indices.comp ctx.outer).existsBelow (cols.comp ctx.outer) <|
        anyFixed (dodecagon snd (snd.comp fst)) (fun t => t.edgeEq e.outer.outer)

private theorem gridEdge_true (ctx : Program α Input) (e : Program α (Point × Point))
    (a : α) (hi : indexCheck.eval (ctx.eval a) = true) (hs : shape.eval (ctx.eval a) = true) :
    (gridEdge ctx e).eval a = true ↔ edge (e.eval a) ∈ (Graph (ctx.eval a).1).edgeSet := by
  have ⟨hr, hc⟩ := shape_dims hs
  have hrc : ∀ k < rows.eval (ctx.eval a), k ∈ indices.eval (ctx.eval a) :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  have hcc : ∀ k < cols.eval (ctx.eval a), k ∈ indices.eval (ctx.eval a) :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  have hrow (r : ℕ) :
      ((indices.comp ctx.outer).existsBelow (cols.comp ctx.outer)
        (anyFixed (dodecagon snd (snd.comp fst)) (fun t => t.edgeEq e.outer.outer))).eval
        (a, r) = true ↔
      ∃ c < cols.eval (ctx.eval a), edge (e.eval a) ∈ dodecagonSides c r := by
    rw [existsBelow_true (xs := indices.comp ctx.outer) (n := cols.comp ctx.outer)
      (a := (a, r)) hcc]
    refine exists_congr fun c => and_congr_right fun _ => ?_
    rw [anyFixed_true]
    simp only [edgeEq_true, comp_eval, fst_eval]
    have hd := dodecagon_eval (snd : Program ((α × ℕ) × ℕ) ℕ) (snd.comp fst) ((a, r), c)
    simp only [snd_eval, comp_eval, fst_eval] at hd
    rw [← hd, List.mem_map]
  have hr' : (ctx.eval a).2.1.1 = height (ctx.eval a).1 := hr
  have hc' : (ctx.eval a).2.1.2.1 = width (ctx.eval a).1 := hc
  unfold gridEdge
  rw [both_eval, Bool.and_eq_true, neg_eval, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    pointEq_true, existsBelow_true (xs := indices.comp ctx) (n := rows.comp ctx) (a := a) hrc]
  simp only [hrow, comp_eval, fst_eval, snd_eval, hr', hc', edge, SimpleGraph.mem_edgeSet,
    Graph, SimpleGraph.fromRel_adj, @Sym2.eq_swap _ (e.eval a).2 (e.eval a).1, or_self]
  exact ⟨fun ⟨hne, r, hr, c, hc, he⟩ => ⟨hne, c, hc, r, hr, he⟩,
    fun ⟨hne, c, hc, r, hr, he⟩ => ⟨hne, r, hr, c, hc, he⟩⟩

private abbrev vertex (k : Program α ℕ) (ctx : Program α Input) : Program α Point :=
  (listing.comp ctx).getD k default

private abbrev walkEdge (k : Program α ℕ) (ctx : Program α Input) :
    Program α (Point × Point) := (vertex k ctx).pair (vertex k.succ ctx)

private def cycleEdge (ctx : Program α Input) (e : Program α (Point × Point)) : Program α Bool :=
  (indices.comp ctx).existsBelow (steps.comp ctx) ((walkEdge snd ctx.outer).edgeEq e.outer)

private def edgeAt (l : List Point) (k : ℕ) : Sym2 Point :=
  s(l.getD k default, l.getD (k + 1) default)

private theorem cycleEdge_true (ctx : Program α Input) (e : Program α (Point × Point)) (a : α)
    (hi : indexCheck.eval (ctx.eval a) = true) :
    (cycleEdge ctx e).eval a = true ↔
    ∃ k < steps.eval (ctx.eval a), edgeAt (listing.eval (ctx.eval a)) k = edge (e.eval a) := by
  have hh : ∀ k < steps.eval (ctx.eval a), k ∈ indices.eval (ctx.eval a) :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  unfold cycleEdge
  rw [existsBelow_true (xs := indices.comp ctx) (n := steps.comp ctx) (a := a) hh]
  simp only [edgeEq_true, comp_eval, fst_eval, snd_eval, pair_eval, getD_eval,
    add_eval, const_eval, edgeAt, edge]

/-- Check all edges and distinctness of the vertices after the first one. -/
private def cycleCheck : Program Input Bool :=
  (lt (const 2) steps).both <| (listing.lengthEq steps.succ).both <|
    ((vertex (const 0) id).pointEq (vertex steps id)).both <|
    (indices.everyBelow steps (gridEdge fst (walkEdge snd fst))).both <|
    indices.everyBelow steps <|
      indices.outer.everyBelow steps.outer <|
        (lt (snd.comp fst) snd).neg.either <|
          ((vertex (succ (snd.comp fst)) (fst.comp fst)).pointEq
            (vertex (succ snd) (fst.comp fst))).neg

private theorem cycleCheck_true {a : Input} (hi : indexCheck.eval a = true)
    (hs : shape.eval a = true) :
    cycleCheck.eval a = true ↔
    3 ≤ steps.eval a ∧ (listing.eval a).length = steps.eval a + 1 ∧
    (listing.eval a).getD 0 default = (listing.eval a).getD (steps.eval a) default ∧
    (∀ k < steps.eval a, (Graph a.1).Adj ((listing.eval a).getD k default)
      ((listing.eval a).getD (k + 1) default)) ∧
    ∀ j < steps.eval a, ∀ k < steps.eval a, j < k →
      (listing.eval a).getD (j + 1) default ≠ (listing.eval a).getD (k + 1) default := by
  have hc : ∀ k < steps.eval a, k ∈ indices.eval a :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  unfold cycleCheck
  simp only [both_eval, Bool.and_eq_true, lt_eval, const_eval, decide_eq_true_eq, lengthEq_eval,
    add_eval, pointEq_true, getD_eval]
  rw [everyBelow_true hc, everyBelow_true hc]
  have hg (k : ℕ) :=
    gridEdge_true (fst : Program (Input × ℕ) Input) (walkEdge snd fst) (a, k) hi hs
  simp only [hg, edge, pair_eval, getD_eval, comp_eval, fst_eval, snd_eval,
    add_eval, const_eval, SimpleGraph.mem_edgeSet]
  have ht (j : ℕ) := everyBelow_true (p := (lt (snd.comp fst) snd).neg.either
    (((vertex (succ (snd.comp fst)) (fst.comp fst)).pointEq
      (vertex (succ snd) (fst.comp fst))).neg)) (a := (a, j))
      (xs := indices.outer) (n := steps.outer) (by exact hc)
  simp only [ht, either_eval, neg_eval, lt_eval, comp_eval, fst_eval, snd_eval,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, or_iff_not_imp_left, not_not]
  simp only [ne_eq, decide_eq_true_eq, pointEq_true, getD_eval, comp_eval, fst_eval, snd_eval,
    add_eval, const_eval, Program.id_eval]
  exact and_congr Nat.lt_iff_add_one_le Iff.rfl

/-- A clue with entry zero imposes no constraint. Positive entries store the count plus one. -/
private def faceCheck (ctx : Program α Input) (sides : List (Program α (Point × Point)))
    (clue : Program α ℕ) (checkFace : Bool) : Program α Bool :=
  (clue.eq (const 0)).either <|
    (if checkFace then allFixed sides (gridEdge ctx) else const true).both <|
      (countFixed sides (cycleEdge ctx)).succ.eq clue

private theorem edgeAt_mem {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    (p : (Graph i).Walk u u) (e : Sym2 Point) :
    (∃ k < p.length, edgeAt p.support k = e) ↔ e ∈ p.edges := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [p.mk_mem_edges_iff_exists]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have h₀ : k < p.support.length := by rw [p.length_support]; omega
    have h₁ : k + 1 < p.support.length := by rw [p.length_support]; omega
    simp only [edgeAt, List.getD_eq_getElem _ _ h₀, List.getD_eq_getElem _ _ h₁,
      p.getVert_eq_support_getElem hk.le, p.getVert_eq_support_getElem hk]

private theorem faceCheck_true (ctx : Program α Input) (es : List (Program α (Point × Point)))
    (clue : Program α ℕ) (faces : Bool) (a : α)
    (hi : indexCheck.eval (ctx.eval a) = true) (hs : shape.eval (ctx.eval a) = true)
    {u : Point} (p : (Graph (ctx.eval a).1).Walk u u)
    (hsteps : steps.eval (ctx.eval a) = p.length) (hl : listing.eval (ctx.eval a) = p.support) :
    (faceCheck ctx es clue faces).eval a = true ↔
      (0 < clue.eval a → (faces = true →
        ∀ e ∈ es.map (fun t => edge (t.eval a)), e ∈ (Graph (ctx.eval a).1).edgeSet) ∧
        (es.map (fun t => edge (t.eval a))).countP (· ∈ p.edges) + 1 = clue.eval a) := by
  let q : Sym2 Point → Bool := fun e => decide (e ∈ p.edges)
  have hq (t : Program α (Point × Point)) :
      (cycleEdge ctx t).eval a = q (edge (t.eval a)) := by
    rw [Bool.eq_iff_iff, cycleEdge_true ctx t a hi, hsteps, hl, edgeAt_mem]
    simp only [q, decide_eq_true_eq]
  have hn : (countFixed es (cycleEdge ctx)).eval a =
      (es.map (fun t => edge (t.eval a))).countP q :=
    countFixed_eq es _ a edge q (fun t _ => hq t)
  have hg : (allFixed es (gridEdge ctx)).eval a = true ↔
      ∀ e ∈ es.map (fun t => edge (t.eval a)), e ∈ (Graph (ctx.eval a).1).edgeSet := by
    simp only [allFixed_true, List.mem_map]
    constructor
    · rintro h e ⟨t, ht, rfl⟩
      exact (gridEdge_true ctx t a hi hs).mp (h t ht)
    · intro h t ht
      exact (gridEdge_true ctx t a hi hs).mpr (h _ ⟨t, ht, rfl⟩)
  cases faces <;> simp only [faceCheck, either_eval, both_eval, Bool.or_eq_true,
    Bool.and_eq_true, eq_eval, decide_eq_true_eq, const_eval, add_eval, hn, Bool.false_eq_true,
    eq_self, false_implies, true_implies, ite_false, ite_true, true_and, hg] <;>
    rw [or_iff_not_imp_left, Nat.pos_iff_ne_zero]

private def checkDodecagons : Program Input Bool :=
  indices.everyBelow rows <|
    indices.outer.everyBelow cols.outer <|
      faceCheck (fst.comp fst) (dodecagon snd (snd.comp fst))
        ((dGrid.outer.outer.getD (snd.comp fst) []).getD snd 0) false

private def checkTriangles : Program Input Bool :=
  indices.everyBelow rows.succ <|
    indices.outer.everyBelow triangleCols.outer <|
      faceCheck (fst.comp fst) (triangle snd (snd.comp fst))
        ((tGrid.outer.outer.getD (snd.comp fst) []).getD snd 0) true

private theorem checkDodecagons_true {a : Input} (hi : indexCheck.eval a = true)
    (hs : shape.eval a = true) {u : Point} (p : (Graph a.1).Walk u u)
    (hm : steps.eval a = p.length) (hl : listing.eval a = p.support) :
    checkDodecagons.eval a = true ↔
    ∀ r < height a.1, ∀ c < width a.1, 0 < dodecagonClue a.1 c r →
      (dodecagonSides c r).countP (· ∈ p.edges) + 1 = dodecagonClue a.1 c r := by
  obtain ⟨hr, hw⟩ := shape_dims hs
  have hrow : ∀ k < rows.eval a, k ∈ indices.eval a :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  have hcol : ∀ k < cols.eval a, k ∈ indices.eval a :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  unfold checkDodecagons
  rw [everyBelow_true hrow, hr]
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  rw [everyBelow_true (xs := indices.outer) (n := cols.outer) (a := (a, r)) hcol]
  rw [show (cols.outer : Program (Input × ℕ) ℕ).eval (a, r) = width a.1 from hw]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [faceCheck_true (fst.comp fst) _ _ _ ((a, r), c) hi hs p hm hl, dodecagon_eval]
  exact imp_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨fun hf => absurd hf (by decide), h⟩⟩

private theorem checkTriangles_true {a : Input} (hi : indexCheck.eval a = true)
    (hs : shape.eval a = true) {u : Point} (p : (Graph a.1).Walk u u)
    (hm : steps.eval a = p.length) (hl : listing.eval a = p.support) :
    checkTriangles.eval a = true ↔
    ∀ y ≤ height a.1, ∀ x ≤ 2 * width a.1 + 1, 0 < triangleClue a.1 x y →
      (∀ e ∈ triangleSides (x, y), e ∈ (Graph a.1).edgeSet) ∧
      (triangleSides (x, y)).countP (· ∈ p.edges) + 1 = triangleClue a.1 x y := by
  obtain ⟨hr, hw⟩ := shape_dims hs
  have hrow : ∀ k < rows.succ.eval a, k ∈ indices.eval a :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  have hcol : ∀ k < triangleCols.eval a, k ∈ indices.eval a :=
    fun k hk => index_cover hi k (by simp only [add_eval, const_eval] at hk ⊢; omega)
  unfold checkTriangles
  rw [everyBelow_true hrow]
  simp only [add_eval, const_eval, hr, Nat.lt_succ_iff]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  rw [everyBelow_true (xs := indices.outer) (n := triangleCols.outer) (a := (a, y)) hcol]
  have htc : (triangleCols.outer : Program (Input × ℕ) ℕ).eval (a, y) = 2 * width a.1 + 1 + 1 := by
    change cols.eval a + cols.eval a + 2 = _
    rw [hw]
    omega
  rw [htc]
  refine forall_congr' fun x => ?_
  rw [Nat.lt_succ_iff]
  refine imp_congr_right fun _ => ?_
  rw [faceCheck_true (fst.comp fst) _ _ _ ((a, y), x) hi hs p hm hl, triangle_eval]
  exact imp_congr_right fun _ => ⟨fun h => ⟨h.1 rfl, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩

private def check : Program Input Bool :=
  indexCheck.both <| shape.both <| cycleCheck.both <|
    checkDodecagons.both checkTriangles

end Program

open Program (check indexCheck indexCheck_true index_cover shape shape_true shape_dims
  cycleCheck_true checkDodecagons_true checkTriangles_true)

open SimpleGraph.Walk

private theorem walk_of_check {a : Input} (hi : Program.indexCheck.eval a = true)
    (hs : Program.shape.eval a = true) (hc : Program.cycleCheck.eval a = true) :
    ∃ u, ∃ p : (Graph a.1).Walk u u, p.IsCycle ∧
      Program.steps.eval a = p.length ∧ Program.listing.eval a = p.support := by
  obtain ⟨hm, hl, he, ha, hn⟩ := (cycleCheck_true hi hs).mp hc
  let l := Program.listing.eval a
  let m := Program.steps.eval a
  have hne : l ≠ [] := by
    intro hz
    have : l.length = m + 1 := hl
    simp [hz] at this
  have hchain : l.IsChain (Graph a.1).Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j < m := by change l.length = m + 1 at hl; omega
    have ha' : (Graph a.1).Adj (l.getD j default) (l.getD (j + 1) default) := ha j hj'
    simpa only [List.getD_eq_getElem _ _ (by omega : j < l.length),
      List.getD_eq_getElem _ _ hj] using ha'
  have hclosed : l.head hne = l.getLast hne := by
    rw [List.head_eq_getElem, List.getLast_eq_getElem]
    change l.getD 0 default = l.getD m default at he
    have hlen : l.length = m + 1 := hl
    have hlast : l.length - 1 = m := by omega
    simpa only [List.getD_eq_getElem _ _ (by omega : 0 < l.length),
      List.getD_eq_getElem _ _ (by omega : m < l.length), hlast] using he
  let q := ofSupport l hne hchain
  let p : (Graph a.1).Walk (l.head hne) (l.head hne) := q.copy rfl hclosed.symm
  have hp : p.length = m := by
    have hlen : l.length = m + 1 := hl
    simp [p, q, length_ofSupport, hlen]
  have hpne : ¬p.Nil := by
    rw [not_nil_iff_lt_length, hp]
    omega
  have hps : p.support = l := by simp [p, q, support_ofSupport]
  refine ⟨l.head hne, p, ?_, hp.symm, hps.symm⟩
  rw [isCycle_iff_isPath_tail_and_le_length, isPath_def, p.support_tail_of_not_nil hpne, hps, hp]
  refine ⟨?_, hm⟩
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro j k hj hk hjk heq
  have hlen : l.length = m + 1 := hl
  have hj' : j < m := by simpa [List.length_tail, hlen] using hj
  have hk' : k < m := by simpa [List.length_tail, hlen] using hk
  simp only [List.getElem_tail] at heq
  have hget (t : ℕ) (ht : t < m) :
      l.getD (t + 1) default = l[t + 1]'(by omega) :=
    List.getD_eq_getElem _ _ _
  exact hn j hj' k hk' hjk (by rw [hget j hj', hget k hk', heq])

private theorem check_sound {a : Input} (h : check.eval a = true) :
    WellFormed a.1 ∧ TruncatedHexagonalSlitherLinkFeasible a.1 := by
  obtain ⟨hi, hs, hc, hd, ht⟩ :
      indexCheck.eval a = true ∧ shape.eval a = true ∧ Program.cycleCheck.eval a = true ∧
        Program.checkDodecagons.eval a = true ∧ Program.checkTriangles.eval a = true := by
    simpa only [check, Program.both_eval, Bool.and_eq_true] using h
  obtain ⟨u, p, hp, hm, hl⟩ := walk_of_check hi hs hc
  have hdc := (checkDodecagons_true hi hs p hm hl).mp hd
  have htc := (checkTriangles_true hi hs p hm hl).mp ht
  obtain ⟨hr, hw⟩ := shape_dims hs
  obtain ⟨hh, hww, _, htlen, hdlen, hts⟩ := (shape_true a).mp hs
  rw [hr] at hh htlen
  rw [hw] at hww hdlen hts
  exact ⟨⟨hh, hww, hdlen, htlen, hts, fun y hy x hx hc' => (htc y hy x hx hc').1⟩,
    u, p, hp, hdc, fun y hy x hx hc' => (htc y hy x hx hc').2⟩

private def makeCertificate {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    (p : (Graph i).Walk u u) : Certificate :=
  ((height i, width i, p.length),
    List.range (height i + (width i + width i + 2) + p.length + 1), p.support)

private theorem check_complete {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    (p : (Graph i).Walk u u) (hp : p.IsCycle) (hw : WellFormed i)
    (hd : ∀ r < height i, ∀ c < width i, 0 < dodecagonClue i c r →
      (dodecagonSides c r).countP (· ∈ p.edges) + 1 = dodecagonClue i c r)
    (ht : ∀ y ≤ height i, ∀ x ≤ 2 * width i + 1, 0 < triangleClue i x y →
      (triangleSides (x, y)).countP (· ∈ p.edges) + 1 = triangleClue i x y) :
    check.eval (i, makeCertificate p) = true := by
  let a : Input := (i, makeCertificate p)
  have hi : indexCheck.eval a = true := by
    rw [indexCheck_true]
    let n := height i + (width i + width i + 2) + p.length
    change 0 ∈ List.range (n + 1) ∧
      ∀ k ∈ List.range (n + 1), k < n → k + 1 ∈ List.range (n + 1)
    simp only [List.mem_range]
    exact ⟨Nat.zero_lt_succ n, fun k _ hk => Nat.succ_lt_succ hk⟩
  have hs : shape.eval a = true := by
    apply (shape_true a).mpr
    exact ⟨hw.1, hw.2.1, rfl, hw.2.2.2.1, hw.2.2.1, hw.2.2.2.2.1⟩
  have hc : Program.cycleCheck.eval a = true := by
    apply (cycleCheck_true hi hs).mpr
    change 3 ≤ p.length ∧ p.support.length = p.length + 1 ∧
      p.support.getD 0 default = p.support.getD p.length default ∧
      (∀ k < p.length, (Graph i).Adj (p.support.getD k default)
        (p.support.getD (k + 1) default)) ∧
      ∀ j < p.length, ∀ k < p.length, j < k →
        p.support.getD (j + 1) default ≠ p.support.getD (k + 1) default
    have hd' (k : ℕ) (hk : k ≤ p.length) : p.support.getD k default = p.getVert k := by
      rw [p.getVert_eq_support_getElem hk, List.getD_eq_getElem _ _ (by
      rw [p.length_support]
      omega)]
    refine ⟨hp.isCircuit.three_le_length, p.length_support, ?_, ?_, ?_⟩
    · rw [hd' 0 (Nat.zero_le _), hd' p.length le_rfl, getVert_zero, getVert_length]
    · intro k hk
      rw [hd' k hk.le, hd' (k + 1) hk]
      exact p.adj_getVert_succ hk
    · intro j hj k hk hjk he
      have hnd := hp.support_nodup
      have hlen := p.length_support
      rw [List.getD_eq_getElem _ _ (by omega : j + 1 < p.support.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < p.support.length)] at he
      have hji : j < p.support.tail.length := by simp [List.length_tail, hlen, hj]
      have hki : k < p.support.tail.length := by simp [List.length_tail, hlen, hk]
      have hk' := (hnd.getElem_inj_iff (hi := hji) (hj := hki)).mp (by simpa using he)
      omega
  have hd' := (checkDodecagons_true hi hs p rfl rfl).mpr hd
  have ht' := (checkTriangles_true hi hs p rfl rfl).mpr
    (fun y hy x hx hc => ⟨hw.2.2.2.2.2 y hy x hx hc, ht y hy x hx hc⟩)
  change check.eval a = true
  simpa only [check, Program.both_eval, Bool.and_eq_true] using
    And.intro hi (And.intro hs (And.intro hc (And.intro hd' ht')))

/-- The list of all grid sides, retaining shared sides once for each incident dodecagon. -/
private def boardSides (i : TruncatedHexagonalSlitherLinkInstance) : List (Sym2 Point) :=
  (List.range (height i)).flatMap fun r =>
    (List.range (width i)).flatMap fun c => dodecagonSides c r

private theorem adj_side {i : TruncatedHexagonalSlitherLinkInstance} {v w : Point}
    (h : (Graph i).Adj v w) :
    ∃ c < width i, ∃ r < height i, s(v, w) ∈ dodecagonSides c r := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h' | h'
  · exact h'
  · rw [Sym2.eq_swap]
    exact h'

private theorem cycle_length {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    {p : (Graph i).Walk u u} (hp : p.IsCycle) : p.length ≤ height i * (width i * 12) := by
  have hs : ∀ e ∈ p.edges, e ∈ boardSides i := by
    intro e he
    induction e using Sym2.ind with
    | _ v w =>
      obtain ⟨c, hc, r, hr, h⟩ := adj_side (p.adj_of_mem_edges he)
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, h⟩⟩
  have hb : (boardSides i).length = height i * (width i * 12) := by
    have h (l : List ℕ) (r : ℕ) :
        (l.flatMap fun c => dodecagonSides c r).length = l.length * 12 := by
      induction l with
      | nil => simp
      | cons _ _ ih =>
        simp [dodecagonSides, Nat.add_mul, Nat.add_comm]
        omega
    simp only [boardSides, List.length_flatMap, h, List.map_const', List.sum_replicate_nat,
      List.length_range]
  simpa only [length_edges, hb] using (hp.isCircuit.isTrail.edges_nodup.subperm hs).length_le

private def within (n : ℕ) (v : Point) : Prop :=
  v.1.1 ≤ n ∧ v.1.2 ≤ n ∧ v.2.1 ≤ n ∧ v.2.2 ≤ n

private theorem side_endpoint {i : TruncatedHexagonalSlitherLinkInstance} {v w : Point}
    (h : (Graph i).Adj v w) (n : ℕ) (hw : width i ≤ n) (hh : height i ≤ n) :
    within (2 * n + 1) v := by
  obtain ⟨c, hc, r, hr, he⟩ := adj_side h
  simp only [dodecagonSides, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he <;>
    rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    simp only [within] <;> omega

private theorem support_endpoint {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    {p : (Graph i).Walk u u} (hp : p.IsCycle) (n : ℕ)
    (hw : width i ≤ n) (hh : height i ≤ n) (v : Point) (hv : v ∈ p.support) :
    within (2 * n + 1) v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  have hl := p.length_support
  by_cases h : k < p.length
  · rw [← p.getVert_eq_support_getElem h.le]
    exact side_endpoint (p.adj_getVert_succ h) n hw hh
  · have he : k = p.length := by omega
    subst k
    rw [← p.getVert_eq_support_getElem le_rfl, getVert_length, ← p.getVert_zero]
    exact side_endpoint (p.adj_getVert_succ (by have := hp.isCircuit.three_le_length; omega))
      n hw hh

private theorem point_code_length {n : ℕ} {v : Point} (h : within n v) :
    (bitEncode v).length ≤ 9 * n + 4 := by
  have size (k : ℕ) (hk : k ≤ n) : k.size ≤ n :=
    Nat.size_le.mpr (hk.trans_lt Nat.lt_two_pow_self)
  obtain ⟨ha, hb, hc, hd⟩ := h
  change (delimit (delimit (bitEncode v.1.1) ++ bitEncode v.1.2) ++
    (delimit (bitEncode v.2.1) ++ bitEncode v.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := size _ ha
  have := size _ hb
  have := size _ hc
  have := size _ hd
  omega

private theorem list_code_length {α : Type} [BitstringEncoding α] (xs : List α) (s : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ s) :
    (bitEncode xs).length ≤ xs.length * (2 * s + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hx := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ (xs.length + 1) * (2 * s + 1)
    simp only [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

private theorem dimensions_le {i : TruncatedHexagonalSlitherLinkInstance} {x : Bits}
    (hx : bitDecode x = some i) : height i ≤ x.length ∧ width i ≤ x.length := by
  have hh : height i ≤ x.length := decoded_fst_list_length_le hx
  obtain ⟨s, t, rfl, hs, _⟩ := decoded_pair_parts hx
  have hw : width i ≤ s.length := by
    cases he : i.1 with
    | nil => simp [width, he]
    | cons row rest =>
      rw [he] at hs
      change (undelimitBlocks s).bind (List.mapM bitDecode) = some (row :: rest) at hs
      obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp hs
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
        have hhead : bitDecode b = some row := by
          have hf := List.mapM_eq_some_iff_forall₂.mp hbs
          cases hf with
          | cons hd _ => exact hd
        have hl := decoded_list_length_le hhead
        rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
        simp only [width, he, List.headD_cons, List.map_cons, List.flatten_cons,
          List.length_append, length_delimit]
        omega
  exact ⟨hh, by simp only [List.length_append, length_delimit]; omega⟩

private theorem certificate_length {i : TruncatedHexagonalSlitherLinkInstance} {x : Bits}
    (hx : bitDecode x = some i) {u : Point} {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    (bitEncode (makeCertificate p)).length ≤ 10000 * (x.length + 1) ^ 4 := by
  obtain ⟨hh, hw⟩ := dimensions_le hx
  let n := x.length + 1
  have hn : 1 ≤ n := by omega
  have hhn : height i ≤ n := by omega
  have hwn : width i ≤ n := by omega
  have hn₂ : n ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n hn
  have hn₄ : n ^ 2 ≤ n ^ 4 := by
    rw [pow_two n]
    have h := Nat.mul_le_mul hn₂ hn₂
    simpa only [← pow_add] using h
  have hm : p.length ≤ 12 * n ^ 2 := by
    have h := (cycle_length hp).trans (Nat.mul_le_mul hhn (Nat.mul_le_mul_right 12 hwn))
    simpa [pow_two, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using h
  let m := height i + (width i + width i + 2) + p.length + 1
  have hmn : m ≤ 18 * n ^ 2 := by dsimp [m]; omega
  have hsupport : p.support.length ≤ 13 * n ^ 2 := by rw [p.length_support]; omega
  have hcoords : ∀ v ∈ p.support, (bitEncode v).length ≤ 31 * n := by
    intro v hv
    have h := point_code_length (support_endpoint hp n hwn hhn v hv)
    omega
  have hv := (list_code_length p.support (31 * n) hcoords).trans
    (Nat.mul_le_mul hsupport (by omega : 2 * (31 * n) + 1 ≤ 63 * n))
  have hv' : (bitEncode p.support).length ≤ 819 * n ^ 4 := by
    have h₃ : n ^ 2 * n ≤ n ^ 4 := by
      have h := Nat.mul_le_mul_left (n ^ 2) hn₂
      rw [← pow_add] at h
      exact h
    nlinarith only [hv, Nat.mul_le_mul_left 819 h₃]
  have hi := (list_nat_encode_length_le (List.range m) (18 * n ^ 2) (by
    intro k hk
    have h := List.mem_range.mp hk
    exact Nat.size_le.mpr ((h.le.trans hmn).trans_lt Nat.lt_two_pow_self))).trans
      (Nat.mul_le_mul (by simpa using hmn) (by omega : 2 * (18 * n ^ 2) + 1 ≤ 37 * n ^ 2))
  have hi' : (bitEncode (List.range m)).length ≤ 666 * n ^ 4 := by
    nlinarith only [hi]
  have hds (k : ℕ) (hk : k ≤ 12 * n ^ 2) : k.size ≤ 12 * n ^ 2 :=
    Nat.size_le.mpr (hk.trans_lt Nat.lt_two_pow_self)
  have ha := hds _ (by omega : height i ≤ 12 * n ^ 2)
  have hb := hds _ (by omega : width i ≤ 12 * n ^ 2)
  have hc := hds _ hm
  change (delimit (delimit (bitEncode (height i)) ++
    (delimit (bitEncode (width i)) ++ bitEncode p.length)) ++
    (delimit (bitEncode (List.range m)) ++ bitEncode p.support)).length ≤ 10000 * n ^ 4
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private def verifyRaw (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  (bitDecode (α := TruncatedHexagonalSlitherLinkInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome && check.test s

private theorem verifyRaw_time : IsPolyTime verifyRaw := by
  have hN := polyDecodable_nat
  have hG := polyDecodable_list (polyDecodable_list hN)
  have hP := polyDecodable_prod (polyDecodable_prod hN hN) (polyDecodable_prod hN hN)
  have hC : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_prod hN (polyDecodable_prod hN hN))
      (polyDecodable_prod (polyDecodable_list hN) (polyDecodable_list hP))
  exact combine Bool.and
    (combine Bool.and (polyDecodable_prod hG hG _ polyFirstFrame) (hC _ polyAfterFrame))
    (polyHead check.time)

private def verify (z : Bits × Bits) : Bool := verifyRaw (delimit z.1 ++ z.2)

private theorem verify_time : IsPolyTime verify := by
  have h := (polyBlocks [] (fun b => [b]) (fun _ => []) :
    IsPolyTime unframeBits)
  apply polyFromRaw ((polyPack (polyFirstFrame.comp h) (polyAfterFrame.comp h)).comp verifyRaw_time)
  rintro ⟨x, w⟩
  change verifyRaw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **TRUNCATED HEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem truncatedHexagonalSlitherLink_mem_NP :
    truncatedHexagonalSlitherLinkDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10000 * (Polynomial.X + 1) ^ 4, verify, verify_time, fun x => ?_⟩
  cases hx : bitDecode (α := TruncatedHexagonalSlitherLinkInstance) x with
  | none => simp [truncatedHexagonalSlitherLinkDec, hx, verify, verifyRaw]
  | some i =>
    simp only [truncatedHexagonalSlitherLinkDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, u, p, hp, hd, ht⟩
      have hc := bitDecode_bitEncode (makeCertificate p)
      refine ⟨bitEncode (makeCertificate p), by simpa using certificate_length hx hp, ?_⟩
      have hv := check.test_decode (Program.decode_pack hx hc)
      simp [verify, verifyRaw, hx, hc, hv, check_complete p hp hw hd ht]
    · rintro ⟨w, -, h⟩
      cases hcert : bitDecode (α := Certificate) w with
      | none => simp [verify, verifyRaw, hx, hcert] at h
      | some c =>
        have hv := check.test_decode (Program.decode_pack hx hcert)
        apply check_sound (a := (i, c))
        simpa [verify, verifyRaw, hx, hcert, hv] using h

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
