/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# N-QUEENS COMPLETION belongs to NP

Source:
I. P. Gent, C. Jefferson and P. Nightingale, "Complexity of n-Queens Completion",
Journal of Artificial Intelligence Research 59 (2017), 815-848, doi:10.1613/jair.5512
(Problem 2; Theorem 37).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

/-!
# N-QUEENS COMPLETION belongs to NP

Following Gent, Jefferson and Nightingale (2017), a queen is a pair `(α, β)` of natural
numbers: `α` is its column and `β` its row. Two queens attack each other when they are not
equal and share a column, a row, a sum-diagonal `α + β`, or a difference-diagonal `α - β`
(an integer). A solution to `n`-Queens (for `n ≥ 1`) is a set of `n` queens that all fit on
board size `n` (both coordinates below `n`) and no two of which attack each other.

INSTANCE: an integer `n ≥ 1` and a set `P` of queens that all fit on board size `n`, no two of
which have the same column or the same row.
QUESTION: is there a solution `S` to `n`-Queens with `P ⊆ S`?

As in the source, the queens of `P` need not be mutually non-attacking along diagonals (if two
of them attack on a diagonal, the answer is no).

The instance is the `n × n` board, row by row: entry `α` of row `β` is `true` when the queen
`(α, β)` is in `P`. The source assumes that the encoding of an instance has size bounded below
by `n` and polynomial in `n`; the explicit board (`n²` cells) meets this, while a binary `n`
with a list of `P` would not (a solution lists `n` queens).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The certificate gives one column per row in unary, as the length of a frame payload.
Since a solution uses every column, those lengths also enumerate the indices needed for
both loops over the board. The verifier checks coverage by checking for `n - 1` and closure
under predecessors. Concatenating payloads adds their lengths, so the diagonal tests use
only length comparisons.
-/

/-- An instance: the board row by row, `true` for a placed queen. -/
abbrev NQueensCompletionInstance := List (List Bool)

/-- The board size `n` (the number of rows). -/
def size (i : NQueensCompletionInstance) : ℕ := i.length

/-- The queen `(α, β)` (column `α`, row `β`) is placed: entry `α` of row `β` is `true`. -/
def Placed (i : NQueensCompletionInstance) (q : ℕ × ℕ) : Prop :=
  (i.getD q.2 []).getD q.1 false = true

/-- Queen `q` attacks queen `q'`: they are not equal and share a column, a row, a
sum-diagonal, or a difference-diagonal. -/
def Attacks (q q' : ℕ × ℕ) : Prop :=
  q ≠ q' ∧ (q.1 = q'.1 ∨ q.2 = q'.2 ∨ q.1 + q.2 = q'.1 + q'.2 ∨
    (q.1 : ℤ) - q.2 = (q'.1 : ℤ) - q'.2)

/-- Well-formedness: `n ≥ 1`, the board is `n × n`, and no two placed queens share a row or a
column. -/
def WellFormed (i : NQueensCompletionInstance) : Prop :=
  1 ≤ size i ∧ (∀ row ∈ i, row.length = size i) ∧
    (∀ β < size i, ∀ α < size i, ∀ α' < size i, Placed i (α, β) → Placed i (α', β) → α = α') ∧
    ∀ α < size i, ∀ β < size i, ∀ β' < size i, Placed i (α, β) → Placed i (α, β') → β = β'

/-- Some solution `S` to `n`-Queens (`n` queens on board size `n`, no two attacking) contains
every placed queen. -/
def NQueensCompletionFeasible (i : NQueensCompletionInstance) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ q ∈ S, q.1 < size i ∧ q.2 < size i) ∧ S.card = size i ∧
    (∀ q ∈ S, ∀ q' ∈ S, ¬ Attacks q q') ∧
    ∀ α < size i, ∀ β < size i, Placed i (α, β) → (α, β) ∈ S

open Classical in
/-- N-QUEENS COMPLETION as a decision problem over bitstrings. -/
noncomputable def nQueensCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NQueensCompletionInstance) x with
  | some i => decide (WellFormed i ∧ NQueensCompletionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### From sets of queens to column functions and back -/

private def Compatible (i : NQueensCompletionInstance) (f : ℕ → ℕ) (r a : ℕ) : Prop :=
  (Placed i (a, r) → a = f r) ∧ ¬ Attacks (f r, r) (f a, a)

private theorem solution_of_columns {i : NQueensCompletionInstance} {f : ℕ → ℕ}
    (hn : 1 ≤ size i) (hs : ∀ row ∈ i, row.length = size i)
    (hb : ∀ r < size i, f r < size i)
    (hc : ∀ r < size i, ∀ a < size i, Compatible i f r a) :
    WellFormed i ∧ NQueensCompletionFeasible i := by
  let q (r : ℕ) := (f r, r)
  refine ⟨⟨hn, hs, ?_, ?_⟩, (Finset.range (size i)).image q, ?_, ?_, ?_, ?_⟩
  · intro r hr a ha b h' h₁ h₂
    exact ((hc r hr a ha).1 h₁).trans ((hc r hr b h').1 h₂).symm
  · intro a ha r hr s hs' h₁ h₂
    by_contra h
    exact (hc r hr s hs').2 ⟨fun e => h (congrArg Prod.snd e),
      Or.inl (((hc r hr a ha).1 h₁).symm.trans ((hc s hs' a ha).1 h₂))⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hb r (Finset.mem_range.mp hr), Finset.mem_range.mp hr⟩
  · rw [Finset.card_image_of_injOn (fun _ _ _ _ e => congrArg Prod.snd e), Finset.card_range]
  · intro p hp p' hp'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hp'
    exact (hc r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs')).2
  · intro a ha r hr h
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, Prod.ext ((hc r hr a ha).1 h).symm rfl⟩

private theorem columns_of_solution {i : NQueensCompletionInstance}
    (hf : NQueensCompletionFeasible i) :
    ∃ f : ℕ → ℕ, (∀ r < size i, f r < size i) ∧ (∀ a < size i, ∃ r < size i, f r = a) ∧
      ∀ r < size i, ∀ a < size i, Compatible i f r a := by
  obtain ⟨S, bound, card, safe, placed⟩ := hf
  have full (g : ℕ × ℕ → ℕ) (b : ∀ p ∈ S, g p < size i)
      (inj : Set.InjOn g S) : S.image g = Finset.range (size i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (b p hp)
    · rw [Finset.card_image_of_injOn inj, card, Finset.card_range]
  have row : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    by_contra ne
    exact safe p hp q hq ⟨ne, Or.inr (Or.inl e)⟩
  have rows := full Prod.snd (fun p hp => (bound p hp).2) row
  have cols := full Prod.fst (fun p hp => (bound p hp).1) (by
    intro p hp q hq e
    by_contra ne
    exact safe p hp q hq ⟨ne, Or.inl e⟩)
  have existsCol : ∀ r : ℕ, ∃ a, r < size i → (a, r) ∈ S := by
    intro r
    by_cases hr : r < size i
    · obtain ⟨⟨a, b⟩, h, e⟩ := Finset.mem_image.mp (rows.symm ▸ Finset.mem_range.mpr hr :
        r ∈ S.image Prod.snd)
      change b = r at e
      exact ⟨a, fun _ => e ▸ h⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose f h using existsCol
  have uniq (a r : ℕ) (hr : r < size i) (ha : (a, r) ∈ S) : a = f r :=
    congrArg Prod.fst (row ha (h r hr) rfl)
  refine ⟨f, fun r hr => (bound _ (h r hr)).1, ?_, fun r hr a ha =>
    ⟨fun hp => uniq a r hr (placed a ha r hr hp), safe _ (h r hr) _ (h a ha)⟩⟩
  intro a ha
  obtain ⟨⟨b, r⟩, hp, e⟩ := Finset.mem_image.mp (cols.symm ▸ Finset.mem_range.mpr ha :
    a ∈ S.image Prod.fst)
  have hr := (bound _ hp).2
  exact ⟨r, hr, (uniq b r hr hp).symm.trans e⟩

/-! ### The raw verifier -/

private abbrev Bits := List Bool

private def square (x p : Bits) : Bool :=
  frameCountEq (encodeNat (p.length + 1)) x &&
    allF frameCountEq (encodeNat (p.length + 1)) x

private def predecessor (p q : Bits) : Bool := decide (p.length = q.length + 1)

private def indexOK (xw p : Bits) : Bool :=
  frameLt (encodeNat p.length) (firstFrame xw) &&
    (p.isEmpty || anyF predecessor p (afterFrame xw))

-- `r` and `a` serve as two row indices, and `a` also serves as a column index in row `r`.
private def pairOK (x w r a : Bits) : Bool :=
  let c := frameAt (encodeNat r.length) w
  let d := frameAt (encodeNat a.length) w
  let cell := frameAt (encodeNat a.length) (frameAt (encodeNat r.length) x)
  (!cell.headD false || decide (a.length = c.length)) &&
    (decide (r.length = a.length) ||
      (!decide (c.length = d.length) && !decide ((c ++ r).length = (d ++ a).length) &&
        !decide ((c ++ a).length = (d ++ r).length)))

private def inner (xwr a : Bits) : Bool :=
  pairOK (firstFrame xwr) (firstFrame (afterFrame xwr)) (afterFrame (afterFrame xwr)) a

private def outer (xw r : Bits) : Bool :=
  allF inner (delimit (firstFrame xw) ++ (delimit (afterFrame xw) ++ r)) (afterFrame xw)

private def verify (z : Bits × Bits) : Bool :=
  let x := z.1
  let w := z.2
  (bitDecode (α := NQueensCompletionInstance) x).isSome && anyF square x w &&
    allF indexOK (delimit x ++ w) w && allF outer (delimit x ++ w) w

private theorem square_iff {i : NQueensCompletionInstance} {x : Bits}
    (hx : bitDecode x = some i) (p : Bits) :
    square x p = true ↔ size i = p.length + 1 ∧ ∀ row ∈ i, row.length = size i := by
  rw [square, frameCountEq_decode hx, allF_decode (Q := fun row =>
    decide (row.length = decodeNat (encodeNat (p.length + 1)))) hx
    (fun _ _ h => frameCountEq_decode h _)]
  simp only [decode_encodeNat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, size]
  exact and_congr_right fun e => by rw [e]

private theorem pairOK_iff {i : NQueensCompletionInstance} {x w : Bits}
    (hx : bitDecode x = some i) (hs : ∀ row ∈ i, row.length = size i)
    (r a : Bits) (hr : r.length < size i) (ha : a.length < size i) :
    pairOK x w r a = true ↔
      Compatible i (fun j => (frameAt (encodeNat j) w).length) r.length a.length := by
  have hr' : r.length < i.length := hr
  have hrow : bitDecode (frameAt (encodeNat r.length) x) = some i[r.length] := by
    simpa using frameAt_decode hx (j := encodeNat r.length) (by simpa using hr')
  have ha' : a.length < i[r.length].length := by rw [hs _ (List.getElem_mem _)]; exact ha
  have hcell : bitDecode (frameAt (encodeNat a.length) (frameAt (encodeNat r.length) x)) =
      some i[r.length][a.length] := by
    simpa using frameAt_decode hrow (j := encodeNat a.length) (by simpa using ha')
  simp only [pairOK, bool_eq_of_decode hcell, List.headD_cons, Compatible, Placed,
    List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ ha', Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.length_append, Attacks, ne_eq, Prod.mk.injEq]
  refine and_congr ?_ ?_
  · cases i[r.length][a.length] <;> simp
  · by_cases e : r.length = a.length
    · simp [e]
    · omega

private theorem verify_iff {i : NQueensCompletionInstance} {x w : Bits} {ps : List Bits}
    (hx : bitDecode x = some i) (hw : undelimitBlocks w = some ps) :
    verify (x, w) = true ↔
      ((∃ p ∈ ps, size i = p.length + 1 ∧ ∀ row ∈ i, row.length = size i) ∧
      ∀ p ∈ ps, p.length < size i ∧ (p = [] ∨ ∃ q ∈ ps, p.length = q.length + 1)) ∧
      ∀ r ∈ ps, ∀ a ∈ ps, pairOK x w r a = true := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, anyF, allF, hw, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true, square_iff hx, indexOK, firstFrame_delimit,
    afterFrame_delimit, frameLt_decode hx, decode_encodeNat, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff, predecessor, outer, inner, size]

private theorem verify_sound {i : NQueensCompletionInstance} {x w : Bits}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ NQueensCompletionFeasible i := by
  cases hw : undelimitBlocks w with
  | none => simp [verify, anyF, hw] at hv
  | some ps =>
    obtain ⟨⟨⟨p, hp, hn, hs⟩, hi⟩, pairs⟩ := (verify_iff hx hw).mp hv
    have covers (j : ℕ) (hj : j < size i) : ∃ q ∈ ps, q.length = j := by
      refine Nat.decreasingInduction' (m := j) (n := p.length)
        (motive := fun k => ∃ q ∈ ps, q.length = k) ?_ (by omega) ⟨p, hp, rfl⟩
      rintro k _ _ ⟨r, hr, e⟩
      rcases (hi r hr).2 with rfl | ⟨q, hq, eq⟩
      · simp at e
      · exact ⟨q, hq, by omega⟩
    refine solution_of_columns (f := fun j => (frameAt (encodeNat j) w).length)
      (by omega) hs ?_ ?_
    · intro j hj
      simp only [frameAt, hw, decode_encodeNat]
      by_cases h : j < ps.length
      · rw [List.getD_eq_getElem _ _ h]
        exact (hi _ (List.getElem_mem h)).1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ps.length ≤ j), hn]
    · intro j hj k hk
      obtain ⟨r, hr, rfl⟩ := covers j hj
      obtain ⟨a, ha, rfl⟩ := covers k hk
      exact (pairOK_iff hx hs r a hj hk).mp (pairs r hr a ha)

private theorem verify_complete {i : NQueensCompletionInstance} {x : Bits}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hf : NQueensCompletionFeasible i) :
    ∃ w : Bits, w.length ≤ x.length * (2 * x.length + 1) ∧ verify (x, w) = true := by
  obtain ⟨f, bound, onto, compat⟩ := columns_of_solution hf
  let ps := (List.range (size i)).map fun j => List.replicate (f j) false
  let w := (ps.map delimit).flatten
  have hw : undelimitBlocks w = some ps := undelimitBlocks_flatten_delimit ps
  have hlen : ps.length = size i := by simp [ps]
  have hb (p : Bits) (hp : p ∈ ps) : p.length < size i := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    simpa using bound j (List.mem_range.mp hj)
  have covers (a : ℕ) (ha : a < size i) : ∃ p ∈ ps, p.length = a := by
    obtain ⟨j, hj, rfl⟩ := onto a ha
    exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hj), List.length_replicate⟩
  have col (j : ℕ) (hj : j < size i) : (frameAt (encodeNat j) w).length = f j := by
    simp only [frameAt, hw, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hj : j < ps.length)]
    simp [ps]
  refine ⟨w, ?_, (verify_iff hx hw).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have hsize : size i ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
    rw [List.length_flatten]
    apply le_trans (List.sum_le_length_nsmul _ (2 * x.length + 1) ?_)
    · simp only [List.length_map, hlen, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hsize
    · intro l hl
      obtain ⟨s, h, rfl⟩ := List.mem_map.mp hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      rw [length_delimit]
      have := hb p hp
      omega
  · have := hi.1
    obtain ⟨p, hp, e⟩ := covers (size i - 1) (by omega)
    exact ⟨p, hp, by omega, hi.2.1⟩
  · intro p hp
    have h := hb p hp
    refine ⟨h, ?_⟩
    by_cases e : p = []
    · exact Or.inl e
    have := List.length_pos_of_ne_nil e
    obtain ⟨q, hq, eq⟩ := covers (p.length - 1) (by omega)
    exact Or.inr ⟨q, hq, by omega⟩
  · intro r hr a ha
    apply (pairOK_iff hx hi.2.1 r a (hb r hr) (hb a ha)).mpr
    simp only [Compatible, col _ (hb r hr), col _ (hb a ha)]
    exact compat _ (hb r hr) _ (hb a ha)

/-! ### Polynomial time on all strings, including malformed inputs -/

private theorem polyIndex {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  simpa only [Function.comp_def, show ∀ p, firstFrame (delimit p) = p from
    fun p => by simpa using firstFrame_delimit p []] using h

private theorem polySameLength {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide ((f s).length = (g s).length) := by
  simpa only [decode_encodeNat] using polyNatEq (polyIndex hf) (polyIndex hg)

private theorem polyPairOK {x w r a : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w)
    (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime fun s => pairOK (x s) (w s) (r s) (a s) := by
  have hc := polyFrameAt (polyIndex hr) hw
  have hd := polyFrameAt (polyIndex ha) hw
  have cell := polyHead (polyFrameAt (polyIndex ha) (polyFrameAt (polyIndex hr) hx))
  exact combine Bool.and (combine Bool.or (polyNotB cell) (polySameLength ha hc))
    (combine Bool.or (polySameLength hr ha) (combine Bool.and
      (combine Bool.and (polyNotB (polySameLength hc hd))
        (polyNotB (polySameLength (polyAppend hc hr) (polyAppend hd ha))))
      (polyNotB (polySameLength (polyAppend hc ha) (polyAppend hd hr)))))

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hsucc : IsPolyTime fun s => encodeNat ((afterFrame s).length + 1) := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using
      polyIndex (polyAppend hA (polyConst [false]))
  have hs : IsPolyTime fun s => square (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq hsucc hF)
      (polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hsucc hF)
  have hpred : IsPolyTime fun s => predecessor (firstFrame s) (afterFrame s) := by
    simpa only [predecessor, List.length_append, List.length_cons, List.length_nil] using
      polySameLength hF (polyAppend hA (polyConst [false]))
  have hi : IsPolyTime fun s => indexOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (polyIndex hA) (hF.comp hF))
      (combine Bool.or (hA.comp polyIsEmpty) (polyAnyF hpred hA (hF.comp hA)))
  have hin : IsPolyTime fun s => inner (firstFrame s) (afterFrame s) :=
    polyPairOK (hF.comp hF) ((hF.comp hA).comp hF) ((hF.comp hA).comp hA) hA
  have hout : IsPolyTime fun s => outer (firstFrame s) (afterFrame s) :=
    polyAllF hin (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)) (hF.comp hA)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have dec := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (dec _ hx) (polyAnyF hs hx hw))
    (polyAllF hi (polyPack hx hw) hw)) (polyAllF hout (polyPack hx hw) hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **N-QUEENS COMPLETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nQueensCompletion_mem_NP :
    nQueensCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NQueensCompletionInstance) x with
  | none => simp [nQueensCompletionDec, hx, verify]
  | some i =>
    simp only [nQueensCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      simpa using verify_complete hx hi hf
    · rintro ⟨w, _, hv⟩
      exact verify_sound hx hv

end MetaMathlibExt.Complexity.NPComplete.NQueensCompletion
