/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith

/-!
# Hexagonal Slither Link belongs to NP

The certificate lists the vertices of the loop in order, repeating the initial vertex at the
end. It also supplies the dimensions, the loop length and an index list. Checking that the list
contains zero and is closed under successor up to each bound lets us quantify over positions
using frame loops, without running a loop up to an unchecked binary number.

The verifier works with decoded values, including on noncanonical encodings. We prove it runs
in polynomial time by composing checks on raw payloads. The only coordinate arithmetic is
successor and prefixing the column parity bit to a binary row number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Point := ℕ × ℕ
private abbrev Cert := ℕ × ℕ × ℕ × List ℕ × List Point

/-! ### Certificates and walks -/

/-- Start at zero and require a successor below any of the three bounds. -/
private def Covers (D : List ℕ) (w h n : ℕ) : Prop :=
  (∃ j ∈ D, j = 0) ∧ ∀ j ∈ D, j < w ∨ j < h ∨ j < n → ∃ k ∈ D, k = j + 1

private theorem Covers.mem {D : List ℕ} {w h n : ℕ} (hd : Covers D w h n) {j : ℕ}
    (hj : j ≤ w ∨ j ≤ h ∨ j ≤ n) : j ∈ D := by
  induction j with
  | zero => simpa using hd.1
  | succ j ih =>
    obtain ⟨k, hk, rfl⟩ := hd.2 j (ih (by omega)) (by omega)
    exact hk

/-- The edge at a position of the proposed loop, disregarding orientation. -/
private def link (V : List Point) (j : ℕ) := s(V.getD j (0, 0), V.getD (j + 1) (0, 0))

/-- A closed list of steps, all on grid sides, with no duplicate vertex before the last. -/
private def Loop (D : List ℕ) (w h n : ℕ) (V : List Point) : Prop :=
  2 < n ∧ V.length = n + 1 ∧ V.getD 0 (0, 0) = V.getD n (0, 0) ∧
    ∀ j ∈ D, j < n →
      (∀ k ∈ D, k < n → V.getD j (0, 0) = V.getD k (0, 0) → j = k) ∧
      (∃ c ∈ D, c < w ∧ ∃ r ∈ D, r < h ∧ link V j ∈ sides c r)

open Classical in
/-- Count a side once if it occurs at some position on the loop. -/
private noncomputable def tally (D : List ℕ) (n : ℕ) (V : List Point) (L : List (Sym2 Point)) : ℕ :=
  L.countP fun e => decide (∃ j ∈ D, j < n ∧ e = link V j)

/-- Clues are read only inside the rectangle. -/
private def Clues (i : HexagonalSlitherLinkInstance) (D : List ℕ) (w h n : ℕ)
    (V : List Point) : Prop :=
  ∀ c ∈ D, c < w → ∀ r ∈ D, r < h → 0 < clue i c r →
    tally D n V (sides c r) + 1 = clue i c r

/-- Check the dimensions against the input and the loop against every clue. -/
private def Pass (i : HexagonalSlitherLinkInstance) (w h n : ℕ) (D : List ℕ) (V : List Point) :
    Prop :=
  i.length = w ∧ 0 < w ∧ 0 < h ∧ (∀ col ∈ i, col.length = h) ∧ Covers D w h n ∧
    Loop D w h n V ∧ Clues i D w h n V

open SimpleGraph.Walk

private theorem side_endpoints {c r : ℕ} {a b : Point} (he : s(a, b) ∈ sides c r) :
    a ≠ b ∧ a.1 ≤ c + 1 ∧ a.2 ≤ 2 * r + 3 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨z, w⟩ := b
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he <;>
    simp only [Sym2.eq_iff, Prod.mk.injEq, ne_eq] at he ⊢ <;> omega

private theorem adj_iff {i : HexagonalSlitherLinkInstance} {a b : Point} :
    (Graph i).Adj a b ↔ ∃ c < width i, ∃ r < height i, s(a, b) ∈ sides c r := by
  rw [Graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [Sym2.eq_swap]
  · rintro ⟨c, hc, r, hr, he⟩
    exact ⟨(side_endpoints he).1, Or.inl ⟨c, hc, r, hr, he⟩⟩

private theorem loop_iff {i : HexagonalSlitherLinkInstance} {n : ℕ} {D : List ℕ}
    (hd : Covers D (width i) (height i) n) {V : List Point} :
    Loop D (width i) (height i) n V ↔
      ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧ p.length = n ∧ p.support = V := by
  constructor
  · rintro ⟨hn, hl, hclose, hstep⟩
    have hne : V ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc : V.head hne = V.getLast hne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hclose
      simpa only [hl, Nat.add_sub_cancel] using hclose
    have chain : V.IsChain (Graph i).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      obtain ⟨c, _, hcw, r, _, hrh, he⟩ := (hstep j (hd.mem (by omega)) (by omega)).2
      rw [link, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj] at he
      exact adj_iff.mpr ⟨c, hcw, r, hrh, he⟩
    let p := (ofSupport V hne chain).copy rfl hc.symm
    have hs : p.support = V := by simp [p]
    have hp : p.length = n := by have := p.length_support; rw [hs] at this; omega
    refine ⟨_, p, ?_, hp, hs⟩
    rw [isCycle_iff_isPath_dropLast_and_le_length, isPath_def,
      support_dropLast (by rw [← length_eq_zero_iff]; omega), hs]
    refine ⟨List.nodup_iff_injective_getElem.mpr ?_, by omega⟩
    intro j k he
    have hj := j.isLt
    have hk := k.isLt
    have hlen : V.dropLast.length = n := by simp [hl]
    apply Fin.ext
    apply (hstep j (hd.mem (by omega)) (by omega)).1 k (hd.mem (by omega)) (by omega)
    simpa only [List.getElem_dropLast, List.getD_eq_getElem _ _ (by omega : j.val < V.length),
      List.getD_eq_getElem _ _ (by omega : k.val < V.length)] using he
  · rintro ⟨u, p, hp, rfl, rfl⟩
    have hv (j : ℕ) (hj : j ≤ p.length) : p.support.getD j (0, 0) = p.getVert j := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), p.getVert_eq_support_getElem hj]
    refine ⟨hp.three_le_length, p.length_support, by simp, ?_⟩
    intro j _ hj
    constructor
    · intro k _ hk he
      rw [hv j hj.le, hv k hk.le] at he
      exact hp.getVert_injOn' (by change j ≤ p.length - 1; omega)
        (by change k ≤ p.length - 1; omega) he
    · obtain ⟨c, hc, r, hr, he⟩ := adj_iff.mp (p.adj_getVert_succ hj)
      refine ⟨c, hd.mem (by omega), hc, r, hd.mem (by omega), hr, ?_⟩
      rwa [link, hv j hj.le, hv (j + 1) hj]

private theorem tally_eq {i : HexagonalSlitherLinkInstance} {D : List ℕ} {u : Point}
    (p : (Graph i).Walk u u) (hd : Covers D (width i) (height i) p.length)
    (L : List (Sym2 Point)) : tally D p.length p.support L = L.countP (· ∈ p.edges) := by
  apply List.countP_congr
  intro e _
  have he (j : ℕ) (hj : j < p.edges.length) : p.edges[j] = link p.support j := by
    have hj' : j < p.length := by simpa using hj
    rw [link, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simpa)]
    simp only [edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail]
  simp only [decide_eq_true_eq, List.mem_iff_getElem (l := p.edges)]
  constructor
  · rintro ⟨j, _, hj, rfl⟩
    exact ⟨j, by simpa, he j (by simpa)⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < p.length := by simpa using hj
    exact ⟨j, hd.mem (by omega), hj', he j hj⟩

private theorem clues_iff {i : HexagonalSlitherLinkInstance} {D : List ℕ} {u : Point}
    (p : (Graph i).Walk u u) (hd : Covers D (width i) (height i) p.length) :
    Clues i D (width i) (height i) p.length p.support ↔
      ∀ c < width i, ∀ r < height i, 0 < clue i c r →
        (sides c r).countP (· ∈ p.edges) + 1 = clue i c r := by
  simp only [Clues, tally_eq p hd]
  exact ⟨fun H c hc r hr => H c (hd.mem (by omega)) hc r (hd.mem (by omega)) hr,
    fun H c _ hc r _ hr => H c hc r hr⟩

private theorem sound {i : HexagonalSlitherLinkInstance} {w h n : ℕ} {D : List ℕ} {V : List Point}
    (hpass : Pass i w h n D V) : WellFormed i ∧ HexagonalSlitherLinkFeasible i := by
  obtain ⟨rfl, hw, hh, hcols, hd, hl, hc⟩ := hpass
  have he : height i = h := by
    cases i with
    | nil => simp at hw
    | cons a l => exact hcols a (by simp)
  subst h
  obtain ⟨u, p, hp, rfl, rfl⟩ := (loop_iff hd).mp hl
  exact ⟨⟨hw, hh, hcols⟩, u, p, hp, (clues_iff p hd).mp hc⟩

/-! ### Polynomial checks on decoded data

`R s t` describes a raw input `s` carrying a value `t`. Only correctness needs this hypothesis:
the time bound holds for every `s`. In a frame loop the next value is the payload of a frame;
we retain the old context in the leading frame of the new input.
-/

section Checks

variable {T A B : Type} {R : Bits → T → Prop}

/-- A polynomial-time map returning some encoding of the specified value. -/
private def Reads (R : Bits → T → Prop) {A : Type} [BitstringEncoding A] (f : T → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s t, R s t → bitDecode (g s) = some (f t)

/-- A polynomial-time test of a predicate on the carried value. -/
private def Tests (R : Bits → T → Prop) (P : T → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s t, R s t → (g s = true ↔ P t)

/-- A loop body receives the old context followed by the current payload. -/
private def Bind (R : Bits → T → Prop) (A : Type) [BitstringEncoding A] (s : Bits) (t : T × A) :
    Prop := R (firstFrame s) t.1 ∧ bitDecode (afterFrame s) = some t.2

variable [BitstringEncoding A] [BitstringEncoding B]

private theorem Reads.lift {f : T → A} (hf : Reads R f) (B : Type) [BitstringEncoding B] :
    Reads (Bind R B) (fun t => f t.1) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ h => he _ _ h.1⟩

private theorem bound (R : Bits → T → Prop) (A : Type) [BitstringEncoding A] :
    Reads (Bind R A) Prod.snd := ⟨_, polyAfterFrame, fun _ _ h => h.2⟩

private theorem Reads.fst {f : T → A × B} (hf : Reads R f) : Reads R (fun t => (f t).1) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun s t h => (decode_pair_fields (he s t h)).1⟩

private theorem Reads.snd {f : T → A × B} (hf : Reads R f) : Reads R (fun t => (f t).2) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun s t h => (decode_pair_fields (he s t h)).2⟩

private theorem Reads.const (R : Bits → T → Prop) (a : A) : Reads R (fun _ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.get {l : T → List A} {j : T → ℕ} (hl : Reads R l) (hj : Reads R j) (d : A) :
    Reads R (fun t => (l t).getD (j t) d) := by
  obtain ⟨g, hg, he⟩ := hl
  obtain ⟨k, hk, hk'⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)), ?_⟩
  intro s t h
  have hval : decodeNat (k s) = j t := Option.some.inj (hk' s t h)
  dsimp only
  rw [frameLt_decode (he s t h), ← hval]
  split
  · rename_i hlt
    rw [decide_eq_true_eq] at hlt
    rw [List.getD_eq_getElem _ _ hlt]
    exact frameAt_decode (he s t h) hlt
  · rename_i hle
    rw [decide_eq_true_eq, not_lt] at hle
    rw [List.getD_eq_default _ _ hle, bitDecode_bitEncode]

private theorem Reads.lengthEq {l : T → List A} {n : T → ℕ} (hl : Reads R l) (hn : Reads R n) :
    Tests R (fun t => (l t).length = n t) := by
  obtain ⟨g, hg, he⟩ := hl
  obtain ⟨k, hk, hk'⟩ := hn
  refine ⟨_, polyFrameCountEq hk hg, fun s t h => ?_⟩
  rw [frameCountEq_decode (he s t h), decide_eq_true_eq, Option.some.inj (hk' s t h)]

variable {P Q : T → Prop}

private theorem Tests.and (hp : Tests R P) (hq : Tests R Q) : Tests R (fun t => P t ∧ Q t) := by
  obtain ⟨g, hg, he⟩ := hp
  obtain ⟨k, hk, hk'⟩ := hq
  exact ⟨_, combine Bool.and hg hk, fun s t h => by rw [Bool.and_eq_true, he s t h, hk' s t h]⟩

private theorem Tests.not (hp : Tests R P) : Tests R (fun t => ¬ P t) := by
  obtain ⟨g, hg, he⟩ := hp
  exact ⟨_, polyNotB hg, fun s t h => by simp [← he s t h]⟩

private theorem Tests.imp (hp : Tests R P) (hq : Tests R Q) : Tests R (fun t => P t → Q t) := by
  simpa only [not_and, not_not] using (hp.and hq.not).not

private theorem Tests.or (hp : Tests R P) (hq : Tests R Q) : Tests R (fun t => P t ∨ Q t) := by
  obtain ⟨g, hg, he⟩ := hp
  obtain ⟨k, hk, hk'⟩ := hq
  exact ⟨_, combine Bool.or hg hk, fun s t h => by rw [Bool.or_eq_true, he s t h, hk' s t h]⟩

private theorem Reads.all {l : T → List A} {p : T → A → Prop} (hl : Reads R l)
    (hp : Tests (Bind R A) (fun t => p t.1 t.2)) : Tests R (fun t => ∀ a ∈ l t, p t a) := by
  classical
  obtain ⟨g, hg, he⟩ := hl
  obtain ⟨k, hk, hk'⟩ := hp
  let body (c b : Bits) := k (delimit c ++ b)
  have hb : IsPolyTime (fun s => body (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hk
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF hb hid hg, fun s t h => ?_⟩
  have hall : allF body s (g s) = (l t).all (fun a => decide (p t a)) := by
    refine allF_decode (he s t h) fun b a ha => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hk' _ (t, a) (by simp [Bind, h, ha])
  simp [hall]

private theorem Reads.ex {l : T → List A} {p : T → A → Prop} (hl : Reads R l)
    (hp : Tests (Bind R A) (fun t => p t.1 t.2)) : Tests R (fun t => ∃ a ∈ l t, p t a) := by
  simpa only [not_forall, not_not, exists_prop] using (hl.all (p := fun t a => ¬ p t a) hp.not).not

variable {a b : T → ℕ}

private theorem Reads.eqNat (ha : Reads R a) (hb : Reads R b) : Tests R (fun t => a t = b t) := by
  obtain ⟨g, hg, he⟩ := ha
  obtain ⟨k, hk, hk'⟩ := hb
  exact ⟨_, polyNatEq hg hk, fun s t h => by
    rw [decide_eq_true_eq, Option.some.inj (he s t h), Option.some.inj (hk' s t h)]⟩

private theorem Reads.lt (ha : Reads R a) (hb : Reads R b) : Tests R (fun t => a t < b t) := by
  obtain ⟨g, hg, he⟩ := ha
  obtain ⟨k, hk, hk'⟩ := hb
  exact ⟨_, polyNatLt hg hk, fun s t h => by
    rw [decide_eq_true_eq, Option.some.inj (he s t h), Option.some.inj (hk' s t h)]⟩

private theorem Reads.canonical (ha : Reads R a) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s t, R s t → g s = encodeNat (a t) := by
  obtain ⟨g, hg, he⟩ := ha
  refine ⟨_, hg.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat, ?_⟩
  intro s t h
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Option.some.inj (he s t h)]

open Cslib.Complexity.ClosestBinarySucc in
private theorem Reads.succ (ha : Reads R a) : Reads R (fun t => a t + 1) := by
  let step (carry b : Bool) : Bool × Bits := (carry && b, [carry ^^ b])
  let stop (carry : Bool) : Bits := if carry then [true] else []
  have hs (x : Bits) (c : Bool) : scan step stop c x = if c then incBits x else x := by
    induction x generalizing c with
    | nil => cases c <;> rfl
    | cons u x ih => cases u <;> cases c <;> simp [scan, step, ih, incBits]
  obtain ⟨g, hg, he⟩ := ha.canonical
  refine ⟨_, hg.comp (polyScan step stop true), fun s t h => ?_⟩
  simp only [Function.comp_apply, he s t h, hs, ↓reduceIte, incBits_encodeNat]
  exact bitDecode_bitEncode _

private theorem Reads.row (ha : Reads R a) (hb : Reads R b) :
    Reads R (fun t => 2 * b t + a t % 2) := by
  obtain ⟨g, hg, he⟩ := ha.canonical
  obtain ⟨k, hk, hk'⟩ := hb.canonical
  have hp (m : ℕ) : (encodeNat m).headD false = decide (m % 2 = 1) := by
    by_cases hm : m = 0
    · subst m; rfl
    rw [TM2Recursive.encodeNat_eq_cons hm, List.headD_cons]
  have hz : encodeNat 0 = [] := rfl
  refine ⟨_, polyIte (polyHead hg) (polyAppend (polyConst [true]) hk)
    (polyIte (hk.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) hk)), ?_⟩
  intro s t h
  suffices (if (g s).headD false then [true] ++ k s else
      if (k s).isEmpty then [] else [false] ++ k s) = encodeNat (2 * b t + a t % 2) by
    simp only [Function.comp_apply, this]; exact bitDecode_bitEncode _
  rw [he s t h, hk' s t h, hp]
  rcases Nat.mod_two_eq_zero_or_one (a t) with h₀ | h₁
  · rcases Nat.eq_zero_or_pos (b t) with hb | hb
    · simp [h₀, hb, hz]
    have hne : encodeNat (b t) ≠ [] := by rw [TM2Recursive.encodeNat_eq_cons hb.ne']; simp
    simp [h₀, hne, Cslib.Complexity.Karp.Emit3.encodeNat_bit0 _ hb]
  · simp [h₁, Cslib.Complexity.Karp.Emit3.encodeNat_bit1]

private theorem Reads.point (ha : Reads R a) (hb : Reads R b) :
    Reads R (fun t => (a t, b t)) := by
  obtain ⟨g, hg, he⟩ := ha.canonical
  obtain ⟨k, hk, hk'⟩ := hb.canonical
  refine ⟨_, polyPack hg hk, fun s t h => ?_⟩
  rw [he s t h, hk' s t h]
  exact bitDecode_bitEncode (a t, b t)

private theorem Reads.eqPoint {x y : T → Point} (hx : Reads R x) (hy : Reads R y) :
    Tests R (fun t => x t = y t) := by
  simp only [Prod.ext_iff]
  exact (hx.fst.eqNat hy.fst).and (hx.snd.eqNat hy.snd)

private theorem eqEdge {x y z w : T → Point} (hx : Reads R x) (hy : Reads R y)
    (hz : Reads R z) (hw : Reads R w) : Tests R (fun t => s(x t, y t) = s(z t, w t)) := by
  simp only [Sym2.eq_iff]
  exact ((hx.eqPoint hz).and (hy.eqPoint hw)).or ((hx.eqPoint hw).and (hy.eqPoint hz))

/-- A fold over the six sides only needs a rule for adding one computable pair of endpoints. -/
private theorem foldSides {c r : T → ℕ} (hc : Reads R c) (hr : Reads R r)
    (Q : (T → List (Sym2 Point)) → Prop) (hnil : Q (fun _ => []))
    (hcons : ∀ {x y : T → Point} {L : T → List (Sym2 Point)}, Reads R x → Reads R y → Q L →
      Q (fun t => s(x t, y t) :: L t)) : Q (fun t => sides (c t) (r t)) := by
  have hy := hc.row hr
  have h₀ := hc.point hy
  have h₁ := hc.succ.point hy
  have h₂ := hc.succ.point hy.succ
  have h₃ := hc.succ.point hy.succ.succ
  have h₄ := hc.point hy.succ.succ
  have h₅ := hc.point hy.succ
  exact hcons h₀ h₁ (hcons h₁ h₂ (hcons h₂ h₃ (hcons h₃ h₄ (hcons h₄ h₅ (hcons h₅ h₀ hnil)))))

variable {D : T → List ℕ} {V : T → List Point} {w h n c r j : T → ℕ}

private theorem testSide (hV : Reads R V) (hj : Reads R j) (hc : Reads R c) (hr : Reads R r) :
    Tests R (fun t => link (V t) (j t) ∈ sides (c t) (r t)) := by
  apply foldSides hc hr (fun L => Tests R (fun t => link (V t) (j t) ∈ L t))
  · exact ⟨_, polyHead (polyConst [false]), by simp⟩
  · intro x y L hx hy hL
    simp only [List.mem_cons]
    exact (eqEdge (hV.get hj (0, 0)) (hV.get hj.succ (0, 0)) hx hy).or hL

private theorem Reads.ite (hp : Tests R P) (ha : Reads R a) (hb : Reads R b) [DecidablePred P] :
    Reads R (fun t => if P t then a t else b t) := by
  obtain ⟨u, hu, hu'⟩ := hp
  obtain ⟨g, hg, he⟩ := ha
  obtain ⟨k, hk, hk'⟩ := hb
  refine ⟨_, polyIte hu hg hk, fun s t h => ?_⟩
  by_cases ht : P t <;> simp [hu' s t h, ht, he s t h, hk' s t h]

private theorem readTally (hd : Reads R D) (hn : Reads R n) (hV : Reads R V)
    (hc : Reads R c) (hr : Reads R r) :
    Reads R (fun t => tally (D t) (n t) (V t) (sides (c t) (r t))) := by
  classical
  apply foldSides hc hr (fun L => Reads R (fun t => tally (D t) (n t) (V t) (L t)))
  · exact Reads.const R 0
  · intro x y L hx hy hL
    have hit : Tests R (fun t => ∃ j ∈ D t, j < n t ∧ s(x t, y t) = link (V t) j) := by
      apply hd.ex
      have hj := bound R ℕ
      have hv := hV.lift ℕ
      exact (hj.lt (hn.lift ℕ)).and (eqEdge (hx.lift ℕ) (hy.lift ℕ)
        (hv.get hj (0, 0)) (hv.get hj.succ (0, 0)))
    simpa only [tally, List.countP_cons, decide_eq_true_eq, add_ite, Nat.add_zero]
      using Reads.ite hit hL.succ hL

private theorem testCovers (hd : Reads R D) (hw : Reads R w) (hh : Reads R h) (hn : Reads R n) :
    Tests R (fun t => Covers (D t) (w t) (h t) (n t)) := by
  have hj := bound R ℕ
  refine Tests.and (hd.ex (hj.eqNat (Reads.const _ 0))) ?_
  apply hd.all
  apply Tests.imp ((hj.lt (hw.lift ℕ)).or ((hj.lt (hh.lift ℕ)).or (hj.lt (hn.lift ℕ))))
  apply (hd.lift ℕ).ex
  exact (bound _ ℕ).eqNat (hj.succ.lift ℕ)

private theorem testLoop (hd : Reads R D) (hw : Reads R w) (hh : Reads R h) (hn : Reads R n)
    (hV : Reads R V) : Tests R (fun t => Loop (D t) (w t) (h t) (n t) (V t)) := by
  refine Tests.and ((Reads.const R 2).lt hn) ((hV.lengthEq hn.succ).and (Tests.and
    ((hV.get (Reads.const R 0) (0, 0)).eqPoint (hV.get hn (0, 0))) ?_))
  apply hd.all
  have hj := bound R ℕ
  have hk := bound (Bind R ℕ) ℕ
  have hv := (hV.lift ℕ).lift ℕ
  apply (hj.lt (hn.lift ℕ)).imp
  apply Tests.and
  · apply (hd.lift ℕ).all
    exact (hk.lt ((hn.lift ℕ).lift ℕ)).imp
      (((hv.get (hj.lift ℕ) (0, 0)).eqPoint (hv.get hk (0, 0))).imp ((hj.lift ℕ).eqNat hk))
  · apply (hd.lift ℕ).ex
    apply (hk.lt ((hw.lift ℕ).lift ℕ)).and
    apply ((hd.lift ℕ).lift ℕ).ex
    have hr := bound (Bind (Bind R ℕ) ℕ) ℕ
    exact (hr.lt (((hh.lift ℕ).lift ℕ).lift ℕ)).and
      (testSide (hv.lift ℕ) ((hj.lift ℕ).lift ℕ) (hk.lift ℕ) hr)

private theorem testClues {i : T → HexagonalSlitherLinkInstance} (hi : Reads R i)
    (hd : Reads R D) (hw : Reads R w) (hh : Reads R h) (hn : Reads R n) (hV : Reads R V) :
    Tests R (fun t => Clues (i t) (D t) (w t) (h t) (n t) (V t)) := by
  apply hd.all
  have hc := bound R ℕ
  apply (hc.lt (hw.lift ℕ)).imp
  apply (hd.lift ℕ).all
  have hr := bound (Bind R ℕ) ℕ
  have hv := (((hi.lift ℕ).lift ℕ).get (hc.lift ℕ) []).get hr 0
  exact (hr.lt ((hh.lift ℕ).lift ℕ)).imp (((Reads.const _ 0).lt hv).imp
    ((readTally ((hd.lift ℕ).lift ℕ) ((hn.lift ℕ).lift ℕ) ((hV.lift ℕ).lift ℕ)
      (hc.lift ℕ) hr).succ.eqNat hv))

private theorem testPass {i : T → HexagonalSlitherLinkInstance} (hi : Reads R i)
    (hw : Reads R w) (hh : Reads R h) (hn : Reads R n) (hd : Reads R D) (hV : Reads R V) :
    Tests R (fun t => Pass (i t) (w t) (h t) (n t) (D t) (V t)) := by
  refine (hi.lengthEq hw).and (((Reads.const _ 0).lt hw).and (((Reads.const _ 0).lt hh).and
    (Tests.and ?_ ((testCovers hd hw hh hn).and ((testLoop hd hw hh hn hV).and
      (testClues hi hd hw hh hn hV))))))
  apply hi.all
  exact (bound R (List ℕ)).lengthEq (hh.lift (List ℕ))

end Checks

/-! ### Decoding and length bounds -/

open Classical in
/-- Both strings must decode, including all the frames inside each column. -/
private noncomputable def verify (q : Bits × Bits) : Bool :=
  decide (∃ i w h n D V, bitDecode q.1 = some i ∧ bitDecode q.2 = some (w, h, n, D, V) ∧
    Pass i w h n D V)

private theorem polyVerify : IsPolyTime verify := by
  let X := unframeBits ∘ firstFrame
  let W := unframeBits ∘ afterFrame
  let R (s : Bits) (t : HexagonalSlitherLinkInstance × Cert) :=
    bitDecode (X s) = some t.1 ∧ bitDecode (W s) = some t.2
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime X := polyFirstFrame.comp hu
  have hw : IsPolyTime W := polyAfterFrame.comp hu
  have hi : Reads R Prod.fst := ⟨_, hx, fun _ _ h => h.1⟩
  have hc : Reads R Prod.snd := ⟨_, hw, fun _ _ h => h.2⟩
  obtain ⟨g, hg, he⟩ := testPass hi hc.fst hc.snd.fst hc.snd.snd.fst hc.snd.snd.snd.fst
    hc.snd.snd.snd.snd
  have h₁ : PolyDecodable HexagonalSlitherLinkInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h₂ : PolyDecodable Cert :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (h₁ _ hx) (h₂ _ hw)) hg) ?_
  rintro ⟨x, w⟩
  have hx' : X (bitEncode (x, w)) = x := by
    change unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)) = x
    simp [unframeBits_encode]
  have hw' : W (bitEncode (x, w)) = w := by
    change unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)) = w
    simp [unframeBits_encode]
  rw [hx', hw']
  cases dx : bitDecode (α := HexagonalSlitherLinkInstance) x with
  | none => simp [verify, dx]
  | some i =>
    cases dw : bitDecode (α := Cert) w with
    | none => simp [verify, dw]
    | some cert =>
      obtain ⟨a, b, n, D, V⟩ := cert
      have ht := he (bitEncode (x, w)) (i, a, b, n, D, V) (by simp [R, hx', hw', dx, dw])
      rw [Bool.eq_iff_iff]
      simp [verify, dx, dw, ht]

/-- Twice the square of one plus the input length bounds the dimensions, the length of any
cycle and both coordinates of each of its vertices. -/
private theorem loop_bounds {x : Bits} {i : HexagonalSlitherLinkInstance}
    (hx : bitDecode x = some i) {u : Point} {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    let m := 2 * (x.length + 1) ^ 2
    width i ≤ m ∧ height i ≤ m ∧ p.length ≤ m ∧
      ∀ v ∈ p.support, v.1 ≤ m ∧ v.2 ≤ m := by
  have hw : width i ≤ x.length := decoded_list_length_le hx
  have hh : height i ≤ x.length := by
    have ht := sum_le_of_decode (List.length (α := ℕ)) (fun _ _ h => decoded_list_length_le h) hx
    cases i with
    | nil => simp [height]
    | cons a l =>
      simp only [List.map_cons, List.sum_cons] at ht
      exact (Nat.le_add_right a.length _).trans ht
  let box := List.range (width i + 1) ×ˢ List.range (2 * height i + 2)
  have hbox : p.support.dropLast ⊆ box := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj' : j < p.length := by simpa using hj
    rw [List.getElem_dropLast, ← p.getVert_eq_support_getElem hj'.le]
    obtain ⟨c, hc, r, hr, he⟩ := adj_iff.mp (p.adj_getVert_succ hj')
    obtain ⟨_, h₁, h₂⟩ := side_endpoints he
    exact List.mem_product.mpr ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega)⟩
  have hlen := hp.nodup_dropLast_support.length_le_of_subset hbox
  simp only [List.length_dropLast, length_support, Nat.add_sub_cancel, box, List.length_product,
    List.length_range] at hlen
  have hdom : 2 * x.length + 2 ≤ 2 * (x.length + 1) ^ 2 := by nlinarith
  refine ⟨by omega, by omega, hlen.trans ?_, ?_⟩
  · calc
      (width i + 1) * (2 * height i + 2) ≤ (x.length + 1) * (2 * x.length + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (x.length + 1) ^ 2 := by ring
  · intro v hv
    have hv' : v ∈ p.support.dropLast := by
      by_cases he : v = u
      · subst v
        rw [← support_dropLast hp.not_nil]
        exact p.dropLast.start_mem_support
      have h := List.dropLast_append_getLast p.support_ne_nil
      rw [← h, List.mem_append, List.mem_singleton, getLast_support] at hv
      exact hv.resolve_right he
    obtain ⟨hv₁, hv₂⟩ := List.mem_product.mp (hbox hv')
    rw [List.mem_range] at hv₁ hv₂
    constructor <;> omega

private theorem complete {x : Bits} {i : HexagonalSlitherLinkInstance} (hx : bitDecode x = some i)
    (hwf : WellFormed i) (hf : HexagonalSlitherLinkFeasible i) :
    ∃ y : Bits, y.length ≤ 64 * (2 * (x.length + 1) ^ 2 + 1) ^ 2 ∧ verify (x, y) := by
  classical
  obtain ⟨u, p, hp, hc⟩ := hf
  let m := 2 * (x.length + 1) ^ 2
  let D := List.range (m + 1)
  obtain ⟨hw, hh, hn, hv⟩ := loop_bounds hx hp
  have hd : Covers D (width i) (height i) p.length := by
    refine ⟨⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩, fun j _ hj => ?_⟩
    exact ⟨j + 1, List.mem_range.mpr (by unfold m; omega), rfl⟩
  let cert : Cert := (width i, height i, p.length, D, p.support)
  refine ⟨bitEncode cert, ?_, ?_⟩
  · have hs (a : ℕ) (ha : a ≤ m) : a.size ≤ m :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
    have hD : (bitEncode D).length ≤ (m + 1) * (2 * m + 1) := by
      have h := MaximumLeafSpanningTree.length_encode_list_le D (B := m) fun a ha => by
        rw [BinaryNatEncoding.length_bitEncode]
        exact hs a (Nat.le_of_lt_succ (List.mem_range.mp ha))
      simpa only [D, List.length_range] using h
    have hV : (bitEncode p.support).length ≤ (m + 1) * (2 * (3 * m + 1) + 1) := by
      refine (MaximumLeafSpanningTree.length_encode_list_le p.support (B := 3 * m + 1) ?_).trans ?_
      · intro a ha
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        have h₁ := hs _ (hv a ha).1
        have h₂ := hs _ (hv a ha).2
        omega
      · exact Nat.mul_le_mul_right _ (by simpa using Nat.succ_le_succ hn)
    have hw' := hs _ hw
    have hh' := hs _ hh
    have hn' := hs _ hn
    change (delimit (bitEncode (width i)) ++ (delimit (bitEncode (height i)) ++
      (delimit (bitEncode p.length) ++ (delimit (bitEncode D) ++ bitEncode p.support)))).length ≤
      64 * (m + 1) ^ 2
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  · rw [verify, decide_eq_true_eq]
    refine ⟨i, width i, height i, p.length, D, p.support, hx, bitDecode_bitEncode cert,
      rfl, hwf.1, hwf.2.1, hwf.2.2, hd, ?_, (clues_iff p hd).mpr hc⟩
    exact (loop_iff hd).mpr ⟨u, p, hp, rfl, rfl⟩

/-- **HEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hexagonalSlitherLink_mem_NP :
    hexagonalSlitherLinkDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.C 2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2,
    verify, polyVerify, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := HexagonalSlitherLinkInstance) x with
    | none => simp [hexagonalSlitherLinkDec, hx]
    | some i =>
      simp only [hexagonalSlitherLinkDec, hx, decide_eq_true_eq]
      rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
  · rintro ⟨y, _, hy⟩
    rw [verify, decide_eq_true_eq] at hy
    obtain ⟨i, w, h, n, D, V, hx, _, hp⟩ := hy
    simpa only [hexagonalSlitherLinkDec, hx, decide_eq_true_eq] using sound hp

end MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink
