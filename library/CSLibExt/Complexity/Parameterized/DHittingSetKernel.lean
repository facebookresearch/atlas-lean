/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HittingSetDefs
public import Mathlib.Data.Nat.Factorial.Basic
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.Nodup

/-!
# A kernel for bounded-width Hitting Set

A maximal packing of disjoint rows either certifies infeasibility or covers every nonempty row
with at most `d * k` labels. For each covering label, remove that label from the rows containing
it and compress the resulting family at width `d - 1`. Restoring the label gives constraints that
preserve every hitting set of size at most `k`. Only the final retained labels need renumbering.

## References

* [M. Cygan et al., *Parameterized Algorithms* (§2.6, Theorem 2.26)][cygan2015parameterized]
-/

namespace WantedExt.TheoryOfComputation.DHittingSetKernel

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.HittingSet
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Computability

private abbrev Bits := List Bool

section Encoding

variable {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]

-- A polynomial-time operation on raw words, specified only on valid encodings.
private def Code (f : X → Y) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x, g (bitEncode x) = bitEncode (f x)

private theorem codeId : Code (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ => rfl⟩

private theorem codeConst (v : Y) : Code (fun _ : X => v) :=
  ⟨_, polyConst (bitEncode v), fun _ => rfl⟩

private theorem codeComp {f : X → Y} {g : Y → Z} (hf : Code f) (hg : Code g) :
    Code (fun x => g (f x)) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  exact ⟨_, ha.comp hb, fun x => by simp only [Function.comp_apply, ea, eb]⟩

private theorem encPair (x : X) (y : Y) :
    bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl

private theorem codeFst {v : X → Y × Z} (hv : Code v) : Code (fun x => (v x).1) :=
  codeComp hv ⟨_, polyFirstFrame, fun p => by rw [← Prod.mk.eta (p := p), encPair]; simp⟩

private theorem codeSnd {v : X → Y × Z} (hv : Code v) : Code (fun x => (v x).2) :=
  codeComp hv ⟨_, polyAfterFrame, fun p => by rw [← Prod.mk.eta (p := p), encPair]; simp⟩

private theorem codePair {f : X → Y} {g : X → Z} (hf : Code f) (hg : Code g) :
    Code (fun x => (f x, g x)) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  exact ⟨_, polyPack ha hb, fun x => by rw [ea, eb, encPair]⟩

private theorem codeIf {b : X → Bool} {f g : X → Y} (hb : Code b) (hf : Code f) (hg : Code g) :
    Code (fun x => if b x then f x else g x) := by
  obtain ⟨a, ha, ea⟩ := hb
  obtain ⟨c, hc, ec⟩ := hf
  obtain ⟨e, he, ee⟩ := hg
  refine ⟨_, polyIte (polyHead ha) hc he, fun x => ?_⟩
  simp only [ea, ec, ee]
  change (if b x then _ else _) = _
  split <;> rfl

private theorem codeCons {x : Y → X} {l : Y → List X} (hx : Code x) (hl : Code l) :
    Code (fun t => x t :: l t) := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hl
  exact ⟨_, polyPack ha hb, fun t => by rw [ea, eb, bitEncode_cons]⟩

private theorem rawLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  have h := MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength.comp
    polyFirstFrame
  have e (p : Bits) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  simpa only [Function.comp_def, e] using h

private theorem marks_enc (l : List X) : frameMarks (bitEncode l) = List.replicate l.length true :=
  (frameMarks_frames (l.map bitEncode)).trans (by rw [List.length_map])

private theorem codeLength {l : Y → List X} (hl : Code l) : Code (fun x => (l x).length) := by
  obtain ⟨a, ha, ea⟩ := hl
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  exact ⟨_, (ha.comp hm).comp rawLength, fun x => by
    simp only [Function.comp_apply, ea, marks_enc, List.length_replicate,
      BinaryNatEncoding.bitEncode_nat]⟩

omit [BitstringEncoding X] in
private theorem encFlatMap (f : X → List Y) (l : List X) :
    bitEncode (l.flatMap f) = l.flatMap (fun x => bitEncode (f x)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem at_enc (l : List X) (i : Fin l.length) :
    frameAt (encodeNat i.val) (bitEncode l) = bitEncode l[i.val] := by
  change (match undelimitBlocks (((l.map bitEncode).map delimit).flatten) with
    | some bs => bs.getD (decodeNat (encodeNat i.val)) [] | none => []) = _
  simp only [undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]

-- Tabulate a list comprehension over the *number of frames*, not the numeric universe size.
private theorem codeFlatMap {l : X → List Y} {f : X × Y → List Z} (hl : Code l) (hf : Code f) :
    Code (fun x => (l x).flatMap fun y => f (x, y)) := by
  obtain ⟨a, ha, ea⟩ := hl
  obtain ⟨b, hb, eb⟩ := hf
  let emit (i c : Bits) := b (delimit c ++ frameAt (encodeNat i.length) (a c))
  have hemit : IsPolyTime fun s => emit (firstFrame s) (afterFrame s) :=
    (polyPack polyAfterFrame (polyFrameAt (polyFirstFrame.comp rawLength)
      (polyAfterFrame.comp ha))).comp hb
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  refine ⟨_, polyTabulate (ha.comp hm) (c := id) ⟨Turing.idComputableInPolyTime _⟩ hemit, ?_⟩
  intro x
  simp only [Function.comp_apply, ea, marks_enc, List.length_replicate, id_eq, emit, encFlatMap]
  let t := l x
  have hr : (List.finRange t.length).map Fin.val = List.range t.length := by
    apply List.ext_getElem <;> simp
  change (List.range t.length).flatMap _ = t.flatMap _
  rw [← hr, List.flatMap_map]
  conv_rhs => rw [← List.map_getElem_finRange t, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [at_enc t i, ← encPair, eb]

private theorem codeMap {l : X → List Y} {f : X × Y → Z} (hl : Code l) (hf : Code f) :
    Code (fun x => (l x).map fun y => f (x, y)) := by
  have h := codeFlatMap hl (codeCons hf (codeConst []))
  convert h using 2 with x
  exact ((List.flatMap_map _ (fun z => [z]) _).symm.trans (List.flatMap_singleton' _)).symm

private theorem codeFilter {l : X → List Y} {b : X × Y → Bool} (hl : Code l) (hb : Code b) :
    Code (fun x => (l x).filter fun y => b (x, y)) := by
  have e (x : X) (t : List Y) : (t.flatMap fun y => if b (x, y) then [y] else []) =
      t.filter (fun y => b (x, y)) := by
    induction t with
    | nil => rfl
    | cons y t ih => cases h : b (x, y) <;> simp [h, ih]
  simpa only [e] using codeFlatMap hl
    (codeIf hb (codeCons (codeSnd codeId) (codeConst [])) (codeConst []))

private theorem codeTest {b : X → Bool} {g : Bits → Bool} (hg : IsPolyTime g)
    (e : ∀ x, g (bitEncode x) = b x) : Code b :=
  ⟨_, hg.comp isPolyTime_singleton, fun x => congrArg (fun v => [v]) (e x)⟩

private theorem codeEmpty {l : X → List Y} (hl : Code l) : Code (fun x => (l x).isEmpty) := by
  obtain ⟨a, ha, ea⟩ := hl
  apply codeTest (ha.comp polyIsEmpty)
  intro x
  simp only [Function.comp_apply, ea]
  cases l x with
  | nil => rfl
  | cons y t => cases h : bitEncode y <;> simp [bitEncode_cons, h, delimit]

private theorem codeNot {b : X → Bool} (hb : Code b) : Code (fun x => !(b x)) := by
  convert codeIf hb (codeConst false) (codeConst true) using 2 with x
  cases b x <;> rfl

private theorem codeAny {l : X → List Y} {b : X × Y → Bool} (hl : Code l) (hb : Code b) :
    Code (fun x => (l x).any fun y => b (x, y)) := by
  have h := codeNot (codeEmpty (codeFilter hl hb))
  convert h using 2 with x
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, List.filter_eq_nil_iff]

private theorem codeLt {a b : X → ℕ} (ha : Code a) (hb : Code b) :
    Code (fun x => decide (a x < b x)) := by
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hb
  exact codeTest (polyNatLt hu hv) fun x => by simp only [eu, ev, BinaryNatEncoding.bitEncode_nat,
    decode_encodeNat]

private theorem codeEq {a b : X → ℕ} (ha : Code a) (hb : Code b) :
    Code (fun x => decide (a x = b x)) := by
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hb
  exact codeTest (polyNatEq hu hv) fun x => by simp only [eu, ev, BinaryNatEncoding.bitEncode_nat,
    decode_encodeNat]

end Encoding

private abbrev Row := List ℕ
private abbrev Family := List Row

private def overlaps (r : Row) (m : Family) : Bool :=
  m.any fun s => s.any fun a => r.any fun b => decide (a = b)

private theorem overlaps_iff (r : Row) (m : Family) :
    overlaps r m ↔ ∃ s ∈ m, ∃ a ∈ s, a ∈ r := by simp [overlaps, List.any_eq_true]

private def addRow (m : Family) (r : Row) : Family := if overlaps r m then m else r :: m

private def packing (f : Family) : Family := f.foldl addRow []

private theorem packing_append (f : Family) (r : Row) :
    packing (f ++ [r]) = addRow (packing f) r := by simp [packing]

private theorem packing_spec (f : Family) :
    (∀ r ∈ packing f, r ∈ f) ∧
    (packing f).Pairwise (fun r s => ∀ a ∈ r, a ∉ s) ∧
    ∀ r ∈ f, r ∉ packing f → overlaps r (packing f) := by
  induction f using List.reverseRecOn with
  | nil => simp [packing]
  | append_singleton f r ih =>
    rw [packing_append, addRow]
    split
    · rename_i h
      exact ⟨fun s hs => List.mem_append_left _ (ih.1 s hs), ih.2.1, by
        intro s hs hn
        rcases List.mem_append.mp hs with hs | hs
        · exact ih.2.2 s hs hn
        · simpa only [List.mem_singleton.mp hs] using h⟩
    · rename_i h
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ih.2.1⟩, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · simp
        · exact List.mem_append_left _ (ih.1 s hs)
      · intro s hs a ha has
        exact h ((overlaps_iff _ _).mpr ⟨s, hs, a, has, ha⟩)
      · intro s hs hn
        have ⟨hsr, hsm⟩ : s ≠ r ∧ s ∉ packing f := by simpa using hn
        have hs' : s ∈ f := by simpa [hsr] using hs
        obtain ⟨t, ht, a, hat, has⟩ := (overlaps_iff _ _).mp (ih.2.2 s hs' hsm)
        exact (overlaps_iff _ _).mpr ⟨t, List.mem_cons_of_mem _ ht, a, hat, has⟩

private def Hits (t : Finset ℕ) (f : Family) : Prop := ∀ r ∈ f, ∃ a ∈ t, a ∈ r

private theorem packing_le (t : Finset ℕ) (f : Family) (h : Hits t f) :
    (packing f).length ≤ t.card := by
  have count (m : Family) (disj : m.Pairwise (fun r s => ∀ a ∈ r, a ∉ s)) :
      ∀ t : Finset ℕ, Hits t m → m.length ≤ t.card := by
    induction m with
    | nil => simp
    | cons r m ih =>
      intro u hu
      obtain ⟨a, ha, har⟩ := hu r (by simp)
      have htail : Hits (u.erase a) m := by
        intro s hs
        obtain ⟨b, hb, hbs⟩ := hu s (List.mem_cons_of_mem _ hs)
        have hne : b ≠ a := fun e => (List.pairwise_cons.mp disj).1 s hs a har (e ▸ hbs)
        exact ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩, hbs⟩
      have := ih (List.pairwise_cons.mp disj).2 _ htail
      rw [Finset.card_erase_of_mem ha] at this
      have := Finset.card_pos.mpr ⟨a, ha⟩
      simp only [List.length_cons]
      omega
  exact count _ (packing_spec f).2.1 t (fun r hr => h r ((packing_spec f).1 r hr))

private theorem codeOverlaps : Code (fun p : Row × Family => overlaps p.1 p.2) :=
  codeAny (codeSnd codeId) (codeAny (codeSnd codeId)
    (codeAny (codeFst (codeFst (codeFst codeId)))
      (codeEq (codeSnd (codeFst codeId)) (codeSnd codeId))))

-- Pending rows occupy the framed half of the state. Moving its first row to the
-- accumulator in the unframed half cannot cause repeated expansion.
private def packStep (test : Bits → Bits) (s : Bits) : Bits :=
  let rows := firstFrame s
  let acc := afterFrame s
  let next := firstFrame rows
  if rows.isEmpty then s else
    delimit (afterFrame rows) ++ (if (test (delimit next ++ acc)).headD false then acc
      else delimit next ++ acc)

private theorem codePacking : Code packing := by
  obtain ⟨test, ht, et⟩ := codeOverlaps
  have hId : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hp := polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame
  have hstep : IsPolyTime (packStep test) := polyIte (polyFirstFrame.comp polyIsEmpty) hId
    (polyPack (polyFirstFrame.comp polyAfterFrame)
      (polyIte (polyHead (hp.comp ht)) polyAfterFrame hp))
  have hiter := hstep.iterate 6 (fun s => by
    have h := length_frames s
    have hr := length_frames (firstFrame s)
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [packStep]
    split
    · omega
    · split <;> simp only [List.length_append, length_delimit] <;> omega)
  let state (rows acc : Family) := delimit (bitEncode rows) ++ bitEncode acc
  have step (r : Row) (rs m : Family) : packStep test (state (r :: rs) m) =
      state rs (addRow m r) := by
    have he := et (r, m)
    rw [encPair] at he
    have hn : (bitEncode (r :: rs)).isEmpty = false := by
      cases h : bitEncode r <;> simp [bitEncode_cons, h, delimit]
    rw [bitEncode_cons] at hn
    simp only [packStep, state, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true,
      ite_false, bitEncode_cons, he, addRow]
    change (delimit _ ++ (if overlaps r m then _ else _)) = _
    split <;> rfl
  have run (rs : Family) : ∀ (m : Family) (n : ℕ), rs.length ≤ n →
      (packStep test)^[n] (state rs m) = state [] (rs.foldl addRow m) := by
    induction rs with
    | nil => exact fun m n _ => Function.iterate_fixed (by
        simp only [packStep, state, firstFrame_delimit, show bitEncode ([] : Family) = [] from rfl,
          List.isEmpty_nil, ite_true]) n
    | cons r rs ih =>
      intro m n hn
      cases n with
      | zero => simp at hn
      | succ n => rw [Function.iterate_succ_apply, step, ih _ n (by simpa using hn)]; rfl
  have init := polyPack hId (polyConst [])
  refine ⟨_, (init.comp hiter).comp polyAfterFrame, fun rs => ?_⟩
  change afterFrame ((packStep test)^[ (bitEncode (state rs [])).length + 1] (state rs [])) = _
  rw [run]
  · exact afterFrame_delimit _ _
  · have h := decoded_list_length_le (bitDecode_bitEncode rs)
    simp only [state, length_bitEncode_bits, List.length_append, length_delimit]
    omega

private def containsLabel (x : ℕ) (r : Row) := r.any fun a => decide (a = x)

private theorem containsLabel_iff (x : ℕ) (r : Row) : containsLabel x r ↔ x ∈ r := by
  simp [containsLabel, List.any_eq_true]

private def residual (x : ℕ) (f : Family) : Family :=
  (f.filter (containsLabel x)).map fun r => r.filter fun a => !decide (a = x)

private def reduce : ℕ → ℕ → Family → Family
  | 0, _, f => if f.isEmpty then [] else [[]]
  | d + 1, k, f =>
    let m := packing f
    if f.any List.isEmpty || decide (k < m.length) then [[]] else
      m.flatten.flatMap fun x => (reduce d k (residual x f)).map (x :: ·)

private theorem codeContains {X : Type} [BitstringEncoding X] {a : X → ℕ} {r : X → Row}
    (ha : Code a) (hr : Code r) : Code (fun x => containsLabel (a x) (r x)) :=
  codeAny hr (codeEq (codeSnd codeId) (codeComp (codeFst codeId) ha))

private theorem codeResidual {X : Type} [BitstringEncoding X] {a : X → ℕ} {f : X → Family}
    (ha : Code a) (hf : Code f) : Code (fun x => residual (a x) (f x)) :=
  codeMap (codeFilter hf (codeContains (codeComp (codeFst codeId) ha) (codeSnd codeId)))
    (codeFilter (codeSnd codeId) (codeNot (codeEq (codeSnd codeId)
      (codeComp (codeFst (codeFst codeId)) ha))))

private theorem codeFlatten {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y]
    {f : X → List (List Y)} (hf : Code f) : Code (fun x => (f x).flatten) := by
  have h := codeFlatMap hf (codeSnd codeId)
  change Code (fun x => (f x).flatMap id) at h
  simpa only [List.flatMap_id] using h

private theorem codeReduce (d : ℕ) : Code (fun p : ℕ × Family => reduce d p.1 p.2) := by
  induction d with
  | zero => exact codeIf (codeEmpty (codeSnd codeId)) (codeConst []) (codeConst [[]])
  | succ d ih =>
    have hm : Code (fun p : ℕ × Family => packing p.2) := codeComp (codeSnd codeId) codePacking
    have hnil := codeAny (codeSnd (codeId (X := ℕ × Family))) (codeEmpty (codeSnd codeId))
    have hlarge := codeLt (codeFst codeId) (codeLength hm)
    have hguard := codeIf hnil (codeConst true) hlarge
    have hg : Code (fun p : ℕ × Family =>
        p.2.any List.isEmpty || decide (p.1 < (packing p.2).length)) := by
      convert hguard using 2 with p
      cases p.2.any List.isEmpty <;> rfl
    apply codeIf hg (codeConst [[]])
    apply codeFlatMap (f := fun p => (reduce d p.1.1 (residual p.2 p.1.2)).map (p.2 :: ·))
      (codeFlatten hm)
    apply codeMap (f := fun p => p.1.2 :: p.2) (codeComp (codePair (codeFst (codeFst codeId))
      (codeResidual (codeSnd codeId) (codeSnd (codeFst codeId)))) ih)
    exact codeCons (codeSnd (codeFst codeId)) (codeSnd codeId)

private theorem length_flatMap_le {α β : Type} (l : List α) (g : α → List β) (b : ℕ)
    (h : ∀ x ∈ l, (g x).length ≤ b) : (l.flatMap g).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (g x).length]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x (by simp))

private theorem residual_mem {x : ℕ} {s : Row} {f : Family} : s ∈ residual x f ↔
    ∃ r ∈ f, x ∈ r ∧ r.filter (fun a => !decide (a = x)) = s := by
  simp [residual, List.mem_map, containsLabel_iff, and_assoc]

private theorem residual_width {f : Family} {d x : ℕ} (h : ∀ r ∈ f, r.length ≤ d + 1) :
    ∀ s ∈ residual x f, s.length ≤ d := by
  intro s hs
  obtain ⟨r, hr, hx, rfl⟩ := residual_mem.mp hs
  apply Nat.le_of_lt_succ
  exact (List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp⟩).trans_le (h r hr)

private theorem hits_residual {x : ℕ} {t : Finset ℕ} {f : Family} (hx : x ∉ t) :
    Hits t (residual x f) ↔ ∀ r ∈ f, x ∈ r → ∃ a ∈ t, a ∈ r := by
  constructor
  · intro h r hr hxr
    obtain ⟨a, ha, har⟩ := h _ (residual_mem.mpr ⟨r, hr, hxr, rfl⟩)
    exact ⟨a, ha, (List.mem_filter.mp har).1⟩
  · intro h s hs
    obtain ⟨r, hr, hxr, rfl⟩ := residual_mem.mp hs
    obtain ⟨a, ha, har⟩ := h r hr hxr
    exact ⟨a, ha, List.mem_filter.mpr ⟨har, by simpa using ne_of_mem_of_not_mem ha hx⟩⟩

private theorem packing_covers {f : Family} (hne : [] ∉ f) {r : Row} (hr : r ∈ f) :
    ∃ x ∈ (packing f).flatten, x ∈ r := by
  by_cases hm : r ∈ packing f
  · have hrne : r ≠ [] := fun e => hne (e ▸ hr)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r hrne
    exact ⟨x, List.mem_flatten.mpr ⟨r, hm, hx⟩, hx⟩
  · obtain ⟨s, hs, x, hxs, hxr⟩ := (overlaps_iff _ _).mp ((packing_spec f).2.2 r hr hm)
    exact ⟨x, List.mem_flatten.mpr ⟨s, hs, hxs⟩, hxr⟩

private theorem reduce_hits (d k : ℕ) (t : Finset ℕ) (ht : t.card ≤ k) (f : Family)
    (hw : ∀ r ∈ f, r.length ≤ d) : Hits t f ↔ Hits t (reduce d k f) := by
  induction d generalizing f with
  | zero =>
    cases f with
    | nil => rfl
    | cons r f =>
      have er : r = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hw r (by simp)))
      subst r
      simp [reduce, Hits]
  | succ d ih =>
    rw [reduce]
    split
    · rename_i h
      have hbad : ¬Hits t f := by
        intro hf
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h
          obtain ⟨a, _, ha⟩ := hf r hr
          simp [List.isEmpty_iff.mp he] at ha
        · exact (Nat.not_lt_of_ge ((packing_le t f hf).trans ht)) (of_decide_eq_true h)
      exact iff_of_false hbad (by simp [Hits])
    · rename_i h
      have hne : [] ∉ f := by
        intro hn
        exact h (by simp [List.any_eq_true.mpr ⟨[], hn, (rfl : [].isEmpty = true)⟩])
      constructor
      · intro hf s hs
        obtain ⟨x, _, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        by_cases hx : x ∈ t
        · exact ⟨x, hx, by simp⟩
        · have hres := (hits_residual hx).mpr (fun r hr _ => hf r hr)
          obtain ⟨a, ha, hau⟩ := (ih _ (residual_width hw)).mp hres u hu
          exact ⟨a, ha, List.mem_cons_of_mem _ hau⟩
      · intro hf r hr
        obtain ⟨x, hxm, hxr⟩ := packing_covers hne hr
        by_cases hx : x ∈ t
        · exact ⟨x, hx, hxr⟩
        · have hres : Hits t (reduce d k (residual x f)) := by
            intro u hu
            obtain ⟨a, ha, hau⟩ := hf (x :: u) (List.mem_flatMap.mpr
              ⟨x, hxm, List.mem_map_of_mem (f := (x :: ·)) hu⟩)
            exact ⟨a, ha, (List.mem_cons.mp hau).resolve_left (ne_of_mem_of_not_mem ha hx)⟩
          exact (hits_residual hx).mp ((ih _ (residual_width hw)).mpr hres) r hr hxr

private theorem reduce_rows (d k : ℕ) (f : Family) (hw : ∀ r ∈ f, r.length ≤ d)
    (P : ℕ → Prop) (hp : ∀ r ∈ f, ∀ a ∈ r, P a) : ∀ r ∈ reduce d k f,
    r.length ≤ d ∧ r.Nodup ∧ ∀ a ∈ r, P a := by
  induction d generalizing P f with
  | zero => cases f <;> simp [reduce]
  | succ d ih =>
    rw [reduce]
    split
    · simp
    · intro s hs
      obtain ⟨x, hxm, h⟩ := List.mem_flatMap.mp hs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hxm
      have hpx := hp r ((packing_spec f).1 r hr) x hxr
      have hprop : ∀ v ∈ residual x f, ∀ a ∈ v, P a ∧ a ≠ x := by
        intro v hv a ha
        obtain ⟨w, hwf, _, rfl⟩ := residual_mem.mp hv
        obtain ⟨haw, hax⟩ := List.mem_filter.mp ha
        exact ⟨hp w hwf a haw, by simpa using hax⟩
      obtain ⟨hlen, hn, hmem⟩ := ih _ (residual_width hw) _ hprop u hu
      exact ⟨Nat.succ_le_succ hlen, List.nodup_cons.mpr ⟨fun hx => (hmem x hx).2 rfl, hn⟩,
        fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ hpx) (fun h => (hmem a h).1)⟩

private theorem flatten_length_le (f : Family) (d : ℕ) (hw : ∀ r ∈ f, r.length ≤ d) :
    f.flatten.length ≤ f.length * d := by
  simpa only [List.flatMap_id] using length_flatMap_le f id d hw

private theorem reduce_length (d k : ℕ) (hk : 0 < k) (f : Family)
    (hw : ∀ r ∈ f, r.length ≤ d) : (reduce d k f).length ≤ d.factorial * k ^ d := by
  induction d generalizing f with
  | zero => cases f <;> simp [reduce]
  | succ d ih =>
    rw [reduce]
    split
    · have hpos : 0 < (d + 1).factorial * k ^ (d + 1) :=
        Nat.mul_pos (Nat.factorial_pos _) (pow_pos hk _)
      change 1 ≤ _
      omega
    · rename_i hg
      have hm : (packing f).length ≤ k := by
        by_contra! h
        exact hg (by simp [h])
      have hlen := flatten_length_le (packing f) (d + 1) fun r hr => hw r ((packing_spec f).1 r hr)
      calc
        _ ≤ (packing f).flatten.length * (d.factorial * k ^ d) :=
          length_flatMap_le _ _ _ fun x _ => by
            simpa only [List.length_map] using ih (residual x f) (residual_width hw)
        _ ≤ (k * (d + 1)) * (d.factorial * k ^ d) :=
          Nat.mul_le_mul_right _ (hlen.trans (Nat.mul_le_mul_right _ hm))
        _ = _ := by rw [Nat.factorial_succ, pow_succ]; ac_rfl

-- The rank counts occurrences, so distinct retained labels have distinct ranks even if the
-- flattened family has repeated labels. No iteration through the ambient universe is needed.
private def label (u : List ℕ) (a : ℕ) := (u.filter fun b => decide (b < a)).length

private theorem label_lt {u : List ℕ} {a : ℕ} (ha : a ∈ u) : label u a < u.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩

private theorem label_strict {u : List ℕ} {a b : ℕ} (ha : a ∈ u) (hab : a < b) :
    label u a < label u b := by
  have hs : (u.filter fun x => decide (x < a)).Sublist (u.filter fun x => decide (x < b)) :=
    List.monotone_filter_right u (fun x hx => by simpa using (of_decide_eq_true hx).trans hab)
  refine lt_of_le_of_ne hs.length_le (fun he => ?_)
  have hmem : a ∈ u.filter (fun x => decide (x < b)) := List.mem_filter.mpr ⟨ha, by simp [hab]⟩
  rw [← hs.eq_of_length he] at hmem
  simpa using (List.mem_filter.mp hmem).2

private theorem label_inj {u : List ℕ} {a b : ℕ} (ha : a ∈ u) (hb : b ∈ u)
    (he : label u a = label u b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((label_strict ha h).ne he)
  · exact h
  · exact False.elim ((label_strict hb h).ne he.symm)

private def compact (k : ℕ) (f : Family) : HittingSetInstance :=
  let u := f.flatten
  (max k u.length, f.map (List.map (label u)), k)

private theorem feasible_iff {n k : ℕ} {f : Family} (hn : ∀ r ∈ f, ∀ a ∈ r, a < n) :
    HittingSetFeasible (n, f, k) ↔ ∃ t : Finset ℕ, t.card ≤ k ∧ Hits t f := by
  constructor
  · rintro ⟨s, hsk, hs⟩
    refine ⟨s.image Fin.val, Finset.card_image_le.trans hsk, fun r hr => ?_⟩
    obtain ⟨a, ha, har⟩ := hs r hr
    exact ⟨a.val, Finset.mem_image_of_mem _ ha, har⟩
  · rintro ⟨t, htk, ht⟩
    let s := Finset.univ.filter fun a : Fin n => a.val ∈ t
    have hs : s.image Fin.val ⊆ t := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hb).2
    refine ⟨s, ?_, fun r hr => ?_⟩
    · rw [← Finset.card_image_of_injective s Fin.val_injective]
      exact (Finset.card_le_card hs).trans htk
    · obtain ⟨a, ha, har⟩ := ht r hr
      exact ⟨⟨a, hn r hr a har⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, har⟩

private theorem compact_range (k : ℕ) (f : Family) :
    ∀ r ∈ (compact k f).2.1, ∀ a ∈ r, a < (compact k f).1 := by
  intro s hs b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact (label_lt (List.mem_flatten.mpr ⟨r, hr, ha⟩)).trans_le (Nat.le_max_right _ _)

private theorem compact_wf (k : ℕ) (hk : 0 < k) (f : Family) (hn : ∀ r ∈ f, r.Nodup) :
    WellFormed (compact k f) := by
  refine ⟨fun s hs => ⟨?_, compact_range k f s hs⟩, hk, Nat.le_max_left _ _⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact (hn r hr).map_on fun a ha b hb =>
    label_inj (List.mem_flatten.mpr ⟨r, hr, ha⟩) (List.mem_flatten.mpr ⟨r, hr, hb⟩)

private theorem compact_feasible (k : ℕ) (f : Family) :
    HittingSetFeasible (compact k f) ↔ ∃ t : Finset ℕ, t.card ≤ k ∧ Hits t f := by
  rw [show HittingSetFeasible (compact k f) ↔ _ from feasible_iff (compact_range k f)]
  let u := f.flatten
  constructor
  · rintro ⟨t, htk, ht⟩
    let s := u.toFinset.filter fun a => label u a ∈ t
    have hs (a : ℕ) (ha : a ∈ s) : a ∈ u ∧ label u a ∈ t := by
      simpa [s] using ha
    have hinj : Set.InjOn (label u) s := fun a ha b hb => label_inj (hs a ha).1 (hs b hb).1
    have hsub : s.image (label u) ⊆ t := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact (hs _ ha).2
    refine ⟨s, ?_, fun r hr => ?_⟩
    · rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans htk
    · obtain ⟨b, hb, hbr⟩ := ht _ (List.mem_map_of_mem (f := List.map (label u)) hr)
      obtain ⟨a, har, rfl⟩ := List.mem_map.mp hbr
      exact ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_flatten.mpr ⟨r, hr, har⟩), hb⟩, har⟩
  · rintro ⟨s, hsk, hs⟩
    refine ⟨s.image (label u), Finset.card_image_le.trans hsk, fun v hv => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha, har⟩ := hs r hr
    exact ⟨_, Finset.mem_image_of_mem _ ha, List.mem_map_of_mem har⟩

private theorem codeCompact : Code (fun p : ℕ × Family => compact p.1 p.2) := by
  let u (p : ℕ × Family) := p.2.flatten
  have hu : Code u := codeFlatten (codeSnd codeId)
  have hn := codeLength hu
  have hk := codeFst (codeId (X := ℕ × Family))
  have hmax : Code (fun p : ℕ × Family => max p.1 (u p).length) := by
    convert codeIf (codeLt hk hn) hn hk using 2 with p
    simp only [decide_eq_true_eq]
    split <;> omega
  apply codePair hmax
  apply codePair _ hk
  apply codeMap (f := fun p : (ℕ × Family) × Row => p.2.map (label (u p.1))) (codeSnd codeId)
  apply codeMap (f := fun p : ((ℕ × Family) × Row) × ℕ => label (u p.1.1) p.2) (codeSnd codeId)
  exact codeLength (codeFilter (codeComp (codeFst (codeFst codeId)) hu)
    (codeLt (codeSnd codeId) (codeSnd (codeFst codeId))))

private def kernel (d : ℕ) (i : HittingSetInstance) := compact i.2.2 (reduce d i.2.2 i.2.1)

private theorem poly_kernel (d : ℕ) : IsPolyTime (kernel d) := by
  have hk := codeSnd (codeSnd (codeId (X := HittingSetInstance)))
  have hf := codeFst (codeSnd (codeId (X := HittingSetInstance)))
  have hrows := codeComp (codePair hk hf) (codeReduce d)
  obtain ⟨g, hg, eg⟩ := codeComp (codePair hk hrows) codeCompact
  exact polyEncoded hg eg

private theorem list_bits_le {X : Type} [BitstringEncoding X] (l : List X) (n : ℕ)
    (h : ∀ x ∈ l, (bitEncode x).length ≤ n) : (bitEncode l).length ≤ l.length * (2 * n + 1) := by
  rw [bitEncode_eq_flatMap]
  apply length_flatMap_le
  intro x hx
  rw [length_delimit]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h x hx)) 1

private noncomputable def bitBound (d : ℕ) : Polynomial ℕ :=
  let b := Polynomial.C d.factorial * Polynomial.X ^ d
  let u := b * Polynomial.C d
  2 * u + 1 + (2 * (b * (2 * (Polynomial.C d * (2 * u + 1)) + 1)) + 1) + Polynomial.X

private theorem output_bits {d k n : ℕ} {f : Family} (hm : f.length ≤ d.factorial * k ^ d)
    (hn : n ≤ d.factorial * k ^ d * d) (hw : ∀ r ∈ f, r.length ≤ d)
    (ha : ∀ r ∈ f, ∀ x ∈ r, x < n) :
    (bitEncode (n, f, k)).length ≤ (bitBound d).eval k := by
  let u := d.factorial * k ^ d * d
  have row (r : Row) (hr : r ∈ f) : (bitEncode r).length ≤ d * (2 * u + 1) := by
    apply (list_bits_le r u _).trans (Nat.mul_le_mul_right _ (hw r hr))
    intro x hx
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (((ha r hr x hx).le).trans hn)
  have rows := (list_bits_le f _ row).trans (Nat.mul_le_mul_right _ hm)
  have nbits := (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n).trans hn
  have kbits : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [encPair, encPair]
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, bitBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  dsimp only [u] at rows
  omega

/-- **Sunflower kernel for d-Hitting Set.** For every fixed positive integer `d`, there is a
polynomial-time kernelization of finite Hitting Set instances whose sets have size at most `d`,
with at most `d! * k^d * d` sets and at most `d! * k^d * d^2` universe elements.

An instance `(n, F, k)` uses the universe `{0, ..., n - 1}` and the positive-parameter convention
`0 < k ≤ n` of `WellFormed`. Each set is a list without repeated elements; collection entries
are counted with multiplicity, and empty sets are allowed. The output is well formed, has width
at most `d`, and has a positive parameter `k' ≤ k`; it has a hitting set of size at most `k'`
exactly when the input has one of size at most `k`. Input and output use the canonical product
and list bitstring encodings with Mathlib's binary natural-number encoding. The entire encoded
output has length bounded by a polynomial in `k`, chosen together with the algorithm for each
fixed `d`, so retained labels and the output parameter are included in the kernel size.

Source: M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 2.6,
Theorem 2.26, https://doi.org/10.1007/978-3-319-21275-3. -/
public theorem d_hitting_set_has_polynomial_kernel (d : ℕ) (hd : 0 < d) :
    ∃ (K : HittingSetInstance → HittingSetInstance) (q : Polynomial ℕ),
      IsPolyTime K ∧
      ∀ (I : HittingSetInstance), WellFormed I →
        (∀ S ∈ I.2.1, S.length ≤ d) →
        let J := K I
        WellFormed J ∧
          (∀ S ∈ J.2.1, S.length ≤ d) ∧
          J.2.2 ≤ I.2.2 ∧
          (HittingSetFeasible I ↔ HittingSetFeasible J) ∧
          J.2.1.length ≤ d.factorial * I.2.2 ^ d * d ∧
          J.1 ≤ d.factorial * I.2.2 ^ d * d ^ 2 ∧
          (bitEncode J).length ≤ q.eval I.2.2 := by
  refine ⟨kernel d, bitBound d, poly_kernel d, ?_⟩
  rintro ⟨n, f, k⟩ hI hw
  let g := reduce d k f
  have hk : 0 < k := hI.2.1
  have hvalid := reduce_rows d k f hw (fun a => a < n) (fun r hr => (hI.1 r hr).2)
  have hg : ∀ r ∈ g, r.length ≤ d := fun r hr => (hvalid r hr).1
  have hm : g.length ≤ d.factorial * k ^ d := reduce_length d k hk f hw
  have hkU : k ≤ d.factorial * k ^ d * d :=
    ((Nat.le_pow hd).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d))).trans
      (Nat.le_mul_of_pos_right _ hd)
  have huniv : (compact k g).1 ≤ d.factorial * k ^ d * d :=
    max_le hkU ((flatten_length_le g d hg).trans (Nat.mul_le_mul_right d hm))
  have hwidth : ∀ r ∈ (compact k g).2.1, r.length ≤ d := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    simpa only [List.length_map] using hg r hr
  have hrows : (compact k g).2.1.length ≤ d.factorial * k ^ d := by
    simpa only [compact, List.length_map] using hm
  change WellFormed (compact k g) ∧ _
  refine ⟨compact_wf k hk g (fun r hr => (hvalid r hr).2.1), hwidth, le_rfl, ?_,
    hrows.trans (Nat.le_mul_of_pos_right _ hd), ?_, output_bits hrows huniv hwidth
      (compact_range k g)⟩
  · change HittingSetFeasible (n, f, k) ↔ HittingSetFeasible (compact k g)
    rw [feasible_iff (fun r hr => (hI.1 r hr).2), compact_feasible]
    exact exists_congr fun t => and_congr_right fun ht => reduce_hits d k t ht f hw
  · exact huniv.trans (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0 < 2)))

end WantedExt.TheoryOfComputation.DHittingSetKernel
