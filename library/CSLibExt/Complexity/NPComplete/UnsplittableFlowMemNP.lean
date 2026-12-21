/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnsplittableFlowDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# UNSPLITTABLE FLOW belongs to NP

The certificate gives a walk for each commodity. Erasing cycles can only decrease loads.
For each edge two lists carry suffix sums: the demands using the edge (zero for other
commodities), and at most `K` copies of the capacity. The second list need never be longer
than the number of commodities, since each demand is bounded by each capacity. Thus even
for binary `K` only addition and comparison are needed. Simple paths use at most as many
edges as the input lists, irrespective of the binary vertex count.

The verifier works on raw frames. `Reads` and `Checks` track what a polynomial-time
operation does on *every* successful decoding, not just canonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd frames_of_decode size_decodeNat_le
  length_encode_list_le)

private abbrev Bits := List Bool

section Operations

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Checks (p : A → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → (r x = true ↔ p a)

private theorem pack_decode {x y : Bits} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hx, hy]

private theorem selfRead (A : Type) [BitstringEncoding A] : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem constRead (A : Type) [BitstringEncoding A] (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

private theorem Checks.onField {p : B → Prop} {f : A → B} (h : Checks p) (hf : Reads f) :
    Checks fun a => p (f a) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := hf
  exact ⟨_, hs.comp hr, fun x a hx => h _ _ (k x a hx)⟩

private theorem Checks.congr {p q : A → Prop} (h : Checks p) (e : ∀ a, p a ↔ q a) :
    Checks q := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr, fun x a hx => (h x a hx).trans (e a)⟩

private theorem Checks.and {p q : A → Prop} (hp : Checks p) (hq : Checks q) :
    Checks fun a => p a ∧ q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  exact ⟨_, combine Bool.and hr hs, fun x a hx =>
    by simp only [Bool.and_eq_true, h x a hx, k x a hx]⟩

private theorem Checks.or {p q : A → Prop} (hp : Checks p) (hq : Checks q) :
    Checks fun a => p a ∨ q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  exact ⟨_, combine Bool.or hr hs, fun x a hx =>
    by simp only [Bool.or_eq_true, h x a hx, k x a hx]⟩

private theorem Checks.not {p : A → Prop} (hp : Checks p) : Checks fun a => ¬p a := by
  obtain ⟨r, hr, h⟩ := hp
  exact ⟨_, polyNotB hr, fun x a hx => by simp [← h x a hx]⟩

variable {f g k : A → ℕ}

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Checks fun a => f a = g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, j⟩ := hg
  exact ⟨_, polyNatEq hr hs, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (j x a hx)]⟩

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Checks fun a => f a < g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, j⟩ := hg
  exact ⟨_, polyNatLt hr hs, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (j x a hx)]⟩

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Checks fun a => f a ≤ g a :=
  (hg.lt hf).not.congr fun _ => not_lt

private theorem Reads.addEq (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Checks fun a => f a + g a = k a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, j⟩ := hg
  obtain ⟨t, ht, l⟩ := hk
  exact ⟨_, polyNatAdd hr hs ht, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (j x a hx),
      Option.some.inj (l x a hx)]⟩

private theorem Reads.lenLe {l : A → List B} (hl : Reads l) (hf : Reads f) :
    Checks fun a => (l a).length ≤ f a := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, j⟩ := hf
  exact ⟨_, polyNotB (polyFrameLt hs hr), fun x a hx => by
    simp [frameLt_decode (h x a hx), Option.some.inj (j x a hx)]⟩

private theorem Reads.all {l : A → List B} {p : A × B → Prop} (hl : Reads l) (hp : Checks p) :
    Checks fun a => ∀ b ∈ l a, p (a, b) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, j⟩ := hp
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun x y => s (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hs) hi hr, fun x a hx => ?_⟩
  rw [allF_decode (h x a hx) (Q := fun b => decide (p (a, b))) (by
    intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact j _ _ (pack_decode hx hy)), List.all_eq_true]
  simp only [decide_eq_true_eq]

private theorem Reads.exists {l : A → List B} {p : A × B → Prop} (hl : Reads l) (hp : Checks p) :
    Checks fun a => ∃ b ∈ l a, p (a, b) := by
  exact (hl.all hp.not).not.congr fun a => by simp

private theorem Reads.zip {l : A → List B} {m : A → List C} {p : A × B × C → Prop}
    (hl : Reads l) (hm : Reads m) (hp : Checks p) :
    Checks fun a => List.Forall₂ (fun b c => p (a, b, c)) (l a) (m a) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨t, ht, k⟩ := hm
  obtain ⟨s, hs, j⟩ := hp
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h₁ := polyAfterFrame.comp polyFirstFrame
  have h₂ := polyAfterFrame.comp polyAfterFrame
  refine ⟨_, polyAll2 (P := fun x y z => s (delimit x ++ (delimit y ++ z)))
    ((polyPack polyFirstFrame (polyPack h₁ h₂)).comp hs) hi hr ht, fun x a hx => ?_⟩
  rw [all2_decode (h x a hx) (k x a hx) (Q := fun b c => decide (p (a, b, c))) (by
    intro y z b c hy hz
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact j _ _ (pack_decode hx (pack_decode hy hz)))]
  simp only [List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Prod.forall]

private theorem Reads.headD {l : A → List B} {d : A → B} (hl : Reads l) (hd : Reads d) :
    Reads fun a => (l a).headD (d a) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, j⟩ := hd
  refine ⟨_, polyIte (hr.comp polyIsEmpty) hs (hr.comp polyFirstFrame), fun x a hx => ?_⟩
  obtain ⟨bs, he, hb⟩ := frames_of_decode (h x a hx)
  simp only [Function.comp_apply, he]
  generalize l a = as at hb ⊢
  cases hb with
  | nil => exact j x a hx
  | @cons b v bs vs hv _ =>
    have hn : delimit b ++ (bs.map delimit).flatten ≠ [] := by
      intro e
      have := congrArg List.length e
      simp [length_delimit] at this
    simp only [List.map_cons, List.flatten_cons, List.isEmpty_eq_false_iff.mpr hn,
      Bool.false_eq_true, ite_false, firstFrame_delimit, List.headD_cons, hv]

-- At each nonempty suffix check a predicate of its head and the remaining list.
private def Suffixes {D : Type} (p : D → List D → Prop) : List D → Prop
  | [] => True
  | b :: bs => p b bs ∧ Suffixes p bs

-- A failing test freezes the state, so the final list is empty exactly on success.
private def advance (s : Bits → Bool) (x : Bits) : Bits :=
  if s x then delimit (firstFrame x) ++ afterFrame (afterFrame x) else x

private theorem advance_spec {p : A × B × List B → Prop} {s : Bits → Bool}
    (hs : ∀ x a, bitDecode x = some a → (s x = true ↔ p a)) {x : Bits} {a : A}
    (hx : bitDecode x = some a) {bs : List Bits} {l : List B}
    (hb : List.Forall₂ (fun b v => bitDecode b = some v) bs l) (n : ℕ) (hn : l.length ≤ n) :
    afterFrame ((advance s)^[n] (delimit x ++ (bs.map delimit).flatten)) = [] ↔
      Suffixes (fun b t => p (a, b, t)) l := by
  induction hb generalizing n with
  | nil =>
    have he : advance s (delimit x ++ []) = delimit x ++ [] := by
      simp only [advance, firstFrame_delimit, afterFrame_delimit, afterFrame_nil, ite_self]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed he, afterFrame_delimit,
      Suffixes]
  | @cons b v bs vs hv hvs ih =>
    let y := (bs.map delimit).flatten
    have hy : bitDecode y = some vs := by
      change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM bitDecode) = some vs
      rw [undelimitBlocks_flatten_delimit]
      exact List.mapM_eq_some_iff_forall₂.mpr hvs
    have ht := hs _ _ (pack_decode hx (pack_decode hv hy))
    simp only [List.map_cons, List.flatten_cons, Suffixes]
    by_cases hp : p (a, v, vs)
    · cases n with
      | zero => simp at hn
      | succ n =>
        rw [Function.iterate_succ_apply, advance, ite_eq_left (ht.mpr hp), firstFrame_delimit,
          afterFrame_delimit, afterFrame_delimit, ih n (by simpa using hn), and_iff_right hp]
    · have he : advance s (delimit x ++ (delimit b ++ y)) = delimit x ++ (delimit b ++ y) :=
        ite_eq_right (mt ht.mp hp)
      rw [Function.iterate_fixed he, afterFrame_delimit]
      simp [hp, show delimit b ≠ [] by
        intro e
        have := congrArg List.length e
        simp [length_delimit] at this]

private theorem Reads.suffixes {l : A → List B} {p : A × B × List B → Prop}
    (hl : Reads l) (hp : Checks p) :
    Checks fun a => Suffixes (fun b t => p (a, b, t)) (l a) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, j⟩ := hp
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have step : IsPolyTime (advance s) :=
    polyIte hs (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)) hi
  have loop := step.iterate 3 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames t
    have := length_afterFrame_le (afterFrame t)
    unfold advance
    split
    · simp only [List.length_append, length_delimit]
      omega
    · omega
  refine ⟨_, (((polyPack hi hr).comp loop).comp polyAfterFrame).comp polyIsEmpty,
    fun x a hx => ?_⟩
  have hb := decoded_list_length_le (h x a hx)
  obtain ⟨bs, he, hf⟩ := frames_of_decode (h x a hx)
  simp only [Function.comp_apply, List.isEmpty_iff, he]
  exact advance_spec j hx hf _ (by rw [length_bitEncode_bits, List.length_append, ← he]; omega)

end Operations

/-! ### Certificate format and checks -/

private abbrev Arc := ℕ × ℕ
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Route := ℕ × List Arc
private abbrev Trace := List (ℕ × ℕ)
private abbrev Certificate := List Route × List (Trace × Trace)
private abbrev Input := UnsplittableFlowInstance × Certificate

private def key (e : Edge) : Sym2 ℕ := s(e.1, e.2.1)
private def pair (a : Arc) : Sym2 ℕ := s(a.1, a.2)
private def start (t : ℕ) (w : List Arc) := (w.headD (t, t)).1

private def WalkOK (E : List Edge) (s t : ℕ) (w : List Arc) : Prop :=
  start t w = s ∧ Suffixes (fun a tail =>
    a.2 = start t tail ∧ ∃ e ∈ E, key e = pair a) w

private def total (z : Trace) := (z.headD (0, 0)).2

private def Adds (z : Trace) : Prop :=
  Suffixes (fun a tail => a.1 + total tail = a.2) z

-- A charge must cover a commodity if its walk uses this edge, in either direction.
private def Covers (e : Edge) (r : Route) (a : ℕ × ℕ) : Prop :=
  key e ∈ r.2.map pair → a.1 = r.1

private def Budget (K : ℕ) (R : List Route) (e : Edge) (z : Trace × Trace) : Prop :=
  List.Forall₂ (Covers e) R z.1 ∧ Adds z.1 ∧ Adds z.2 ∧ z.2.length ≤ K ∧
    (∀ a ∈ z.2, a.1 = e.2.2) ∧ total z.1 ≤ total z.2

private def Accept (q : Input) : Prop :=
  WellFormed q.1 ∧
    List.Forall₂ (fun t r => t.2 = r.1 ∧ WalkOK q.1.2.1 q.1.2.2.1 t.1 r.2)
      q.1.2.2.2.1 q.2.1 ∧
    List.Forall₂ (Budget q.1.2.2.2.2 q.2.1) q.1.2.1 q.2.2

private theorem nodup_map_iff {A B : Type} (f : A → B) (l : List A) :
    Suffixes (fun a tail => ∀ b ∈ tail, ¬f b = f a) l ↔ (l.map f).Nodup := by
  induction l with
  | nil => simp [Suffixes]
  | cons a l ih => simp [Suffixes, ih]

private theorem checkWellFormed : Checks WellFormed := by
  have x := selfRead UnsplittableFlowInstance
  have e := selfRead (UnsplittableFlowInstance × Edge)
  have t := selfRead (UnsplittableFlowInstance × Arc)
  have f := selfRead ((UnsplittableFlowInstance × Edge) × Edge)
  have g := selfRead ((UnsplittableFlowInstance × Arc) × Edge)
  have a := selfRead ((UnsplittableFlowInstance × Edge × List Edge) × Edge)
  have b := selfRead ((UnsplittableFlowInstance × Arc × List Arc) × Arc)
  have nd := x.snd.fst.suffixes
    ((selfRead (UnsplittableFlowInstance × Edge × List Edge)).snd.snd.all
    (((a.snd.fst.eq a.fst.snd.fst.fst).and (a.snd.snd.fst.eq a.fst.snd.fst.snd.fst)).not))
  have nd' := x.snd.snd.snd.fst.suffixes
    ((selfRead (UnsplittableFlowInstance × Arc × List Arc)).snd.snd.all
      (b.snd.fst.eq b.fst.snd.fst.fst).not)
  have edges := x.snd.fst.all ((e.snd.fst.lt e.fst.fst).and ((e.snd.snd.fst.lt e.fst.fst).and
    ((e.snd.fst.eq e.snd.snd.fst).not.and (e.fst.snd.fst.exists
      ((f.snd.fst.eq f.fst.snd.snd.fst).and (f.snd.snd.fst.eq f.fst.snd.fst))).not)))
  have caps := x.snd.fst.all ((constRead _ 0).lt e.snd.snd.snd)
  have sinks := x.snd.snd.snd.fst.all (t.snd.fst.lt t.fst.fst)
  have diff := (x.snd.snd.snd.fst.exists (t.snd.fst.eq t.fst.snd.snd.fst)).not
  have demands := x.snd.snd.snd.fst.all (((constRead _ 0).lt t.snd.snd).and
    (t.fst.snd.fst.all (g.fst.snd.snd.le g.snd.snd.snd)))
  refine ((nd.and edges).and (caps.and ((x.snd.snd.fst.lt x.fst).and
    (sinks.and (nd'.and (diff.and (demands.and ((constRead _ 0).lt x.snd.snd.snd.snd)))))))).congr
    fun i => ?_
  simp only [WellFormed, ← nodup_map_iff, List.mem_map, Prod.mk.injEq, ne_eq]

section CheckFields

variable {A : Type} [BitstringEncoding A]

private theorem sameEdge {e : A → Edge} {a : A → Arc} (he : Reads e) (ha : Reads a) :
    Checks fun x => key (e x) = pair (a x) := by
  refine (((he.fst.eq ha.fst).and (he.snd.fst.eq ha.snd)).or
    ((he.fst.eq ha.snd).and (he.snd.fst.eq ha.fst))).congr fun _ => Sym2.eq_iff.symm

private theorem readStart {t : A → ℕ} {w : A → List Arc} (ht : Reads t) (hw : Reads w) :
    Reads fun x => start (t x) (w x) := by
  obtain ⟨r, hr, h⟩ := ht
  exact (hw.headD (d := fun x => (t x, t x))
    ⟨_, polyPack hr hr, fun x a hx => pack_decode (h x a hx) (h x a hx)⟩).fst

private theorem readTotal {z : A → Trace} (hz : Reads z) : Reads fun a => total (z a) :=
  (hz.headD (constRead _ (0, 0))).snd

end CheckFields

private theorem checkAdds : Checks Adds := by
  have a := (selfRead (Trace × Arc × Trace)).snd
  exact (selfRead Trace).suffixes (a.fst.fst.addEq (readTotal a.snd) a.fst.snd)

private theorem checkRoutes : Checks fun q : Input =>
    List.Forall₂ (fun t r => t.2 = r.1 ∧ WalkOK q.1.2.1 q.1.2.2.1 t.1 r.2)
      q.1.2.2.2.1 q.2.1 := by
  let D := Input × Arc × Route
  let F := D × Arc × List Arc
  have q := selfRead Input
  have d := selfRead D
  have f := selfRead F
  have g := selfRead (F × Edge)
  have hw := d.snd.snd.snd.suffixes
    ((f.snd.fst.snd.eq (readStart f.fst.snd.fst.fst f.snd.snd)).and
      (f.fst.fst.fst.snd.fst.exists (sameEdge g.snd g.fst.snd.fst)))
  exact q.fst.snd.snd.snd.fst.zip q.snd.fst ((d.snd.fst.snd.eq d.snd.snd.fst).and
    (((readStart d.snd.fst.fst d.snd.snd.snd).eq d.fst.fst.snd.snd.fst).and hw))

private theorem checkBudgets : Checks fun q : Input =>
    List.Forall₂ (Budget q.1.2.2.2.2 q.2.1) q.1.2.1 q.2.2 := by
  let D := Input × Edge × Trace × Trace
  let F := D × Route × Arc
  have q := selfRead Input
  have d := selfRead D
  have f := selfRead F
  have g := selfRead (F × Arc)
  have b := selfRead (D × Arc)
  have l := d.snd.snd.fst
  have r := d.snd.snd.snd
  have mem := f.snd.fst.snd.exists (sameEdge g.fst.fst.snd.fst g.snd)
  have cov : Checks fun x : F => Covers x.1.2.1 x.2.1 x.2.2 := by
    refine (mem.not.or (f.snd.snd.fst.eq f.snd.fst.fst)).congr fun x => ?_
    simp only [Covers, List.mem_map, or_iff_not_imp_left, not_not, eq_comm]
  exact q.fst.snd.fst.zip q.snd.snd ((d.fst.snd.fst.zip l cov).and
    ((checkAdds.onField l).and ((checkAdds.onField r).and ((r.lenLe d.fst.fst.snd.snd.snd.snd).and
      ((r.all (b.snd.fst.eq b.fst.snd.fst.snd.snd)).and ((readTotal l).le (readTotal r)))))))

private theorem checkAccept : Checks Accept :=
  (checkWellFormed.onField (selfRead Input).fst).and (checkRoutes.and checkBudgets)

/-! ### Walk certificates -/

variable {i : UnsplittableFlowInstance}

private theorem walkOK_cons (E : List Edge) (s t : ℕ) (a : Arc) (w : List Arc) :
    WalkOK E s t (a :: w) ↔ a.1 = s ∧ (∃ e ∈ E, key e = pair a) ∧ WalkOK E a.2 t w := by
  simp only [WalkOK, Suffixes, start, List.headD_cons]
  exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.1.1.symm, h.2.2⟩,
    fun h => ⟨h.1, ⟨h.2.2.1.symm, h.2.1⟩, h.2.2.2⟩⟩

private theorem arc_of_adj {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, key e = pair (u.val, v.val) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1.map (fun e => (e.1, e.2.1)) ∨
    (v.val, u.val) ∈ i.2.1.map (fun e => (e.1, e.2.1))) at h
  simp only [List.mem_map, Prod.mk.injEq] at h
  rcases h.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, Sym2.eq_iff.mpr (Or.inl h)⟩
  · exact ⟨e, he, Sym2.eq_iff.mpr (Or.inr h)⟩

private theorem walk_of_code (hw : WellFormed i) {u v : Fin i.1} {w : List Arc}
    (h : WalkOK i.2.1 u.val v.val w) :
    ∃ p : (Graph i).Walk u v, p.edges.map (Sym2.map Fin.val) = w.map pair := by
  induction w generalizing u with
  | nil =>
    have he : v = u := Fin.ext h.1
    subst u
    exact ⟨.nil, rfl⟩
  | cons a w ih =>
    obtain ⟨ha, ⟨e, he, hk⟩, htail⟩ := (walkOK_cons ..).mp h
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    have hor : (e.1 = a.1 ∧ e.2.1 = a.2) ∨ (e.1 = a.2 ∧ e.2.1 = a.1) := Sym2.eq_iff.mp hk
    let z : Fin i.1 := ⟨a.2, by omega⟩
    have hadj : (Graph i).Adj u z := by
      refine ⟨fun h => ?_, ?_⟩
      · have : u.val = a.2 := congrArg Fin.val h
        omega
      · rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (List.mem_map.mpr ⟨e, he, Prod.ext (h₁.trans ha) h₂⟩)
        · exact Or.inr (List.mem_map.mpr ⟨e, he, Prod.ext h₁ (h₂.trans ha)⟩)
    obtain ⟨p, hp⟩ := ih (u := z) htail
    refine ⟨.cons hadj p, ?_⟩
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hp, Sym2.map_mk, pair, ha, z]

private theorem code_of_walk {u v : Fin i.1} (p : (Graph i).Walk u v) :
    ∃ w, WalkOK i.2.1 u.val v.val w ∧ p.edges.map (Sym2.map Fin.val) = w.map pair ∧
      (∀ a ∈ w, a.1 < i.1 ∧ a.2 < i.1) ∧ w.map pair ⊆ i.2.1.map key := by
  induction p with
  | nil => exact ⟨[], ⟨rfl, trivial⟩, rfl, by simp, by simp⟩
  | @cons u z v h p ih =>
    obtain ⟨w, hw, he, hb, hm⟩ := ih
    have ha := arc_of_adj h
    refine ⟨(u.val, z.val) :: w, (walkOK_cons ..).mpr ⟨rfl, ha, hw⟩, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.map_cons, he]; rfl
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨u.isLt, z.isLt⟩, hb⟩
    · rw [List.map_cons, List.cons_subset]
      exact ⟨List.mem_map.mpr ha, hm⟩

private theorem code_of_path {u v : Fin i.1} (p : (Graph i).Path u v) :
    ∃ w, WalkOK i.2.1 u.val v.val w ∧ p.1.edges.map (Sym2.map Fin.val) = w.map pair ∧
      (∀ a ∈ w, a.1 < i.1 ∧ a.2 < i.1) ∧ w.length ≤ i.2.1.length := by
  obtain ⟨w, hw, he, hb, hm⟩ := code_of_walk p.1
  have hn : (w.map pair).Nodup := he ▸
    p.2.isTrail.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  exact ⟨w, hw, he, hb, by simpa using hn.length_le_of_subset hm⟩

/-! ### Soundness of the two addition traces -/

private theorem adds_total {z : Trace} (hz : Adds z) : total z = (z.map Prod.fst).sum := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change a.1 + total z = a.2 ∧ Adds z at hz
    rw [List.map_cons, List.sum_cons, ← ih hz.2, hz.1]
    rfl

private theorem budget_bound {K : ℕ} {R : List Route} {e : Edge} {z : Trace × Trace}
    (hb : Budget K R e z) : (z.1.map Prod.fst).sum ≤ K * e.2.2 := by
  obtain ⟨-, h₁, h₂, hl, hv, ht⟩ := hb
  rw [← adds_total h₁]
  refine ht.trans ?_
  rw [adds_total h₂]
  have h := List.sum_le_length_nsmul (z.2.map Prod.fst) e.2.2 fun v h => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact (hv a ha).le
  rw [List.length_map, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hl)

private theorem get_of_length {A : Type} {l : List A} {m : ℕ} (h : m = l.length) :
    ∃ f : Fin m → A, l = List.ofFn f := by
  subst m
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem get_zip {A B : Type} {m : ℕ} {f : Fin m → A} {g : Fin m → B} {p : A → B → Prop}
    (h : List.Forall₂ p (List.ofFn f) (List.ofFn g)) (j : Fin m) : p (f j) (g j) := by
  simpa [List.get_eq_getElem] using h.get (i := j.val) (by simp) (by simp)

private theorem sound {c : Certificate} (h : Accept (i, c)) :
    WellFormed i ∧ UnsplittableFlowFeasible i := by
  classical
  obtain ⟨hw, hr, hb⟩ := h
  refine ⟨hw, fun hs ht => ?_⟩
  obtain ⟨r, he⟩ := get_of_length hr.length_eq
  dsimp only at hr hb he
  rw [he] at hr hb
  conv at hr => arg 2; rw [← List.ofFn_get i.2.2.2.1]
  have routes := get_zip hr
  have reach (j : Fin i.2.2.2.1.length) :
      ∃ p : (Graph i).Path ⟨i.2.2.1, hs⟩ ⟨(i.2.2.2.1.get j).1, ht j⟩,
        p.1.edges.map (Sym2.map Fin.val) ⊆ (r j).2.map pair := by
    obtain ⟨p, hp⟩ := walk_of_code hw (u := ⟨i.2.2.1, hs⟩)
      (v := ⟨(i.2.2.2.1.get j).1, ht j⟩) (routes j).2
    exact ⟨p.toPath, hp ▸ List.map_subset _ p.edges_toPath_subset_edges⟩
  choose paths hpaths using reach
  refine ⟨paths, fun e he => ?_⟩
  obtain ⟨k, hk⟩ := List.get_of_mem he
  obtain ⟨z, hz⟩ : ∃ z, Budget i.2.2.2.2 (List.ofFn r) e z := by
    rw [← hk]
    exact ⟨_, hb.get k.isLt (by rw [← hb.length_eq]; exact k.isLt)⟩
  have hl := hz.1.length_eq
  rw [List.length_ofFn] at hl
  obtain ⟨a, ha⟩ := get_of_length hl
  have hc := hz.1
  rw [ha] at hc
  refine le_trans ?_ (budget_bound hz)
  rw [ha, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i hmem
    exact ((routes j).1.trans (get_zip hc j (hpaths j hmem)).symm).le
  · exact Nat.zero_le _

/-! ### Short certificates -/

-- The raw length bounds both list lengths and each relevant binary field, even when
-- the input uses noncanonical encodings. No bound on the *value* of `n` is needed.
private theorem input_bounds {x : Bits} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length + 1 ∧ i.2.2.2.1.length ≤ x.length + 1 ∧
    i.1.size ≤ x.length + 1 ∧ (∀ e ∈ i.2.1, e.2.2.size ≤ x.length + 1) ∧
    ∀ t ∈ i.2.2.2.1, t.2.size ≤ x.length + 1 := by
  obtain ⟨n, E, s, T, K⟩ := i
  obtain ⟨a, b, rfl, hn, h⟩ := decoded_pair_parts hx
  obtain ⟨c, d, rfl, hE, h⟩ := decoded_pair_parts h
  obtain ⟨f, g, rfl, -, h⟩ := decoded_pair_parts h
  obtain ⟨r, t, rfl, hT, -⟩ := decoded_pair_parts h
  have he := sum_le_of_decode (fun e : Edge => e.2.2.size) (by
    rintro q ⟨u, v, w⟩ h
    obtain ⟨p, s, rfl, -, h⟩ := decoded_pair_parts h
    obtain ⟨b, z, rfl, -, hz⟩ := decoded_pair_parts h
    have := size_decodeNat_le z
    rw [Option.some.inj hz] at this
    simp only [List.length_append, length_delimit]
    omega) hE
  have ht := sum_le_of_decode (fun t : Arc => t.2.size) (by
    rintro q ⟨u, v⟩ h
    obtain ⟨p, z, rfl, -, hz⟩ := decoded_pair_parts h
    have := size_decodeNat_le z
    rw [Option.some.inj hz] at this
    simp only [List.length_append, length_delimit]
    omega) hT
  have hsize := size_decodeNat_le a
  rw [Option.some.inj hn] at hsize
  have := decoded_list_length_le hE
  have := decoded_list_length_le hT
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, by omega, fun e h => ?_, fun t h => ?_⟩
  · exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Edge => e.2.2.size) h)).trans
      (he.trans (by omega))
  · exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : Arc => t.2.size) h)).trans
      (ht.trans (by omega))

private theorem pair_length {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (p : A × B) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

-- Store the current summand and sum of the entire suffix at each position.
private def traceOf : List ℕ → Trace
  | [] => []
  | a :: l => (a, a + l.sum) :: traceOf l

private theorem traceOf_spec (l : List ℕ) :
    Adds (traceOf l) ∧ total (traceOf l) = l.sum ∧ (traceOf l).map Prod.fst = l := by
  induction l with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons a l ih =>
    exact ⟨⟨congrArg (a + ·) ih.2.1, ih.1⟩, by simp [total, traceOf],
      by simp [traceOf, ih.2.2]⟩

private theorem traceOf_length (l : List ℕ) : (traceOf l).length = l.length := by
  rw [← List.length_map Prod.fst, (traceOf_spec l).2.2]

private theorem traceOf_entry {l : List ℕ} {a : Arc} (h : a ∈ traceOf l) :
    a.1 ≤ a.2 ∧ a.2 ≤ l.sum := by
  induction l with
  | nil => simp [traceOf] at h
  | cons b l ih =>
    rw [traceOf, List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | h
    · exact ⟨Nat.le_add_right .., le_rfl⟩
    · exact ⟨(ih h).1, (ih h).2.trans (Nat.le_add_left ..)⟩

private theorem traceOf_size {l : List ℕ} {N : ℕ} (hl : l.length ≤ N)
    (hb : ∀ a ∈ l, a.size ≤ N) : (bitEncode (traceOf l)).length ≤ N * (12 * N + 3) := by
  have hs : l.sum < 2 ^ (2 * N) := by
    have h := List.sum_le_length_nsmul l (2 ^ N) fun a ha => (Nat.size_le.mp (hb a ha)).le
    rw [smul_eq_mul] at h
    rw [two_mul, pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hl Nat.lt_two_pow_self)
      (by positivity))
  refine (length_encode_list_le (6 * N + 1) (traceOf l) ?_).trans
    (Nat.mul_le_mul (by rwa [traceOf_length]) (by omega))
  intro a ha
  obtain ⟨h₁, h₂⟩ := traceOf_entry ha
  have h₂' : a.2.size ≤ 2 * N := Nat.size_le.mpr (lt_of_le_of_lt h₂ hs)
  have := Nat.size_le_size h₁
  rw [pair_length, BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
  omega

-- Saturating the number of capacity copies at the number of commodities keeps the
-- certificate short even when `K` exceeds the length of the input.
private theorem make_budget {m K N : ℕ} {r : Fin m → Route} {e : Edge}
    (hm : m ≤ N) (hc : e.2.2.size ≤ N) (hd : ∀ j, (r j).1 ≤ e.2.2)
    (hload : (∑ j ∈ Finset.univ.filter fun j => key e ∈ (r j).2.map pair, (r j).1) ≤
      K * e.2.2) :
    ∃ z, Budget K (List.ofFn r) e z ∧ (bitEncode z).length ≤ 3 * (N * (12 * N + 3)) + 1 := by
  let charges := List.ofFn fun j => if key e ∈ (r j).2.map pair then (r j).1 else 0
  let copies := List.replicate (min K m) e.2.2
  have hl : charges.length = m := List.length_ofFn
  have hb : ∀ a ∈ charges, a ≤ e.2.2 := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    split
    · exact hd j
    · exact Nat.zero_le _
  have hle : charges.sum ≤ copies.sum := by
    have h := List.sum_le_length_nsmul charges e.2.2 hb
    rw [smul_eq_mul, hl] at h
    have hk : charges.sum ≤ K * e.2.2 := by
      rw [Finset.sum_filter] at hload
      simpa only [charges, List.sum_ofFn] using hload
    unfold copies
    rw [List.sum_replicate, smul_eq_mul]
    rcases le_total K m with hkm | hmk
    · rwa [min_eq_left hkm]
    · rwa [min_eq_right hmk]
  obtain ⟨ha, hta, hma⟩ := traceOf_spec charges
  obtain ⟨hb', htb, hmb⟩ := traceOf_spec copies
  refine ⟨(traceOf charges, traceOf copies), ⟨?_, ha, hb', ?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    apply (List.forall₂_map_right_iff
      (R := fun (r : Route) a => key e ∈ r.2.map pair → a = r.1)
      (f := Prod.fst (β := ℕ))).mp
    rw [hma]
    refine List.forall₂_iff_get.mpr ⟨by simp [hl], fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, charges, List.getElem_ofFn]
    exact fun h => ite_eq_left h
  · simp [traceOf_length, copies]
  · intro a h
    have := List.mem_map_of_mem (f := Prod.fst) h
    rw [hmb] at this
    exact (List.mem_replicate.mp this).2
  · exact hta.le.trans (hle.trans htb.ge)
  · have h₁ := traceOf_size (hl.le.trans hm) fun a ha => (Nat.size_le_size (hb a ha)).trans hc
    have h₂ := traceOf_size (l := copies) (N := N)
      (by simpa [copies] using (min_le_right K m).trans hm) fun a ha => by
        rw [(List.mem_replicate.mp ha).2]
        exact hc
    simp only [pair_length]
    omega

private theorem complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : UnsplittableFlowFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 150 * (x.length + 1) ^ 3 ∧ Accept (i, c) := by
  classical
  let N := x.length + 1
  obtain ⟨hE, hT, hn, hc, hd⟩ := input_bounds hx
  obtain ⟨paths, hcap⟩ := hf hw.2.2.1 (fun j => hw.2.2.2.1 _ (List.get_mem _ j))
  choose w hwk hedge hvertices hlen using fun j => code_of_path (paths j)
  let r : Fin i.2.2.2.1.length → Route := fun j => ((i.2.2.2.1.get j).2, w j)
  have budgets (k : Fin i.2.1.length) : ∃ z, Budget i.2.2.2.2 (List.ofFn r) (i.2.1.get k) z ∧
      (bitEncode z).length ≤ 3 * (N * (12 * N + 3)) + 1 := by
    have hk := List.get_mem i.2.1 k
    apply make_budget hT (hc _ hk) (fun j => (hw.2.2.2.2.2.2.1 _ (List.get_mem _ j)).2 _ hk)
    simpa only [hedge, r, key] using! hcap _ hk
  choose z hz hsz using budgets
  refine ⟨(List.ofFn r, List.ofFn z), ?_, hw, ?_, ?_⟩
  · have hr : ∀ a ∈ List.ofFn r,
        (bitEncode a).length ≤ 2 * N + 1 + N * (6 * N + 3) := by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hwsize := length_encode_list_le (3 * N + 1) (w j) fun b hb => by
        obtain ⟨h₁, h₂⟩ := hvertices j b hb
        have := (Nat.size_le_size h₁.le).trans hn
        have := (Nat.size_le_size h₂.le).trans hn
        rw [pair_length, BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
        omega
      rw [pair_length, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (hd _ (List.get_mem _ j))) _) (hwsize.trans (Nat.mul_le_mul ((hlen j).trans hE)
          (by omega)))
    have h₁ := length_encode_list_le _ _ hr
    have h₂ := length_encode_list_le (3 * (N * (12 * N + 3)) + 1) (List.ofFn z) fun a ha => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact hsz k
    rw [List.length_ofFn] at h₁ h₂
    have hr' := h₁.trans (Nat.mul_le_mul_right _ hT)
    have hz' := h₂.trans (Nat.mul_le_mul_right _ hE)
    rw [pair_length]
    dsimp only [N] at hr' hz' ⊢
    nlinarith [Nat.zero_le (x.length ^ 3)]
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨rfl, hwk ⟨j, hj⟩⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hz ⟨j, hj⟩

/-! ### Reject malformed encodings and assemble the verifier -/

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (i, c) := by
  obtain ⟨s, hs, h⟩ := checkAccept
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hl := polyDecodable_list hp
  have hi : PolyDecodable UnsplittableFlowInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hp))
      (polyDecodable_prod hn (polyDecodable_prod hl hn)))
  have hc : PolyDecodable Certificate := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn hl)) (polyDecodable_list (polyDecodable_prod hl hl))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine ⟨fun q => (bitDecode (α := UnsplittableFlowInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && s (delimit q.1 ++ q.2), ?_, fun x w => ?_⟩
  · refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hs)) ?_
    rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · cases hx : bitDecode (α := UnsplittableFlowInstance) x with
    | none => simp [hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [hw]
      | some c => simp [hx, hw, h _ _ (pack_decode hx hw)]

/-- **UNSPLITTABLE FLOW belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unsplittableFlow_mem_NP :
    unsplittableFlowDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, h⟩ := verifier
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := UnsplittableFlowInstance) x with
  | none => simp [unsplittableFlowDec, hx, h]
  | some i =>
    simp only [unsplittableFlowDec, hx, decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, hc⟩ := complete hx hw hf
      exact ⟨bitEncode c, hl, (h _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨i', c, hi, -, hc⟩ := (h _ _).mp hw
      obtain rfl := Option.some.inj (hi.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow
