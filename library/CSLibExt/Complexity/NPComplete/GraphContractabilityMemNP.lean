/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphContractabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum

/-!
# GRAPH CONTRACTABILITY belongs to NP

The vertex counts are binary. Even writing down all the isolated vertices could therefore
exceed the certificate budget. Instead, list just the non-roots of the contraction forest,
and give a row (vertex, image, depth) for each edge endpoint. A non-root must have a
neighbour of smaller depth with the same image. The roots with rows have distinct images;
the count of non-roots makes the remaining roots and the unused images equinumerous.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row

private def linked (E : Edges) (u v : ℕ) : Prop :=
  ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

private def rowsOk (n m : ℕ) (E : Edges) (L : List ℕ) (R : List Row) : Prop :=
  (∀ v ∈ L, ∃ a ∈ R, a.1 = v) ∧
  ∀ a ∈ R, a.1 < n ∧ a.2.1 < m ∧
    (∀ b ∈ R, (a.1 = b.1 → a.2.1 = b.2.1) ∧
      (a.1 ∉ L → b.1 ∉ L → a.2.1 = b.2.1 → a.1 = b.1)) ∧
    (a.1 ∈ L → ∃ b ∈ R, a.2.1 = b.2.1 ∧ b.2.2 < a.2.2 ∧ linked E a.1 b.1)

private def edgesOk (E F : Edges) (R : List Row) : Prop :=
  (∀ e ∈ E, ∃ a ∈ R, ∃ b ∈ R, a.1 = e.1 ∧ b.1 = e.2 ∧
    (a.2.1 = b.2.1 ∨ linked F a.2.1 b.2.1)) ∧
  ∀ e ∈ F, ∃ a ∈ R, ∃ b ∈ R, a.2.1 = e.1 ∧ b.2.1 = e.2 ∧ linked E a.1 b.1

private def check (i : GraphContractabilityInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.2.1.length = c.1 ∧ i.2.2.1 + c.1 = i.1 ∧
  (c.2.1 ++ [i.1]).Pairwise (· < ·) ∧
  rowsOk i.1 i.2.2.1 i.2.1 c.2.1 c.2.2 ∧ edgesOk i.2.1 i.2.2.2 c.2.2

/-! ### Reading fields and quantifying over framed lists

A reader can return any encoding of the indicated field. In particular, natural numbers
in the input need not be canonically encoded. A test need only agree with its specification
on decodable words; we check decodability separately at the top level.
-/

private abbrev Word := List Bool

private def Reads {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests {α : Type} [BitstringEncoding α] (P : α → Prop) : Prop :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

section Readers

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem input (α : Type) [BitstringEncoding α] : Reads (fun a : α => a) :=
  ⟨fun x => x, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) (γ : Type) [BitstringEncoding γ] :
    Reads (fun a : α × γ => f a.1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => e _ _ (decode_pair_fields hx).1⟩

private theorem packed {x y : Word} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    hx, hy, Option.bind_some, Option.map_some]

variable {P Q : α → Prop} {u v w : α → ℕ}

private theorem Tests.conj (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, combine Bool.and hf hg, fun x a hx => ?_⟩
  rw [Bool.and_eq_true, ef x a hx, eg x a hx]

private theorem Tests.disj (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∨ Q a) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, combine Bool.or hf hg, fun x a hx => ?_⟩
  rw [Bool.or_eq_true, ef x a hx, eg x a hx]

private theorem Tests.neg (h : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨f, hf, ef⟩ := h
  refine ⟨_, polyNotB hf, fun x a hx => ?_⟩
  simp [← ef x a hx]

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using h.neg.disj k

private theorem Reads.eq (h : Reads u) (k : Reads v) : Tests (fun a => u a = v a) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyNatEq hf hg, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (ef x a hx), Option.some.inj (eg x a hx)]

private theorem Reads.lt (h : Reads u) (k : Reads v) : Tests (fun a => u a < v a) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyNatLt hf hg, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (ef x a hx), Option.some.inj (eg x a hx)]

private theorem Reads.add (h : Reads u) (k : Reads v) (l : Reads w) :
    Tests (fun a => u a + v a = w a) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  obtain ⟨r, hr, er⟩ := l
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hf hg hr, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (ef x a hx), Option.some.inj (eg x a hx),
    Option.some.inj (er x a hx)]

private theorem Reads.count {l : α → List ℕ} (h : Reads l) (k : Reads v) :
    Tests (fun a => (l a).length = v a) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyFrameCountEq hg hf, fun x a hx => ?_⟩
  rw [frameCountEq_decode (ef x a hx), decide_eq_true_eq, Option.some.inj (eg x a hx)]

private theorem Reads.all {l : α → List β} (h : Reads l) {P : α × β → Prop} (k : Tests P) :
    Tests (fun a => ∀ b ∈ l a, P (a, b)) := by
  classical
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  let p := fun c y => g (delimit c ++ y)
  have hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hg
  refine ⟨_, polyAllF hp (c := fun x => x) ⟨Turing.idComputableInPolyTime bitEncode⟩ hf,
    fun x a hx => ?_⟩
  rw [allF_decode (Q := fun b => decide (P (a, b))) (ef x a hx) fun y b hy =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact eg _ _ (packed hx hy))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem Reads.ex {l : α → List β} (h : Reads l) {P : α × β → Prop} (k : Tests P) :
    Tests (fun a => ∃ b ∈ l a, P (a, b)) := by
  classical
  simpa only [not_forall, Classical.not_not, exists_prop] using (h.all k.neg).neg

private theorem Reads.mem {l : α → List ℕ} (h : Reads u) (k : Reads l) :
    Tests (fun a => u a ∈ l a) := by
  simpa using k.ex ((input (α × ℕ)).snd.eq (h.up ℕ))

private theorem Reads.link {l : α → Edges} (h : Reads l) (k : Reads u) (j : Reads v) :
    Tests (fun a => linked (l a) (u a) (v a)) := by
  have e := (input (α × ℕ × ℕ)).snd
  exact h.ex (((e.fst.eq (k.up _)).conj (e.snd.eq (j.up _))).disj
    ((e.fst.eq (j.up _)).conj (e.snd.eq (k.up _))))

private theorem Reads.sorted {l : α → List ℕ} (h : Reads l) (k : Reads u) :
    Tests (fun a => (l a ++ [u a]).Pairwise (· < ·)) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  let lt := fun (_ x y : Word) => decide (decodeNat x < decodeNat y)
  have hp : IsPolyTime fun s => lt (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hs := polyAll2 hp (polyConst []) hf
    (StreamScan.polyAppend (hf.comp polyAfterFrame) (hg.comp StreamScan.polyDelimit))
  refine ⟨_, combine Bool.or (hf.comp polyIsEmpty) hs, fun x a hx => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (ef x a hx)
  have he : bs.map decodeNat = l a := by
    have hr := List.mapM_eq_some_iff_forall₂.mp hm
    clear hm hb
    generalize l a = ns at hr ⊢
    induction hr with
    | nil => rfl
    | cons h _ ih => exact congrArg₂ List.cons (Option.some.inj h) ih
  dsimp only [Function.comp_apply]
  rw [← he, ← Option.some.inj (eg x a hx), blocks_decode_sound hb]
  cases bs with
  | nil => simp
  | cons b bs =>
    have hn : delimit b ≠ [] := by
      intro h
      have := length_delimit b
      rw [h, List.length_nil] at this
      omega
    rw [← List.isChain_iff_pairwise, ← List.map_singleton (f := decodeNat),
      ← List.map_append, List.isChain_map, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    have htail : afterFrame (((b :: bs).map delimit).flatten) ++ delimit (g x) =
        ((bs ++ [g x]).map delimit).flatten := by simp
    simp only [htail, all2, undelimitBlocks_flatten_delimit, lt, Bool.or_eq_true,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    simp [hn]

-- A graph is well formed iff the colouring verifier accepts the identity colouring.
private theorem Reads.graph {l : α → Edges} (h : Reads u) (k : Reads l) :
    Tests (fun a => GraphColoring.WellFormed (u a, l a, u a)) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  have hp := (StreamScan.polyPair (polyPack hf (polyPack hg hf)) hg).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  refine ⟨_, hp, fun x a hx => ?_⟩
  have ht := ef x a hx
  have hl := eg x a hx
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, packed ht (packed hl ht), hl]
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun hw => ?_⟩
  have hr := GraphColoring.Verification.recs_map (l a) id
  rw [List.map_id] at hr
  obtain ⟨hnd, hedge⟩ := hw
  simp only [GraphColoring.Verification.ok, hr, id_eq, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, List.all_eq_true, List.forall_mem_map,
    GraphColoring.Verification.single_iff, GraphColoring.Verification.allPairs_iff,
    List.pairwise_map, true_and]
  refine ⟨⟨Classical.em _, fun e he => ?_⟩, hnd.imp_of_mem fun {e d} he hd hne => ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hedge e he
    exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · rw [GraphColoring.Verification.pairOk_iff]
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hedge d hd).2.2.2
      (by rw [show (d.2, d.1) = e from Prod.ext h.1.symm h.2.symm]; exact he), id, id, id, id⟩

end Readers

private abbrev Context := GraphContractabilityInstance × Cert

private theorem testRows : Tests (fun q : Context =>
    rowsOk q.1.1 q.1.2.2.1 q.1.2.1 q.2.2.1 q.2.2.2) := by
  have i := (input Context).fst
  have L := (input Context).snd.snd.fst
  have R := (input Context).snd.snd.snd
  have a := (input (Context × Row)).snd
  have b := (input ((Context × Row) × Row)).snd
  have t := a.up Row
  have y := (input ((Context × ℕ) × Row)).snd
  have v := (input (Context × ℕ)).snd
  have cover := L.all ((R.up ℕ).ex (y.fst.eq (v.up Row)))
  have func := (t.fst.eq b.fst).imp (t.snd.fst.eq b.snd.fst)
  have root := (t.fst.mem ((L.up Row).up Row)).neg.imp
    ((b.fst.mem ((L.up Row).up Row)).neg.imp ((t.snd.fst.eq b.snd.fst).imp (t.fst.eq b.fst)))
  have par := (a.fst.mem (L.up Row)).imp ((R.up Row).ex ((t.snd.fst.eq b.snd.fst).conj
    ((b.snd.snd.lt t.snd.snd).conj (((i.snd.fst.up Row).up Row).link t.fst b.fst))))
  exact cover.conj (R.all ((a.fst.lt (i.fst.up Row)).conj
    ((a.snd.fst.lt (i.snd.snd.fst.up Row)).conj (((R.up Row).all (func.conj root)).conj par))))

private theorem testEdges : Tests (fun q : Context => edgesOk q.1.2.1 q.1.2.2.2 q.2.2.2) := by
  have E := (input Context).fst.snd.fst
  have F := (input Context).fst.snd.snd.snd
  have R := (input Context).snd.snd.snd.up (ℕ × ℕ)
  have e := ((input (Context × ℕ × ℕ)).snd.up Row).up Row
  have a := (input ((Context × ℕ × ℕ) × Row)).snd.up Row
  have b := (input (((Context × ℕ × ℕ) × Row) × Row)).snd
  have hF := (((F.up (ℕ × ℕ)).up Row).up Row).link a.snd.fst b.snd.fst
  have hE := (((E.up (ℕ × ℕ)).up Row).up Row).link a.fst b.fst
  exact (E.all (R.ex ((R.up Row).ex ((a.fst.eq e.fst).conj
    ((b.fst.eq e.snd).conj ((a.snd.fst.eq b.snd.fst).disj hF)))))).conj
    (F.all (R.ex ((R.up Row).ex ((a.snd.fst.eq e.fst).conj ((b.snd.fst.eq e.snd).conj hE)))))

private theorem testCheck : Tests (fun q : Context => check q.1 q.2) := by
  have i := (input Context).fst
  have c := (input Context).snd
  have hG := i.fst.graph i.snd.fst
  have hH := i.snd.snd.fst.graph i.snd.snd.snd
  have wf : Tests (fun q : Context => WellFormed q.1) := by
    simpa only [GraphColoring.WellFormed, WellFormed, and_assoc] using hG.conj hH
  exact wf.conj ((c.snd.fst.count c.fst).conj ((i.snd.snd.fst.add c.fst i.fst).conj
    ((c.snd.fst.sorted i.fst).conj (testRows.conj testEdges))))

private theorem verifier : ∃ V : Word × Word → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨g, hg, eg⟩ := testCheck
  have hn := polyDecodable_nat
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable GraphContractabilityInstance :=
    polyDecodable_prod hn (polyDecodable_prod he (polyDecodable_prod hn he))
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hp := combine Bool.and (combine Bool.and (hi _ hX) (hc _ hW)) ((polyPack hX hW).comp hg)
  refine ⟨fun q => (bitDecode (α := GraphContractabilityInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2), polyFromRaw hp ?_, ?_⟩
  · rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    cases hx : bitDecode (α := GraphContractabilityInstance) x with
    | none => simp [hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [hw]
      | some c => simpa [hx, hw] using eg _ _ (packed hx hw)

/-! ### Soundness -/

open Cslib.Complexity.Karp (edgeGraph)

private abbrev Roots (n : ℕ) (L : List ℕ) := {v : Fin n // v.val ∉ L}

variable {n m : ℕ} {E F : Edges} {L : List ℕ} {R : List Row}

private theorem root_count (hs : (L ++ [n]).Pairwise (· < ·)) :
    Fintype.card (Roots n L) + L.length = n := by
  obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp hs
  let e : {v : Fin n // v.val ∈ L} ≃ ↥L.toFinset :=
    { toFun := fun v => ⟨v.1.val, List.mem_toFinset.mpr v.2⟩
      invFun := fun v =>
        ⟨⟨v, hb _ (List.mem_toFinset.mp v.2) n (by simp)⟩, List.mem_toFinset.mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, List.toFinset_card_of_nodup (hp.imp ne_of_lt)] at hc
  have hle := Fintype.card_subtype_le (fun v : Fin n => v.val ∈ L)
  unfold Roots
  rw [Fintype.card_subtype_compl (fun v : Fin n => v.val ∈ L), ← hc, Nat.sub_add_cancel hle,
    Fintype.card_fin]

-- Extend the partial injection on the roots. This also works when the target is empty:
-- a non-root would still need a row with a valid image.
private theorem extendRows (hr : rowsOk n m E L R) (hc : Fintype.card (Roots n L) = m) :
    ∃ f : Fin n → Fin m, Function.Bijective (fun v : Roots n L => f v.1) ∧
      ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1 := by
  classical
  let known := fun v : ℕ => ∃ a ∈ R, a.1 = v
  let label := fun v => if h : known v then h.choose.2.1 else 0
  have read : ∀ a ∈ R, label a.1 = a.2.1 := by
    intro a ha
    have h : known a.1 := ⟨a, ha, rfl⟩
    rw [show label a.1 = h.choose.2.1 by simp [label, h]]
    exact ((hr.2 _ h.choose_spec.1).2.2.1 a ha).1 h.choose_spec.2
  have bound : ∀ v, known v → label v < m := by
    rintro _ ⟨a, ha, rfl⟩
    rw [read a ha]
    exact (hr.2 a ha).2.1
  let S : Set (Roots n L) := {v | known v.1.val}
  let p := fun v : Roots n L => label v.1.val
  have maps : Set.MapsTo p S (Finset.range m) := fun v hv => Finset.mem_range.mpr (bound _ hv)
  have inj : Set.InjOn p S := by
    intro v hv w hw h
    obtain ⟨a, ha, ea⟩ := hv
    obtain ⟨b, hb, eb⟩ := hw
    change label v.1.val = label w.1.val at h
    rw [← ea, ← eb, read a ha, read b hb] at h
    refine Subtype.ext (Fin.ext ?_)
    rw [← ea, ← eb]
    exact ((hr.2 a ha).2.2.1 b hb).2 (ea.symm ▸ v.2) (eb.symm ▸ w.2) h
  obtain ⟨g, hg⟩ := maps.exists_equiv_extend_of_card_eq (by simpa using hc) inj
  let f : Fin n → Fin m := fun v => if h : v.val ∈ L then ⟨label v, bound v (hr.1 v h)⟩
    else ⟨(g ⟨v, h⟩).1, Finset.mem_range.mp (g ⟨v, h⟩).2⟩
  have root (v : Roots n L) : (f v.1).val = (g v).1 := by simp [f, v.2]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro v w h
    exact g.injective (Subtype.ext ((root v).symm.trans ((congrArg Fin.val h).trans (root w))))
  · intro x
    obtain ⟨v, hv⟩ := g.surjective ⟨x.val, Finset.mem_range.mpr x.isLt⟩
    exact ⟨v, Fin.ext ((root v).trans (congrArg Subtype.val hv))⟩
  · intro a ha v hv
    rw [← read a ha, ← hv]
    by_cases h : v.val ∈ L
    · simp [f, h]
    · exact (root ⟨v, h⟩).trans (hg _ ⟨a, ha, hv.symm⟩)

private theorem adj_linked (hw : GraphColoring.WellFormed (n, E, n)) (u v : Fin n) :
    (edgeGraph n E).Adj u v ↔ linked E u v := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)) ↔ _
  constructor
  · rintro ⟨-, h | h⟩
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, he, h⟩
    have hne : a ≠ b := (hw.2 _ he).2.2.1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    · exact ⟨fun h => hne (congrArg Fin.val h.symm), Or.inr he⟩

private theorem connectedRows (hw : GraphColoring.WellFormed (n, E, n))
    (hr : rowsOk n m E L R) {f : Fin n → Fin m}
    (hb : Function.Bijective (fun v : Roots n L => f v.1))
    (hf : ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1) (x : Fin m) :
    ((edgeGraph n E).induce {v | f v = x}).Connected := by
  obtain ⟨r, hrx⟩ := hb.2 x
  let V := {v : Fin n // f v = x}
  let G := (edgeGraph n E).induce {v | f v = x}
  let s : V := ⟨r.1, hrx⟩
  have base (v : V) (h : v.1.val ∉ L) : v = s :=
    Subtype.ext (congrArg (fun z : Roots n L => z.1)
      (hb.1 (a₁ := ⟨v.1, h⟩) (a₂ := r) (v.2.trans hrx.symm)))
  have step : ∀ d, ∀ a ∈ R, a.2.2 = d → ∀ v : V, v.1.val = a.1 → G.Reachable v s := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a ha hd v hv
      by_cases h : a.1 ∈ L
      · obtain ⟨b, hb, he, hl, hadj⟩ := (hr.2 a ha).2.2.2 h
        let w : Fin n := ⟨b.1, (hr.2 b hb).1⟩
        have hwx : f w = x := (Fin.ext ((hf b hb w rfl).trans
          (he.symm.trans (hf a ha v.1 hv).symm))).trans v.2
        have edge : G.Adj v ⟨w, hwx⟩ := (adj_linked hw v.1 w).mpr (hv.symm ▸ hadj)
        exact edge.reachable.trans (ih _ (hd ▸ hl) b hb rfl ⟨w, hwx⟩ rfl)
      · rw [base v (hv.symm ▸ h)]
  have reach (v : V) : G.Reachable v s := by
    by_cases h : v.1.val ∈ L
    · obtain ⟨a, ha, he⟩ := hr.1 _ h
      exact step _ a ha rfl v he.symm
    · rw [base v h]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨s, fun v => (reach v).symm⟩

private theorem imageRows (hw : GraphColoring.WellFormed (n, E, n))
    (ht : GraphColoring.WellFormed (m, F, m)) (hr : rowsOk n m E L R) (he : edgesOk E F R)
    {f : Fin n → Fin m} (hf : ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1) :
    (edgeGraph n E).map f = edgeGraph m F := by
  have forward (u v : Fin n) (h : (u.val, v.val) ∈ E) (hne : f u ≠ f v) :
      (edgeGraph m F).Adj (f u) (f v) := by
    obtain ⟨a, ha, b, hb, ea, eb, h⟩ := he.1 _ h
    rw [adj_linked ht, hf a ha u ea.symm, hf b hb v eb.symm]
    exact h.resolve_left fun e => hne (Fin.ext ((hf a ha u ea.symm).trans
      (e.trans (hf b hb v eb.symm).symm)))
  have backward (x y : Fin m) (h : (x.val, y.val) ∈ F) (hne : x ≠ y) :
      ((edgeGraph n E).map f).Adj x y := by
    obtain ⟨a, ha, b, hb, ea, eb, h⟩ := he.2 _ h
    let u : Fin n := ⟨a.1, (hr.2 a ha).1⟩
    let v : Fin n := ⟨b.1, (hr.2 b hb).1⟩
    exact ⟨hne, u, v, (adj_linked hw u v).mpr h, Fin.ext ((hf a ha u rfl).trans ea),
      Fin.ext ((hf b hb v rfl).trans eb)⟩
  ext x y
  constructor
  · rintro ⟨hne, u, v, hadj, rfl, rfl⟩
    exact hadj.2.elim (fun h => forward u v h hne) (fun h => (forward v u h hne.symm).symm)
  · intro h
    exact h.2.elim (fun e => backward x y e h.ne) (fun e => (backward y x e h.ne.symm).symm)

private theorem sound {i : GraphContractabilityInstance} {c : Cert} (h : check i c) :
    WellFormed i ∧ GraphContractabilityFeasible i := by
  obtain ⟨n, E, m, F⟩ := i
  obtain ⟨k, L, R⟩ := c
  obtain ⟨hw, hl, hm, hs, hr, he⟩ := h
  have hc := root_count hs
  dsimp only at hc hl hm
  obtain ⟨f, hb, hf⟩ := extendRows hr (by dsimp only; omega)
  exact ⟨hw, f, connectedRows ⟨hw.1, hw.2.1⟩ hr hb hf,
    imageRows ⟨hw.1, hw.2.1⟩ hw.2.2 hr he hf⟩

/-! ### Completeness -/

-- Choose a root in each fibre and use distances inside that fibre for depths.
private theorem depths {f : Fin n → Fin m}
    (hc : ∀ x, ((edgeGraph n E).induce {v | f v = x}).Connected) :
    ∃ (r : Fin m → Fin n) (d : Fin n → ℕ), (∀ x, f (r x) = x) ∧ (∀ v, d v < n) ∧
      ∀ v, v ≠ r (f v) → ∃ w, (edgeGraph n E).Adj v w ∧ f v = f w ∧ d w < d v := by
  classical
  let V := fun x => {v : Fin n // f v = x}
  let G := fun x => (edgeGraph n E).induce {v | f v = x}
  let s : ∀ x, V x := fun x => (hc x).nonempty.some
  let d := fun v => (G (f v)).dist (s (f v)) ⟨v, rfl⟩
  have hd (x) (w : V x) : d w.1 = (G x).dist (s x) w := by
    obtain ⟨w, rfl⟩ := w
    rfl
  refine ⟨fun x => (s x).1, d, fun x => (s x).2, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨p, hp, he⟩ := (hc (f v)).exists_path_of_dist (s (f v)) ⟨v, rfl⟩
    have h := hp.length_lt
    rw [he] at h
    exact lt_of_lt_of_le h ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
  · have h : (⟨v, rfl⟩ : V (f v)) ≠ s (f v) := fun he => hv (congrArg Subtype.val he)
    obtain ⟨w, hadj, he⟩ := SimpleGraph.exists_parent (hc (f v)) h
    exact ⟨w.1, hadj, w.2.symm, (hd _ w).trans_lt (Nat.lt_of_succ_le he.le)⟩

private theorem endpoint_bound (S : Finset (Fin n))
    (hs : ∀ v ∈ S, ∃ w, (edgeGraph n E).Adj v w) : S.card ≤ 2 * E.length := by
  have sub : S.image Fin.val ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, h⟩ := hs v hv
    rw [List.mem_toFinset, List.mem_append]
    exact h.2.elim (fun e => Or.inl (List.mem_map.mpr ⟨_, e, rfl⟩))
      (fun e => Or.inr (List.mem_map.mpr ⟨_, e, rfl⟩))
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Fin.val_injective, List.length_append,
    List.length_map, List.length_map, ← two_mul] at h
  exact h

private theorem recordEdges (hw : GraphColoring.WellFormed (n, E, n))
    (ht : GraphColoring.WellFormed (m, F, m)) {f : Fin n → Fin m}
    (he : (edgeGraph n E).map f = edgeGraph m F) (d : Fin n → ℕ)
    (hR : ∀ u v, (edgeGraph n E).Adj u v → (u.val, (f u).val, d u) ∈ R) :
    edgesOk E F R := by
  constructor
  · intro e h
    let u : Fin n := ⟨e.1, (hw.2 e h).1⟩
    let v : Fin n := ⟨e.2, (hw.2 e h).2.1⟩
    have hadj : (edgeGraph n E).Adj u v := (adj_linked hw u v).mpr ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨_, hR u v hadj, _, hR v u hadj.symm, rfl, rfl, ?_⟩
    by_cases hne : f u = f v
    · exact Or.inl (congrArg Fin.val hne)
    · refine Or.inr ((adj_linked ht (f u) (f v)).mp ?_)
      rw [← he]
      exact SimpleGraph.map_adj_apply' hadj hne
  · intro e h
    let x : Fin m := ⟨e.1, (ht.2 e h).1⟩
    let y : Fin m := ⟨e.2, (ht.2 e h).2.1⟩
    have hxy := (adj_linked ht x y).mpr ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
    rw [← he, SimpleGraph.map_adj'] at hxy
    obtain ⟨-, u, v, hadj, hu, hv⟩ := hxy
    exact ⟨_, hR u v hadj, _, hR v u hadj.symm, congrArg Fin.val hu, congrArg Fin.val hv,
      (adj_linked hw u v).mp hadj⟩

private theorem complete (hw : WellFormed (n, E, m, F))
    (h : GraphContractabilityFeasible (n, E, m, F)) :
    ∃ L R, check (n, E, m, F) (L.length, L, R) ∧ L.length ≤ 2 * E.length ∧
      R.length ≤ 2 * E.length ∧ ∀ a ∈ R, a.2.2 < n := by
  classical
  obtain ⟨f, hc, he⟩ := h
  change Fin n → Fin m at f
  obtain ⟨r, d, hfr, hd, parent⟩ := depths (E := E) (f := f) hc
  let S := Finset.univ.filter fun v => ∃ w, (edgeGraph n E).Adj v w
  have hs (v) : v ∈ S ↔ ∃ w, (edgeGraph n E).Adj v w := by simp [S]
  have hsize := endpoint_bound S (fun v hv => (hs v).mp hv)
  let T := S.filter fun v => v ≠ r (f v)
  let L := (T.image Fin.val).sort
  have memL (v : Fin n) : v.val ∈ L ↔ v ≠ r (f v) := by
    simp only [L, Finset.mem_sort, Finset.mem_image, Fin.val_inj, exists_eq_right, T,
      Finset.mem_filter]
    exact and_iff_right_of_imp fun h => (hs v).mpr (by
      obtain ⟨w, hw, -⟩ := parent v h
      exact ⟨w, hw⟩)
  have listed (x) (hx : x ∈ L) : ∃ v ∈ S, v.val = x := by
    rw [show L = (T.image Fin.val).sort from rfl, Finset.mem_sort] at hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨v, (Finset.mem_filter.mp hv).1, rfl⟩
  have hsort : (L ++ [n]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨(T.image Fin.val).sortedLT_sort.pairwise,
      List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    obtain ⟨v, -, rfl⟩ := listed x hx
    rw [List.mem_singleton.mp hy]
    exact v.isLt
  let e : Roots n L ≃ Fin m :=
    { toFun := fun v => f v.1
      invFun := fun x => ⟨r x, fun h => (memL _).mp h (by rw [hfr])⟩
      left_inv := fun v => Subtype.ext (not_ne_iff.mp (mt (memL _).mpr v.2)).symm
      right_inv := hfr }
  have hcount := root_count hsort
  rw [Fintype.card_congr e, Fintype.card_fin] at hcount
  let row := fun v : Fin n => (v.val, (f v).val, d v)
  let R := S.toList.map row
  have memR (v) (hv : v ∈ S) : row v ∈ R := List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
  have repr (a) (ha : a ∈ R) : ∃ v, row v = a := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, rfl⟩
  have hg : GraphColoring.WellFormed (n, E, n) := ⟨hw.1, hw.2.1⟩
  have hedges := recordEdges hg (F := F) hw.2.2 (f := f) he d (R := R)
    (fun u v huv => memR u ((hs u).mpr ⟨v, huv⟩))
  refine ⟨L, R, ⟨hw, rfl, hcount, hsort, ⟨?_, ?_⟩, hedges⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := listed x hx
    exact ⟨_, memR v hv, rfl⟩
  · intro a ha
    obtain ⟨v, rfl⟩ := repr a ha
    refine ⟨v.isLt, (f v).isLt, ?_, ?_⟩
    · intro b hb
      obtain ⟨w, rfl⟩ := repr b hb
      dsimp only [row]
      refine ⟨fun h => congrArg (fun u => (f u).val) (Fin.ext h), fun hv hw h => ?_⟩
      have ev : v = r (f v) := not_ne_iff.mp (mt (memL v).mpr hv)
      have ew : w = r (f w) := not_ne_iff.mp (mt (memL w).mpr hw)
      exact congrArg Fin.val (ev.trans ((congrArg r (Fin.ext h)).trans ew.symm))
    · intro hv
      obtain ⟨w, hw, hfw, hlt⟩ := parent v ((memL v).mp hv)
      exact ⟨_, memR w ((hs w).mpr ⟨v, hw.symm⟩), congrArg Fin.val hfw, hlt,
        (adj_linked hg v w).mp hw⟩
  · rw [Finset.length_sort]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hsize)
  · simpa [R] using hsize
  · intro a ha
    obtain ⟨v, rfl⟩ := repr a ha
    exact hd v

/-! ### Certificate size and NP membership -/

private theorem short {x : Word} (hx : bitDecode x = some (n, E, m, F))
    (hc : check (n, E, m, F) (L.length, L, R)) (hl : L.length ≤ 2 * E.length)
    (hr : R.length ≤ 2 * E.length) (hd : ∀ a ∈ R, a.2.2 < n) :
    (bitEncode (L.length, L, R)).length ≤ 50 * (x.length + 1) ^ 2 := by
  have hs : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← Option.some.inj hp, List.length_append, length_delimit]
    have := MaximumWeightConnectedSubgraph.size_decodeNat_le p
    omega
  have he := decoded_middle_list_length_le hx
  have hm : m + L.length = n := hc.2.2.1
  have hb (v : ℕ) (hv : v ≤ n) : v.size ≤ x.length + 1 := (Nat.size_le_size hv).trans hs
  have hk := hb L.length (by omega)
  have el := list_nat_encode_length_le L (x.length + 1) fun v hv =>
    hb v ((List.pairwise_append.mp hc.2.2.2.1).2.2 v hv n (by simp)).le
  have er : (bitEncode R).length ≤ R.length * (2 * (5 * (x.length + 1) + 2) + 1) := by
    refine MaximumWeightConnectedSubgraph.length_encode_list_le _ R fun a ha => ?_
    have hv : a.1 < n := (hc.2.2.2.2.1.2 a ha).1
    have hw : a.2.1 < m := (hc.2.2.2.2.1.2 a ha).2.1
    have h₁ := hb a.1 hv.le
    have h₂ := hb a.2.1 (by omega)
    have h₃ := hb a.2.2 (hd a ha).le
    change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++ bitEncode a.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have el' := el.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 he)))
  have er' := er.trans (Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_left 2 he)))
  change (delimit (bitEncode L.length) ++ (delimit (bitEncode L) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **GRAPH CONTRACTABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphContractability_mem_NP :
    graphContractabilityDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := GraphContractabilityInstance) x with
  | none => simp [graphContractabilityDec, hx, hv]
  | some i =>
    obtain ⟨n, E, m, F⟩ := i
    simp only [graphContractabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, R, hc, hl, hr, hd⟩ := complete hw hf
      exact ⟨bitEncode (L.length, L, R), by simpa using short hx hc hl hr hd,
        (hv _ _).mpr ⟨_, _, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i, c, hi, -, hc⟩ := (hv x w).mp h
      rw [hx] at hi
      exact Option.some.inj hi ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
