/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CompetitiveLocationMedianoidDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# DISCRETE (r|X_p)-MEDIANOID belongs to NP

The certificate lists the new facilities and some captured customers. Each listed customer
has a distance label: either it is a new facility or a step to another listed customer pays
exactly the drop in the label. Positivity forces termination. A second table, zero at existing
facilities and increasing by at most the edge length across each edge, bounds *all* walks to
an existing facility from below. A strict gap between the two labels certifies capture.

For completeness use shortest walks and cap distances at a common bound larger than the
length of any simple path. This handles components with no existing facility. Auxiliary sums
allow numerical checks using only binary addition relations and comparisons.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (frames_of_decode polyNatAdd size_decodeNat_le
  length_encode_list_le)

private abbrev Bits := List Bool

/-! ### Polynomial-time checks on decoded data

The raw functions need only agree with the indicated maps on successful decodes. In particular
we do not assume that a decoded number was canonically encoded.
-/

section Checks

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (p : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ p a)

private theorem pack_ok {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hx, hy]

private theorem selfRead : Reads (fun x : A => x) :=
  ⟨fun s => s, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a hs => (decode_pair_fields (e s a hs)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a hs => (decode_pair_fields (e s a hs)).2⟩

private theorem Reads.pair {f : A → B} {g : A → C} (h : Reads f) (k : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyPack hu hv, fun s a hs => pack_ok (e s a hs) (d s a hs)⟩

private theorem Reads.cons {f : A → B} {l : A → List B} (h : Reads f) (k : Reads l) :
    Reads fun a => f a :: l a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  refine ⟨_, polyPack hu hv, fun s a hs => ?_⟩
  simp [decode_list_delimit, e s a hs, d s a hs]

private theorem frames_decode {ps : List Bits} {l : List A}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) ps l) :
    bitDecode (ps.map delimit).flatten = some l := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [decode_list_delimit, h, ih]

private theorem Reads.snoc {l : A → List B} {f : A → B} (h : Reads l) (k : Reads f) :
    Reads fun a => l a ++ [f a] := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  refine ⟨_, StreamScan.polyAppend hu (hv.comp StreamScan.polyDelimit), fun s a hs => ?_⟩
  obtain ⟨ps, hp, hps⟩ := frames_of_decode (e s a hs)
  have hh := frames_decode (List.rel_append hps (.cons (d s a hs) .nil))
  simpa [hp, Function.comp_def] using hh

private theorem Reads.get {l : A → List ℕ} {j : A → ℕ} (h : Reads l) (k : Reads j) :
    Reads fun a => (l a).getD (j a) 0 := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst []), fun s a hs => ?_⟩
  have he : decodeNat (v s) = j a := Option.some.inj (d s a hs)
  dsimp only
  rw [← he, frameLt_decode (e s a hs)]
  by_cases hj : decodeNat (v s) < (l a).length
  · simp only [decide_eq_true hj, ite_true, List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (e s a hs) hj
  · simp only [decide_eq_false hj, Bool.false_eq_true, ite_false,
      List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem Tests.both {p q : A → Prop} (h : Tests p) (k : Tests q) :
    Tests fun a => p a ∧ q a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, combine Bool.and hu hv, fun s a hs => by rw [Bool.and_eq_true, e s a hs, d s a hs]⟩

private theorem Tests.either {p q : A → Prop} (h : Tests p) (k : Tests q) :
    Tests fun a => p a ∨ q a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, combine Bool.or hu hv, fun s a hs => by rw [Bool.or_eq_true, e s a hs, d s a hs]⟩

private theorem Tests.neg {p : A → Prop} (h : Tests p) : Tests fun a => ¬ p a := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨_, polyNotB hu, fun s a hs => by simp [← e s a hs]⟩

private theorem Tests.iff {p q : A → Prop} (h : Tests p) (k : ∀ a, p a ↔ q a) : Tests q := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨u, hu, fun s a hs => (e s a hs).trans (k a)⟩

private theorem Reads.eq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyNatEq hu hv, fun s a hs => by
    rw [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs)]⟩

private theorem Reads.lt {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyNatLt hu hv, fun s a hs => by
    rw [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs)]⟩

private theorem Reads.le {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a ≤ g a := (k.lt h).neg.iff fun _ => not_lt

private theorem Reads.addEq {f g r : A → ℕ} (h : Reads f) (k : Reads g) (m : Reads r) :
    Tests fun a => f a + g a = r a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  obtain ⟨w, hw, c⟩ := m
  exact ⟨_, polyNatAdd hu hv hw, fun s a hs => by
    rw [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs),
      Option.some.inj (c s a hs)]⟩

private theorem Reads.count {l : A → List B} {n : A → ℕ} (h : Reads l) (k : Reads n) :
    Tests fun a => (l a).length = n a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyFrameCountEq hv hu, fun s a hs => by
    rw [frameCountEq_decode (e s a hs), decide_eq_true_iff, Option.some.inj (d s a hs)]⟩

private theorem Reads.all {l : A → List B} {p : A → B → Prop} (h : Reads l)
    (k : Tests fun q : A × B => p q.1 q.2) : Tests fun a => ∀ b ∈ l a, p a b := by
  classical
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  let P := fun (s t : Bits) => v (delimit s ++ t)
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := P) ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hu,
    fun s a hs => ?_⟩
  rw [allF_decode (e s a hs) (Q := fun b => decide (p a b)) fun t b ht =>
    Bool.eq_iff_iff.mpr ((d _ _ (pack_ok hs ht)).trans decide_eq_true_iff.symm)]
  simp

private theorem Reads.any {l : A → List B} {p : A → B → Prop} (h : Reads l)
    (k : Tests fun q : A × B => p q.1 q.2) : Tests fun a => ∃ b ∈ l a, p a b := by
  exact (h.all (p := fun a b => ¬ p a b) k.neg).neg.iff fun _ => by simp

private theorem Reads.zip {l : A → List B} {r : A → List C} {p : A → B → C → Prop}
    (h : Reads l) (k : Reads r) (m : Tests fun q : A × B × C => p q.1 q.2.1 q.2.2) :
    Tests fun a => List.Forall₂ (p a) (l a) (r a) := by
  classical
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  obtain ⟨w, hw, c⟩ := m
  let P := fun (s t z : Bits) => w (delimit s ++ (delimit t ++ z))
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp := polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame))
  refine ⟨_, polyAll2 (P := P) (hp.comp hw) hi hu hv, fun s a hs => ?_⟩
  rw [all2_decode (e s a hs) (d s a hs) (Q := fun b z => decide (p a b z)) fun t z b y ht hz =>
    Bool.eq_iff_iff.mpr ((c _ _ (pack_ok hs (pack_ok ht hz))).trans decide_eq_true_iff.symm)]
  simp [List.forall₂_iff_zip, Prod.forall]

-- Carry one Boolean through the suffixes of the input. Each pass checks the current head
-- against all later entries and consumes its frame. This compares *decoded* endpoints, not
-- their possibly noncanonical representations.
private def suffixStep (u : Bits → Bool) (s : Bits) : Bits :=
  (s.headD false && allF (fun x y => u (delimit x ++ y)) (firstFrame s.tail)
    (afterFrame s.tail)) :: afterFrame s.tail

private theorem suffixRun {R : B → B → Prop} {u : Bits → Bool}
    (e : ∀ s (q : B × B), bitDecode s = some q → (u s = true ↔ R q.1 q.2))
    {ps : List Bits} {l : List B} (h : List.Forall₂ (fun b a => bitDecode b = some a) ps l)
    (k : ℕ) (hk : l.length ≤ k) (v : Bool) :
    (((suffixStep u)^[k] (v :: (ps.map delimit).flatten)).headD false = true ↔
      v = true ∧ l.Pairwise R) := by
  classical
  induction h generalizing k v with
  | nil =>
    have hfix : suffixStep u [v] = [v] := by cases v <;> rfl
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_fixed hfix]
    simp
  | @cons x a xs as hx h ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      simp only [List.map_cons, List.flatten_cons, suffixStep, List.headD_cons, List.tail_cons,
        firstFrame_delimit, afterFrame_delimit]
      rw [ih k (by simpa using hk), allF_decode (frames_decode h)
        (Q := fun b => decide (R a b)) fun t b ht =>
          Bool.eq_iff_iff.mpr ((e _ _ (pack_ok hx ht)).trans decide_eq_true_iff.symm)]
      simp [List.pairwise_cons, and_assoc]

private theorem Reads.pairwise {l : A → List B} {R : B → B → Prop} (h : Reads l)
    (k : Tests fun q : B × B => R q.1 q.2) : Tests fun a => (l a).Pairwise R := by
  obtain ⟨w, hw, d⟩ := h
  obtain ⟨u, hu, e⟩ := k
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ha := polyTail.comp polyAfterFrame
  have hstep : IsPolyTime (suffixStep u) := by
    have hb := combine Bool.and (polyHead hi) (polyAllF (P := fun x y => u (delimit x ++ y))
      ((polyPack polyFirstFrame polyAfterFrame).comp hu) (polyTail.comp polyFirstFrame) ha)
    have hbit := polyIte hb (polyConst [true]) (polyConst [false])
    convert StreamScan.polyAppend hbit ha using 1
    funext s
    simp only [suffixStep, Function.comp_apply]
    split <;> simp_all only [Bool.not_eq_true, List.cons_append, List.nil_append]
  have loop := IsPolyTime.iterate hstep 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s.tail
    simp only [suffixStep, List.length_cons, List.length_tail] at *
    omega
  have start : IsPolyTime (fun s => true :: w s) := StreamScan.polyAppend (polyConst [true]) hw
  refine ⟨_, polyHead (start.comp loop), fun s a hs => ?_⟩
  have len := decoded_list_length_le (d s a hs)
  obtain ⟨ps, he, hf⟩ := frames_of_decode (d s a hs)
  dsimp only [Function.comp_apply]
  rw [he, suffixRun (R := R) e hf _ (by rw [length_bitEncode_bits, List.length_cons, ← he]; omega)]
  simp

end Checks

/-! ### The certificate and its local constraints -/

private abbrev Input := CompetitiveLocationMedianoidInstance
private abbrev Triple := ℕ × ℕ × ℕ

-- Facilities, lower potentials, auxiliary sums, customer records (vertex, distance, running
-- weight), and final weight.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List Triple × ℕ

private def joins (e : Triple) (u v : ℕ) : Prop :=
  (u = e.1 ∧ v = e.2.1) ∨ (u = e.2.1 ∧ v = e.1)

private def slope (D sums : List ℕ) (u v w : ℕ) : Prop :=
  ∃ z ∈ sums, w + D.getD v 0 = z ∧ D.getD u 0 ≤ z

private def potential (i : Input) (D sums : List ℕ) : Prop :=
  (∀ x ∈ i.2.2.2.1, D.getD x 0 = 0) ∧
    ∀ e ∈ i.2.1, slope D sums e.1 e.2.1 e.2.2 ∧ slope D sums e.2.1 e.1 e.2.2

private def customers (i : Input) (Y D : List ℕ) (L : List Triple) : Prop :=
  (L.map Prod.fst).Nodup ∧ ∀ a ∈ L, a.1 < i.1 ∧ a.2.1 < D.getD a.1 0 ∧
    (a.1 ∈ Y ∨ ∃ b ∈ L, ∃ e ∈ i.2.1, joins e a.1 b.1 ∧ e.2.2 + b.2.1 = a.2.1)

private def running (i : Input) (a b : Triple) : Prop :=
  a.2.2 + i.2.2.1.getD b.1 0 = b.2.2

private def check (i : Input) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.Nodup ∧ c.1.length = i.2.2.2.2.1 ∧ (∀ y ∈ c.1, y < i.1) ∧
    potential i c.2.1 c.2.2.1 ∧ customers i c.1 c.2.1 c.2.2.2.1 ∧
    List.Forall₂ (running i) ((0, 0, 0) :: c.2.2.2.1)
      (c.2.2.2.1 ++ [(i.1, 0, c.2.2.2.2)]) ∧ i.2.2.2.2.2 ≤ c.2.2.2.2

private abbrev Query := Input × Cert

private theorem testWellFormed : Tests fun q : Query => WellFormed q.1 := by
  let i := (selfRead (A := Query)).fst
  refine Tests.both (Tests.both ?_ ?_) (Tests.both (i.snd.snd.fst.count i.fst) ?_)
  · simp only [endpoints, List.Nodup, List.pairwise_map, ne_eq, Prod.mk.injEq]
    apply i.snd.fst.pairwise
    have e := selfRead (A := Triple × Triple)
    exact ((e.fst.fst.eq e.snd.fst).both (e.fst.snd.fst.eq e.snd.snd.fst)).neg
  · apply i.snd.fst.all
    have q := selfRead (A := Query × Triple)
    have e := q.snd
    have n := q.fst.fst.fst
    refine (e.fst.lt n).both ((e.snd.fst.lt n).both ((e.fst.eq e.snd.fst).neg.both
      (Tests.both ?_ ((Reads.const 0).lt e.snd.snd))))
    simp only [endpoints, List.mem_map, Prod.mk.injEq]
    apply Tests.neg
    apply q.fst.fst.snd.fst.any
    have t := selfRead (A := (Query × Triple) × Triple)
    exact (t.snd.fst.eq t.fst.snd.snd.fst).both (t.snd.snd.fst.eq t.fst.snd.fst)
  · apply i.snd.snd.snd.fst.all
    have q := selfRead (A := Query × ℕ)
    exact q.snd.lt q.fst.fst.fst

private theorem testSlope {u v : Triple → ℕ} (hu : Reads u) (hv : Reads v) :
    Tests fun q : Query × Triple => slope q.1.2.2.1 q.1.2.2.2.1 (u q.2) (v q.2) q.2.2.2 := by
  have r := selfRead (A := Query × Triple)
  apply r.fst.snd.snd.snd.fst.any
  have t := selfRead (A := (Query × Triple) × ℕ)
  have D := t.fst.fst.snd.snd.fst
  have lift {f : Triple → ℕ} (hf : Reads f) : Reads fun a : (Query × Triple) × ℕ => f a.1.2 := by
    obtain ⟨g, hg, e⟩ := hf
    obtain ⟨z, hz, d⟩ := t.fst.snd
    exact ⟨_, hz.comp hg, fun s a hs => e _ _ (d s a hs)⟩
  exact (t.fst.snd.snd.snd.addEq (D.get (lift hv)) t.snd).both ((D.get (lift hu)).le t.snd)

private theorem testCustomers : Tests fun q : Query =>
    customers q.1 q.2.1 q.2.2.1 q.2.2.2.2.1 := by
  have L := (selfRead (A := Query)).snd.snd.snd.snd.fst
  refine Tests.both ?_ ?_
  · simp only [List.Nodup, List.pairwise_map]
    apply L.pairwise
    have q := selfRead (A := Triple × Triple)
    exact (q.fst.fst.eq q.snd.fst).neg
  apply L.all
  have q := selfRead (A := Query × Triple)
  refine (q.snd.fst.lt q.fst.fst.fst).both
    ((q.snd.snd.fst.lt (q.fst.snd.snd.fst.get q.snd.fst)).both (Tests.either ?_ ?_))
  · have t := selfRead (A := (Query × Triple) × ℕ)
    exact (q.fst.snd.fst.any (p := fun z y => y = z.2.1) (t.snd.eq t.fst.snd.fst)).iff
      fun _ => by simp
  · apply q.fst.snd.snd.snd.snd.fst.any
    apply (selfRead (A := (Query × Triple) × Triple)).fst.fst.fst.snd.fst.any
    have t := selfRead (A := ((Query × Triple) × Triple) × Triple)
    have a := t.fst.fst.snd
    have b := t.fst.snd
    have e := t.snd
    exact (((a.fst.eq e.fst).both (b.fst.eq e.snd.fst)).either
      ((a.fst.eq e.snd.fst).both (b.fst.eq e.fst))).both (e.snd.snd.addEq b.snd.fst a.snd.fst)

private theorem testCheck : Tests fun q : Query => check q.1 q.2 := by
  have q := selfRead (A := Query)
  have Y := q.snd.fst
  have L := q.snd.snd.snd.snd.fst
  have T := q.snd.snd.snd.snd.snd
  refine testWellFormed.both (Tests.both ?_ ((Y.count q.fst.snd.snd.snd.snd.fst).both
    (Tests.both ?_ (Tests.both ?_ (testCustomers.both (Tests.both ?_
      (q.fst.snd.snd.snd.snd.snd.le T)))))))
  · apply Y.pairwise
    have t := selfRead (A := ℕ × ℕ)
    exact (t.fst.eq t.snd).neg
  · apply Y.all
    have t := selfRead (A := Query × ℕ)
    exact t.snd.lt t.fst.fst.fst
  · refine Tests.both ?_ ?_
    · apply q.fst.snd.snd.snd.fst.all
      have t := selfRead (A := Query × ℕ)
      exact (t.fst.snd.snd.fst.get t.snd).eq (Reads.const 0)
    · apply q.fst.snd.fst.all
      have e := selfRead (A := Triple)
      exact (testSlope e.fst e.snd.fst).both (testSlope e.snd.fst e.fst)
  · apply ((Reads.const (0, 0, 0)).cons L).zip
      (L.snoc (q.fst.fst.pair ((Reads.const 0).pair T)))
    have t := selfRead (A := Query × Triple × Triple)
    exact t.snd.fst.snd.snd.addEq (t.fst.fst.snd.snd.fst.get t.snd.snd.fst) t.snd.snd.snd.snd

/-! ### Edges, walks and soundness -/

variable {i : Input} {u v : Fin i.1}

private theorem edge_spec (hw : WellFormed i) {e : Triple} (he : e ∈ i.2.1)
    (hj : joins e u v) : (Graph i).Adj u v ∧ edgeLength i s(u, v) = e.2.2 := by
  have hn := (hw.1.2 e he).2.2.1
  have hm : (e.1, e.2.1) ∈ endpoints i := List.mem_map_of_mem (f := fun a : Triple =>
    (a.1, a.2.1)) he
  have hp : s(u.val, v.val) = s(e.1, e.2.1) := Sym2.eq_iff.mpr hj
  constructor
  · change u ≠ v ∧ ((u.val, v.val) ∈ endpoints i ∨ (v.val, u.val) ∈ endpoints i)
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨fun h => hn (ha.symm.trans ((congrArg Fin.val h).trans hb)),
        Or.inl (by rw [ha, hb]; exact hm)⟩
    · exact ⟨fun h => hn (hb.symm.trans ((congrArg Fin.val h.symm).trans ha)),
        Or.inr (by rw [ha, hb]; exact hm)⟩
  · unfold edgeLength
    change ((i.2.1.find? fun f => decide (s(u.val, v.val) = s(f.1, f.2.1))).map
      fun f => f.2.2).getD 0 = _
    rw [hp]
    cases hf : i.2.1.find? (fun f => decide (s(e.1, e.2.1) = s(f.1, f.2.1))) with
    | none => exact False.elim (List.find?_eq_none.mp hf e he (by simp))
    | some f =>
      have hmem := List.mem_of_find?_eq_some hf
      have hmch := List.find?_some hf
      simp only [decide_eq_true_eq, Sym2.eq_iff] at hmch
      rcases hmch with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hef := List.inj_on_of_nodup_map hw.1.1 he hmem (Prod.ext h₁ h₂)
        rw [hef]; rfl
      · exact False.elim ((hw.1.2 e he).2.2.2.1
          (List.mem_map.mpr ⟨f, hmem, Prod.ext h₂.symm h₁.symm⟩))

private theorem adj_entry (h : (Graph i).Adj u v) : ∃ e ∈ i.2.1, joins e u v := by
  change u ≠ v ∧ ((u.val, v.val) ∈ endpoints i ∨ (v.val, u.val) ∈ endpoints i) at h
  rcases h.2 with h | h
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    exact ⟨e, he, Or.inl (Prod.mk.inj eq.symm)⟩
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    exact ⟨e, he, Or.inr (Prod.mk.inj eq.symm).symm⟩

private theorem length_cons {x : Fin i.1} (h : (Graph i).Adj u v) (p : (Graph i).Walk v x) :
    walkLength i (.cons h p) = edgeLength i s(u, v) + walkLength i p := by
  simp [walkLength]

private theorem potential_le (hw : WellFormed i) {D sums : List ℕ} (hd : potential i D sums)
    (p : (Graph i).Walk u v) (hv : v.val ∈ i.2.2.2.1) : D.getD u 0 ≤ walkLength i p := by
  induction p with
  | nil => rw [hd.1 _ hv]; exact Nat.zero_le _
  | @cons a b x h p ih =>
    obtain ⟨e, he, hj⟩ := adj_entry h
    have hs : slope D sums a b e.2.2 := by
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]; exact (hd.2 e he).1
      · rw [h₁, h₂]; exact (hd.2 e he).2
    obtain ⟨z, -, hz, hle⟩ := hs
    rw [length_cons, (edge_spec hw he hj).2]
    exact hle.trans (hz ▸ Nat.add_le_add_left (ih hv) _)

private theorem walk_of_record {u : Fin i.1} (hw : WellFormed i) {Y D : List ℕ} {L : List Triple}
    (hc : customers i Y D L) (a : Triple) (ha : a ∈ L) (hu : u.val = a.1) :
    ∃ y : Fin i.1, y.val ∈ Y ∧ ∃ p : (Graph i).Walk u y, walkLength i p ≤ a.2.1 := by
  obtain ⟨-, -, h⟩ := hc.2 a ha
  rcases h with hy | ⟨b, hb, e, he, hj, hsum⟩
  · exact ⟨u, hu.symm ▸ hy, .nil, Nat.zero_le _⟩
  let t : Fin i.1 := ⟨b.1, (hc.2 b hb).1⟩
  have hj' : joins e u t := by rw [hu]; exact hj
  obtain ⟨hadj, hlen⟩ := edge_spec hw he hj'
  have hpos := (hw.1.2 e he).2.2.2.2
  obtain ⟨y, hy, p, hp⟩ := walk_of_record (u := t) hw hc b hb rfl
  exact ⟨y, hy, .cons hadj p, by rw [length_cons, hlen, ← hsum]; exact Nat.add_le_add_left hp _⟩
termination_by a.2.1
decreasing_by omega

private theorem running_sum (hw : WellFormed i) (a : Triple) (L : List Triple) (T : ℕ)
    (h : List.Forall₂ (running i) (a :: L) (L ++ [(i.1, 0, T)])) :
    a.2.2 + ((L.map Prod.fst).map (fun v => i.2.2.1.getD v 0)).sum = T := by
  induction L generalizing a with
  | nil =>
    have ha := (List.forall₂_cons.mp h).1
    simp only [running, List.getD_eq_default _ _ hw.2.1.le] at ha
    exact ha
  | cons b L ih =>
    obtain ⟨hab, htail⟩ := List.forall₂_cons.mp h
    rw [List.map_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc, show
      a.2.2 + i.2.2.1.getD b.1 0 = b.2.2 from hab]
    exact ih b htail

private theorem image_vertices (n : ℕ) (l : List ℕ) (h : ∀ y ∈ l, y < n) :
    (Finset.univ.filter (fun y : Fin n => y.val ∈ l)).image Fin.val = l.toFinset := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ⟨⟨y, h y hy⟩, hy, rfl⟩⟩

private theorem sound {c : Cert} (h : check i c) :
    WellFormed i ∧ CompetitiveLocationMedianoidFeasible i := by
  classical
  obtain ⟨Y, D, sums, L, T⟩ := c
  obtain ⟨hw, hY, hcard, hy, hd, hc, hr, ht⟩ := h
  let F := Finset.univ.filter fun y : Fin i.1 => y.val ∈ Y
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ L.map Prod.fst
  refine ⟨hw, F, ?_, ?_⟩
  · rw [← Finset.card_image_of_injective F Fin.val_injective, image_vertices _ _ hy,
      List.toFinset_card_of_nodup hY]
    exact hcard
  have hs : S ⊆ Finset.univ.filter (Captured i F) := by
    intro v hv
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (Finset.mem_filter.mp hv).2
    obtain ⟨y, hy', p, hp⟩ := walk_of_record (u := v) hw hc a ha he.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hy'⟩, p, fun x hx q => ?_⟩
    have hlt := (hc.2 a ha).2.1
    rw [he] at hlt
    exact (hp.trans_lt hlt).trans_le (potential_le hw hd q hx)
  have hl : ∀ v ∈ L.map Prod.fst, v < i.1 := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact (hc.2 a ha).1
  have hsum := running_sum hw (0, 0, 0) L T hr
  simp only [Nat.zero_add] at hsum
  refine le_trans ht (le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hs))
  rw [← hsum, ← List.sum_toFinset _ hc.1, ← image_vertices _ _ hl,
    Finset.sum_image (Fin.val_injective.injOn)]
  rfl

/-! ### Capped shortest distances -/

private theorem distance_exists (P : Fin i.1 → Prop) (M : ℕ) (v : Fin i.1) :
    ∃ d, d = M ∨ ∃ x, P x ∧ ∃ p : (Graph i).Walk v x, walkLength i p = d :=
  ⟨M, Or.inl rfl⟩

open Classical in
private noncomputable def distance (P : Fin i.1 → Prop) (M : ℕ) (v : Fin i.1) : ℕ :=
  Nat.find (distance_exists (i := i) P M v)

section Distance

variable (i) (P : Fin i.1 → Prop) (M : ℕ)

private theorem distance_cap (v : Fin i.1) : distance (i := i) P M v ≤ M := by
  classical
  exact Nat.find_min' (distance_exists (i := i) P M v) (.inl rfl)

private theorem distance_walk {a b : Fin i.1} (p : (Graph i).Walk a b) (hb : P b) :
    distance (i := i) P M a ≤ walkLength i p := by
  classical
  exact Nat.find_min' (distance_exists (i := i) P M a) (.inr ⟨b, hb, p, rfl⟩)

private theorem distance_spec (v : Fin i.1) : distance (i := i) P M v = M ∨
    ∃ x, P x ∧ ∃ p : (Graph i).Walk v x, walkLength i p = distance (i := i) P M v := by
  classical
  exact Nat.find_spec (distance_exists (i := i) P M v)

private theorem distance_edge {a b : Fin i.1} (h : (Graph i).Adj a b) :
    distance (i := i) P M a ≤ edgeLength i s(a, b) + distance (i := i) P M b := by
  rcases distance_spec i P M b with hb | ⟨x, hx, p, hp⟩
  · rw [hb]; exact (distance_cap i P M a).trans (Nat.le_add_left _ _)
  · rw [← hp, ← length_cons h]
    exact distance_walk i P M _ hx

end Distance

private def existing (i : Input) (v : Fin i.1) : Prop := v.val ∈ i.2.2.2.1

-- Removing detours never increases the length. Only the simple path needs to fit below M.
private theorem below_cap {B : ℕ} (hB : ∀ e ∈ i.2.1, e.2.2 ≤ B) (p : (Graph i).Walk u v) :
    walkLength i p.bypass ≤ i.1 * B := by
  have hlen : p.bypass.length < i.1 := by simpa using p.bypass_isPath.length_lt
  have hb : ∀ s, edgeLength i s ≤ B := by
    intro s
    unfold edgeLength
    cases hf : i.2.1.find? (fun e => decide (s.map Fin.val = s(e.1, e.2.1))) with
    | none => exact Nat.zero_le _
    | some e => exact hB e (List.mem_of_find?_eq_some hf)
  unfold walkLength
  refine (List.sum_le_length_nsmul _ B ?_).trans ?_
  · intro n hn
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hn
    exact hb s
  · simp only [List.length_map, SimpleGraph.Walk.length_edges, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hlen.le

private theorem gap_iff {B : ℕ} (hB : ∀ e ∈ i.2.1, e.2.2 ≤ B) (F : Finset (Fin i.1))
    (v : Fin i.1) :
    distance (i := i) (· ∈ F) (i.1 * B + 1) v <
      distance (i := i) (existing i) (i.1 * B + 1) v ↔ Captured i F v := by
  let M := i.1 * B + 1
  constructor
  · intro h
    rcases distance_spec i (· ∈ F) M v with hv | ⟨y, hy, p, hp⟩
    · exact False.elim ((h.trans_le (distance_cap i (existing i) M v)).ne hv)
    · exact ⟨y, hy, p, fun x hx q => hp.trans_lt (h.trans_le (distance_walk i (existing i) M q hx))⟩
  · rintro ⟨y, hy, p, hp⟩
    rcases distance_spec i (existing i) M v with hv | ⟨x, hx, q, hq⟩
    · exact (distance_walk i (· ∈ F) M p.bypass hy).trans_lt
        (lt_of_lt_of_eq (Nat.lt_succ_of_le (below_cap hB p)) hv.symm)
    · exact (distance_walk i (· ∈ F) M p hy).trans_lt ((hp x hx q).trans_eq hq)

-- Every shortest route from a captured vertex to a new facility stays in the captured set.
private theorem next_customer (hw : WellFormed i) {B : ℕ} (hB : ∀ e ∈ i.2.1, e.2.2 ≤ B)
    (F : Finset (Fin i.1)) (v : Fin i.1) (hv : Captured i F v) :
    v ∈ F ∨ ∃ b, Captured i F b ∧ ∃ e ∈ i.2.1, joins e v b ∧
      e.2.2 + distance (i := i) (· ∈ F) (i.1 * B + 1) b =
        distance (i := i) (· ∈ F) (i.1 * B + 1) v := by
  let M := i.1 * B + 1
  have gap := (gap_iff hB F v).mpr hv
  rcases distance_spec i (· ∈ F) M v with h | ⟨y, hy, p, hp⟩
  · exact False.elim ((gap.trans_le (distance_cap i (existing i) M v)).ne h)
  cases p with
  | nil => exact Or.inl hy
  | @cons a b x h p =>
    rw [length_cons] at hp
    have heq := le_antisymm (distance_edge i (· ∈ F) M h)
      ((Nat.add_le_add_left (distance_walk i (· ∈ F) M p hy) _).trans_eq hp)
    have hlt := gap.trans_le (distance_edge i (existing i) M h)
    obtain ⟨e, he, hj⟩ := adj_entry h
    refine Or.inr ⟨b, (gap_iff hB F b).mp ?_, e, he, hj, ?_⟩
    · exact Nat.lt_of_add_lt_add_left (heq.symm.trans_lt hlt)
    · rw [← (edge_spec hw he hj).2]; exact heq.symm

private def totals (i : Input) (D : List ℕ) : List ℕ :=
  (i.2.1.map fun e => e.2.2 + D.getD e.1 0) ++ (i.2.1.map fun e => e.2.2 + D.getD e.2.1 0)

private theorem lookup_distance (P : Fin i.1 → Prop) (M : ℕ) (v : Fin i.1) :
    (List.ofFn (distance (i := i) P M)).getD v 0 = distance (i := i) P M v := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem make_potential (hw : WellFormed i) (M : ℕ) :
    let D := List.ofFn (distance (i := i) (existing i) M)
    potential i D (totals i D) := by
  intro D
  constructor
  · intro x hx
    let a : Fin i.1 := ⟨x, hw.2.2 x hx⟩
    change D.getD a 0 = 0
    rw [show D.getD a 0 = _ from lookup_distance (existing i) M a]
    exact Nat.eq_zero_of_le_zero (distance_walk i (existing i) M (.nil (u := a)) hx)
  intro e he
  let a : Fin i.1 := ⟨e.1, (hw.1.2 e he).1⟩
  let b : Fin i.1 := ⟨e.2.1, (hw.1.2 e he).2.1⟩
  have step (u v : Fin i.1) (hj : joins e u v) (hm : e.2.2 + D.getD v 0 ∈ totals i D) :
      slope D (totals i D) u v e.2.2 := by
    obtain ⟨h, hl⟩ := edge_spec hw he hj
    refine ⟨_, hm, rfl, ?_⟩
    unfold D
    rw [lookup_distance, lookup_distance, ← hl]
    exact distance_edge i (existing i) M h
  exact ⟨step a b (.inl ⟨rfl, rfl⟩) (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)),
    step b a (.inr ⟨rfl, rfl⟩) (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩

/-! ### Producing a short certificate -/

private theorem make_records (hw : WellFormed i) (U : Fin i.1 → ℕ) (vs : List (Fin i.1))
    (a : Triple) (T : ℕ) (hT : a.2.2 + (vs.map (weight i)).sum = T) :
    ∃ L : List Triple, L.map Prod.fst = vs.map Fin.val ∧
      (∀ b ∈ L, ∃ v ∈ vs, b.1 = v.val ∧ b.2.1 = U v ∧ b.2.2 ≤ T) ∧
      List.Forall₂ (running i) (a :: L) (L ++ [(i.1, 0, T)]) := by
  induction vs generalizing a with
  | nil =>
    refine ⟨[], rfl, by simp, .cons ?_ .nil⟩
    simp only [running, List.getD_eq_default _ _ hw.2.1.le]
    exact hT
  | cons v vs ih =>
    let b : Triple := (v.val, U v, a.2.2 + weight i v)
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc] at hT
    obtain ⟨L, hl, hm, hr⟩ := ih b hT
    refine ⟨b :: L, by simp only [List.map_cons, hl, b], ?_, .cons (show running i a b from rfl) hr⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨v, List.mem_cons_self, rfl, rfl, Nat.le.intro hT⟩
    · obtain ⟨w, hw', hf'⟩ := hm f hf
      exact ⟨w, List.mem_cons_of_mem _ hw', hf'⟩

private theorem make_customers (hw : WellFormed i) {B : ℕ} (hB : ∀ e ∈ i.2.1, e.2.2 ≤ B)
    (F S : Finset (Fin i.1)) (hs : ∀ v, v ∈ S ↔ Captured i F v)
    (L : List Triple) (hl : L.map Prod.fst = S.toList.map Fin.val)
    (hm : ∀ a ∈ L, ∃ v ∈ S.toList, a.1 = v.val ∧
      a.2.1 = distance (i := i) (· ∈ F) (i.1 * B + 1) v ∧ a.2.2 ≤ (S.toList.map (weight i)).sum) :
    customers i (F.toList.map Fin.val)
      (List.ofFn (distance (i := i) (existing i) (i.1 * B + 1))) L := by
  refine ⟨hl.symm ▸ (S.nodup_toList.map Fin.val_injective), fun a ha => ?_⟩
  obtain ⟨v, hv, h₁, h₂, -⟩ := hm a ha
  have hcap := (hs v).mp (Finset.mem_toList.mp hv)
  rw [h₁, h₂, lookup_distance]
  refine ⟨v.isLt, (gap_iff hB F v).mpr hcap, ?_⟩
  rcases next_customer hw hB F v hcap with h | ⟨w, hw', e, he, hj, heq⟩
  · exact Or.inl (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr h, rfl⟩)
  have hvw : w.val ∈ L.map Prod.fst := by
    rw [hl]
    exact List.mem_map.mpr ⟨w, Finset.mem_toList.mpr ((hs w).mpr hw'), rfl⟩
  obtain ⟨b, hb, hb'⟩ := List.mem_map.mp hvw
  obtain ⟨z, -, hz, hz', -⟩ := hm b hb
  have hzw : z = w := Fin.ext (hz.symm.trans hb')
  refine Or.inr ⟨b, hb, e, he, ?_, ?_⟩
  · rw [hb']; exact hj
  · rw [hz', hzw]; exact heq

-- Bounds on field lengths and on the individual natural numbers, before encoding.
private def short (n m K : ℕ) (c : Cert) : Prop :=
  c.1.length ≤ n ∧ (∀ v ∈ c.1, v < n) ∧ c.2.1.length ≤ n ∧ (∀ d ∈ c.2.1, d ≤ K) ∧
    c.2.2.1.length ≤ 2 * m ∧ (∀ z ∈ c.2.2.1, z ≤ K) ∧ c.2.2.2.1.length ≤ n ∧
    (∀ a ∈ c.2.2.2.1, a.1 < n ∧ a.2.1 ≤ K ∧ a.2.2 ≤ K) ∧ c.2.2.2.2 ≤ K

private theorem complete (hw : WellFormed i) (hf : CompetitiveLocationMedianoidFeasible i)
    {B : ℕ} (he : ∀ e ∈ i.2.1, e.2.2 ≤ B) (hwgt : ∀ a ∈ i.2.2.1, a ≤ B) :
    ∃ c, check i c ∧ short i.1 i.2.1.length (i.1 * B + 1 + B) c := by
  classical
  obtain ⟨F, hF, hsum⟩ := hf
  let M := i.1 * B + 1
  let S := Finset.univ.filter (Captured i F)
  let Y := F.toList.map Fin.val
  let U := distance (i := i) (· ∈ F) M
  let D := List.ofFn (distance (i := i) (existing i) M)
  let T := (S.toList.map (weight i)).sum
  have hY : ∀ y ∈ Y, y < i.1 := by
    intro y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy
    exact v.isLt
  have hD (d : ℕ) (hd : d ∈ D) : d ≤ M := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
    exact distance_cap i _ M v
  have hget (x : ℕ) : D.getD x 0 ≤ M := by
    by_cases hx : x < D.length
    · rw [List.getD_eq_getElem _ _ hx]
      exact hD _ (List.getElem_mem hx)
    · rw [List.getD_eq_default _ _ (not_lt.mp hx)]; exact Nat.zero_le _
  have hS : S.card ≤ i.1 := by simpa using Finset.card_le_univ S
  have hT : T ≤ i.1 * B := by
    refine (List.sum_le_length_nsmul _ B ?_).trans ?_
    · intro d hd
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hd
      have hv : v.val < i.2.2.1.length := hw.2.1.symm ▸ v.isLt
      rw [weight, List.getD_eq_getElem _ _ hv]
      exact hwgt _ (List.getElem_mem hv)
    · simpa using Nat.mul_le_mul_right B hS
  obtain ⟨L, hl, hm, hr⟩ := make_records hw U S.toList (0, 0, 0) T (Nat.zero_add _)
  refine ⟨(Y, D, totals i D, L, T), ⟨hw, F.nodup_toList.map Fin.val_injective,
    by simpa [Y] using hF, hY, make_potential hw M,
    make_customers hw he F S (by simp [S]) L hl hm, hr, ?_⟩, ?_⟩
  · simpa [T, S] using hsum
  refine ⟨by simpa [Y] using Finset.card_le_univ F, hY, by simp [D],
    fun d hd => (hD d hd).trans (Nat.le_add_right _ _), by simp [totals, two_mul],
    ?_, ?_, ?_, hT.trans (by omega)⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hz
      exact (Nat.add_le_add (he e he') (hget _)).trans_eq (Nat.add_comm _ _)
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hz
      exact (Nat.add_le_add (he e he') (hget _)).trans_eq (Nat.add_comm _ _)
  · have hlen := congrArg List.length hl
    simp only [List.length_map, Finset.length_toList] at hlen
    exact hlen.trans_le hS
  · intro a ha
    obtain ⟨v, -, h₁, h₂, h₃⟩ := hm a ha
    rw [h₁, h₂]
    exact ⟨v.isLt, (distance_cap i (· ∈ F) M v).trans (Nat.le_add_right _ _),
      h₃.trans (hT.trans (by omega))⟩

-- A decoded list entry can use at most one more bit than its entire raw list. This applies
-- to a weight directly and to an edge length after projecting twice.
private theorem entry_bound {A : Type} [BitstringEncoding A] (f : A → ℕ)
    (hf : ∀ s a, bitDecode s = some a → (f a).size ≤ s.length + 1)
    {r : Bits} {l : List A} (hr : bitDecode r = some l) {x : Bits} (hx : r.length ≤ x.length)
    (a : A) (ha : a ∈ l) : f a ≤ 2 ^ (x.length + 1) := by
  have hsum := sum_le_of_decode (fun b => (f b).size - 1) (fun s b h =>
    Nat.sub_le_iff_le_add.mpr (hf s b h)) hr
  have h : (f a).size - 1 ≤ r.length := (List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun b => (f b).size - 1) ha)).trans hsum
  exact (Nat.size_le.mp (show (f a).size ≤ x.length + 1 by omega)).le

private theorem length_short {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N) {c : Cert}
    (hc : short n m (n * 2 ^ (N + 1) + 1 + 2 ^ (N + 1)) c) :
    (bitEncode c).length ≤ 256 * (N + 1) ^ 2 := by
  let B := 2 ^ (N + 1)
  let d := 2 * (N + 1) + 2
  have hsize (v : ℕ) (hv : v ≤ n * B + 1 + B) : v.size ≤ d := by
    have hb : N + 1 < B := Nat.lt_two_pow_self
    have hpos : 0 < B := by omega
    have hmul := Nat.mul_le_mul_right B (show n + 1 ≤ B by omega)
    apply Nat.size_le.mpr
    rw [show d = (N + 1) + (N + 1) + 2 by unfold d; omega, pow_add, pow_add]
    change v < B * B * 4
    nlinarith
  obtain ⟨Y, D, sums, L, T⟩ := c
  obtain ⟨hy, hyv, hd, hdv, hs, hsv, hl, hlv, ht⟩ := hc
  dsimp only at hy hyv hd hdv hs hsv hl hlv ht
  have h₁ := (bounded_nat_list_encode_length_le Y n hy hyv).trans
    (Nat.mul_le_mul hn (show 2 * n + 1 ≤ 2 * N + 1 by omega))
  have h₂ := (list_nat_encode_length_le D d (fun a ha => hsize a (hdv a ha))).trans
    (Nat.mul_le_mul_right _ (hd.trans hn))
  have h₃ := (list_nat_encode_length_le sums d (fun a ha => hsize a (hsv a ha))).trans
    (Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul_left 2 hm)))
  have h₄ : (bitEncode L).length ≤ N * (2 * (5 * d + 2) + 1) := by
    refine (length_encode_list_le (5 * d + 2) L ?_).trans (Nat.mul_le_mul_right _ (hl.trans hn))
    intro a ha
    obtain ⟨ha₁, ha₂, ha₃⟩ := hlv a ha
    have hv : a.1.size ≤ N := Nat.size_le.mpr ((ha₁.trans_le hn).trans Nat.lt_two_pow_self)
    have hu := hsize _ ha₂
    have ht' := hsize _ ha₃
    change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    unfold d at *
    omega
  have h₅ := hsize T ht
  change (delimit (bitEncode Y) ++ (delimit (bitEncode D) ++ (delimit (bitEncode sums) ++
    (delimit (bitEncode L) ++ bitEncode T)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  unfold d at *
  nlinarith

private theorem bounded_complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : CompetitiveLocationMedianoidFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ 256 * (x.length + 1) ^ 2 := by
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  have hw' := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).1
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  have eb := entry_bound (fun e : Triple => e.2.2) (fun s e h => by
    have hl := size_decodeNat_le (afterFrame (afterFrame s))
    rw [Option.some.inj (decode_pair_fields (decode_pair_fields h).2).2] at hl
    exact hl.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      (length_afterFrame_le _)) 1)) he (x := x) (by omega)
  have wb := entry_bound (fun a : ℕ => a) (fun s a h => by
    have hl := size_decodeNat_le s
    rw [Option.some.inj h] at hl
    exact hl) hw' (x := x) (by omega)
  obtain ⟨c, hc, hs⟩ := complete hw hf eb wb
  have hn : i.1 ≤ x.length := hw.2.1.symm.trans_le ((decoded_list_length_le hw').trans (by omega))
  exact ⟨c, hc, length_short hn ((decoded_list_length_le he).trans (by omega)) hs⟩

/-! ### The verifier on bit strings -/

private def verify (g : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    g (delimit q.1 ++ q.2)

private theorem polyVerify {g : Bits → Bool} (hg : IsPolyTime g) : IsPolyTime (verify g) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod ht
    (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hn hn))))
  have hc : PolyDecodable Cert := polyDecodable_prod hl (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod ht hn)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hg)
  refine polyFromRaw h fun q => ?_
  have he : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **DISCRETE (r|X_p)-MEDIANOID belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem competitiveLocationMedianoid_mem_NP :
    competitiveLocationMedianoidDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, hcheck⟩ := testCheck
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 2, verify g, polyVerify hg, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [competitiveLocationMedianoidDec, hx, verify]
  | some i =>
    simp only [competitiveLocationMedianoidDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := bounded_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hs, ?_⟩
      have hd := bitDecode_bitEncode c
      simp only [verify, hx, hd, Option.isSome_some, Bool.true_and]
      exact (hcheck _ _ (pack_ok hx hd)).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, Bool.and_eq_true] at hv
        exact sound ((hcheck _ _ (pack_ok hx hw)).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid
