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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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
The weights of the listed customers must add up to at least the target.

For completeness use shortest walks and cap distances at a common bound larger than the
length of any simple path. This handles components with no existing facility. For a well-formed,
feasible instance whose encoding has length `N`, this gives an accepted certificate whose encoding
has length at most `20 * (N + 1) ^ 2`.

The check is a test on the decoded instance and certificate, and
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MaximumWeightConnectedSubgraph (frames_of_decode polyNatAdd)

public abbrev Bits := List Bool

/-! ### Polynomial-time checks on decoded data

The raw functions need only agree with the indicated maps on successful decodes. In particular
we do not assume that a decoded number was canonically encoded.
-/

section Checks

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

@[expose] public def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

@[expose] public def Tests (p : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ p a)

public theorem pack_ok {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hx, hy]

public theorem selfRead : Reads (fun x : A => x) :=
  ⟨fun s => s, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

public theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

public theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a hs => (decode_pair_fields (e s a hs)).1⟩

public theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a hs => (decode_pair_fields (e s a hs)).2⟩

private theorem frames_decode {ps : List Bits} {l : List A}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) ps l) :
    bitDecode (ps.map delimit).flatten = some l := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [decode_list_delimit, h, ih]

public theorem Reads.get {l : A → List ℕ} {j : A → ℕ} (h : Reads l) (k : Reads j) :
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

public theorem Tests.both {p q : A → Prop} (h : Tests p) (k : Tests q) :
    Tests fun a => p a ∧ q a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, combine Bool.and hu hv, fun s a hs => by rw [Bool.and_eq_true, e s a hs, d s a hs]⟩

public theorem Tests.either {p q : A → Prop} (h : Tests p) (k : Tests q) :
    Tests fun a => p a ∨ q a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, combine Bool.or hu hv, fun s a hs => by rw [Bool.or_eq_true, e s a hs, d s a hs]⟩

public theorem Tests.neg {p : A → Prop} (h : Tests p) : Tests fun a => ¬ p a := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨_, polyNotB hu, fun s a hs => by simp [← e s a hs]⟩

public theorem Tests.iff {p q : A → Prop} (h : Tests p) (k : ∀ a, p a ↔ q a) : Tests q := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨u, hu, fun s a hs => (e s a hs).trans (k a)⟩

public theorem Reads.eq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyNatEq hu hv, fun s a hs => by
    rw [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs)]⟩

public theorem Reads.lt {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyNatLt hu hv, fun s a hs => by
    rw [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs)]⟩

public theorem Reads.le {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a ≤ g a := (k.lt h).neg.iff fun _ => not_lt

public theorem Reads.addEq {f g r : A → ℕ} (h : Reads f) (k : Reads g) (m : Reads r) :
    Tests fun a => f a + g a = r a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  obtain ⟨w, hw, c⟩ := m
  exact ⟨_, polyNatAdd hu hv hw, fun s a hs => by
    rw [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs),
      Option.some.inj (c s a hs)]⟩

public theorem Reads.count {l : A → List B} {n : A → ℕ} (h : Reads l) (k : Reads n) :
    Tests fun a => (l a).length = n a := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, d⟩ := k
  exact ⟨_, polyFrameCountEq hv hu, fun s a hs => by
    rw [frameCountEq_decode (e s a hs), decide_eq_true_iff, Option.some.inj (d s a hs)]⟩

public theorem Reads.all {l : A → List B} {p : A → B → Prop} (h : Reads l)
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

public theorem Reads.any {l : A → List B} {p : A → B → Prop} (h : Reads l)
    (k : Tests fun q : A × B => p q.1 q.2) : Tests fun a => ∃ b ∈ l a, p a b := by
  exact (h.all (p := fun a b => ¬ p a b) k.neg).neg.iff fun _ => by simp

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

public theorem Reads.pairwise {l : A → List B} {R : B → B → Prop} (h : Reads l)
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

-- Facilities, lower potentials, and customer records (vertex, distance label).
private abbrev Cert := List ℕ × List ℕ × List (ℕ × ℕ)

private def joins (e : ℕ × ℕ × ℕ) (u v : ℕ) : Prop :=
  (u = e.1 ∧ v = e.2.1) ∨ (u = e.2.1 ∧ v = e.1)

private def potential (i : Input) (D : List ℕ) : Prop :=
  (∀ x ∈ i.2.2.2.1, D.getD x 0 = 0) ∧ ∀ e ∈ i.2.1,
    D.getD e.1 0 ≤ e.2.2 + D.getD e.2.1 0 ∧ D.getD e.2.1 0 ≤ e.2.2 + D.getD e.1 0

private def customers (i : Input) (Y D : List ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (L.map Prod.fst).Nodup ∧ ∀ a ∈ L, a.1 < i.1 ∧ a.2 < D.getD a.1 0 ∧
    (a.1 ∈ Y ∨ ∃ b ∈ L, ∃ e ∈ i.2.1, joins e a.1 b.1 ∧ e.2.2 + b.2 = a.2)

private def check (i : Input) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.Nodup ∧ c.1.length = i.2.2.2.2.1 ∧ (∀ y ∈ c.1, y < i.1) ∧
    potential i c.2.1 ∧ customers i c.1 c.2.1 c.2.2 ∧
    i.2.2.2.2.2 ≤ ((c.2.2.map Prod.fst).map fun v => i.2.2.1.getD v 0).sum

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

open Classical in
private theorem polyRaw_check : PolyRaw fun z : Input × Cert => decide (check z.1 z.2) := by
  unfold check WellFormed endpoints potential customers joins
  simp only [← List.dedup_eq_self, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_and, Bool.decide_or, decide_not, ne_eq]
  fun_prop

/-! ### Edges, walks and soundness -/

variable {i : Input} {u v : Fin i.1}

private theorem edge_spec (hw : WellFormed i) {e : ℕ × ℕ × ℕ} (he : e ∈ i.2.1)
    (hj : joins e u v) : (Graph i).Adj u v ∧ edgeLength i s(u, v) = e.2.2 := by
  have hn := (hw.1.2 e he).2.2.1
  have hm : (e.1, e.2.1) ∈ endpoints i := List.mem_map_of_mem
    (f := fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) he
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

private theorem potential_le (hw : WellFormed i) {D : List ℕ} (hd : potential i D)
    (p : (Graph i).Walk u v) (hv : v.val ∈ i.2.2.2.1) : D.getD u 0 ≤ walkLength i p := by
  induction p with
  | nil => rw [hd.1 _ hv]; exact Nat.zero_le _
  | @cons a b x h p ih =>
    obtain ⟨e, he, hj⟩ := adj_entry h
    have hle : D.getD a 0 ≤ e.2.2 + D.getD b 0 := by
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]; exact (hd.2 e he).1
      · rw [h₁, h₂]; exact (hd.2 e he).2
    rw [length_cons, (edge_spec hw he hj).2]
    exact hle.trans (Nat.add_le_add_left (ih hv) _)

private theorem walk_of_record {u : Fin i.1} (hw : WellFormed i) {Y D : List ℕ}
    {L : List (ℕ × ℕ)} (hc : customers i Y D L) (a : ℕ × ℕ) (ha : a ∈ L) (hu : u.val = a.1) :
    ∃ y : Fin i.1, y.val ∈ Y ∧ ∃ p : (Graph i).Walk u y, walkLength i p ≤ a.2 := by
  obtain ⟨-, -, h⟩ := hc.2 a ha
  rcases h with hy | ⟨b, hb, e, he, hj, hsum⟩
  · exact ⟨u, hu.symm ▸ hy, .nil, Nat.zero_le _⟩
  let t : Fin i.1 := ⟨b.1, (hc.2 b hb).1⟩
  have hj' : joins e u t := by rw [hu]; exact hj
  obtain ⟨hadj, hlen⟩ := edge_spec hw he hj'
  have hpos := (hw.1.2 e he).2.2.2.2
  obtain ⟨y, hy, p, hp⟩ := walk_of_record (u := t) hw hc b hb rfl
  exact ⟨y, hy, .cons hadj p, by rw [length_cons, hlen, ← hsum]; exact Nat.add_le_add_left hp _⟩
termination_by a.2
decreasing_by omega

public theorem image_vertices (n : ℕ) (l : List ℕ) (h : ∀ y ∈ l, y < n) :
    (Finset.univ.filter (fun y : Fin n => y.val ∈ l)).image Fin.val = l.toFinset := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ⟨⟨y, h y hy⟩, hy, rfl⟩⟩

private theorem sound {c : Cert} (h : check i c) :
    WellFormed i ∧ CompetitiveLocationMedianoidFeasible i := by
  classical
  obtain ⟨Y, D, L⟩ := c
  obtain ⟨hw, hY, hcard, hy, hd, hc, ht⟩ := h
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
  refine le_trans ht (le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hs))
  rw [← List.sum_toFinset _ hc.1, ← image_vertices _ _ hl,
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

private theorem lookup_distance (P : Fin i.1 → Prop) (M : ℕ) (v : Fin i.1) :
    (List.ofFn (distance (i := i) P M)).getD v 0 = distance (i := i) P M v := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem make_potential (hw : WellFormed i) (M : ℕ) :
    potential i (List.ofFn (distance (i := i) (existing i) M)) := by
  constructor
  · intro x hx
    let a : Fin i.1 := ⟨x, hw.2.2 x hx⟩
    refine (lookup_distance (existing i) M a).trans ?_
    exact Nat.eq_zero_of_le_zero (distance_walk i (existing i) M (.nil (u := a)) hx)
  intro e he
  have step (u v : Fin i.1) (hj : joins e u v) :
      (List.ofFn (distance (i := i) (existing i) M)).getD u 0 ≤
        e.2.2 + (List.ofFn (distance (i := i) (existing i) M)).getD v 0 := by
    obtain ⟨h, hl⟩ := edge_spec hw he hj
    rw [lookup_distance, lookup_distance, ← hl]
    exact distance_edge i (existing i) M h
  obtain ⟨ha, hb, -⟩ := hw.1.2 e he
  exact ⟨step ⟨_, ha⟩ ⟨_, hb⟩ (.inl ⟨rfl, rfl⟩), step ⟨_, hb⟩ ⟨_, ha⟩ (.inr ⟨rfl, rfl⟩)⟩

/-! ### Producing a certificate -/

private theorem make_customers (hw : WellFormed i) {B : ℕ} (hB : ∀ e ∈ i.2.1, e.2.2 ≤ B)
    (F S : Finset (Fin i.1)) (hs : ∀ v, v ∈ S ↔ Captured i F v) :
    customers i (F.toList.map Fin.val)
      (List.ofFn (distance (i := i) (existing i) (i.1 * B + 1)))
      (S.toList.map fun v => (v.val, distance (i := i) (· ∈ F) (i.1 * B + 1) v)) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [List.map_map]
    exact S.nodup_toList.map Fin.val_injective
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  have hcap := (hs v).mp (Finset.mem_toList.mp hv)
  refine ⟨v.isLt, ((gap_iff hB F v).mpr hcap).trans_eq (lookup_distance _ _ v).symm, ?_⟩
  rcases next_customer hw hB F v hcap with h | ⟨w, hw', e, he, hj, heq⟩
  · exact Or.inl (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr h, rfl⟩)
  · exact Or.inr ⟨_, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr ((hs w).mpr hw'), rfl⟩,
      e, he, hj, heq⟩

private theorem complete (hw : WellFormed i) (hf : CompetitiveLocationMedianoidFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ 20 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨F, hF, hsum⟩ := hf
  let N := (bitEncode i).length
  let M := i.1 * 2 ^ N + 1
  let S := Finset.univ.filter (Captured i F)
  have hn : i.1 ≤ N := by
    have := PolyRaw.length_le_encode_list i.2.2.1
    rw [hw.2.1] at this
    simp only [N, PolyRaw.length_encode_prod]
    omega
  have hB (e) (he : e ∈ i.2.1) : e.2.2 ≤ 2 ^ N := by
    have := PolyRaw.length_encode_mem_le he
    refine (Nat.size_le.mp ?_).le
    simp only [N, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at this ⊢
    omega
  have hM {d : ℕ} (hd : d ≤ M) : (bitEncode d).length ≤ 2 * N + 1 := by
    have := Nat.mul_le_mul_right (2 ^ N) (hn.trans_lt N.lt_two_pow_self)
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le, pow_succ, two_mul, pow_add]
    unfold M at hd
    rw [Nat.succ_mul] at this
    have := N.one_le_two_pow
    omega
  have hv (v : Fin i.1) : (bitEncode v.val).length ≤ N := by
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact (v.isLt.trans_le hn).trans N.lt_two_pow_self
  refine ⟨(F.toList.map Fin.val, List.ofFn (distance (i := i) (existing i) M),
    S.toList.map fun v => (v.val, distance (i := i) (· ∈ F) M v)),
    ⟨hw, F.nodup_toList.map Fin.val_injective, by simpa using hF, ?_, make_potential hw M,
      make_customers hw hB F S (by simp [S]), ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy
    exact v.isLt
  · simpa [S, Function.comp_def, weight] using hsum
  have h₁ := PolyRaw.length_encode_list_le (F.toList.map Fin.val) N fun y hy => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy
    exact hv v
  have h₂ := PolyRaw.length_encode_list_le (List.ofFn (distance (i := i) (existing i) M))
    (2 * N + 1) fun d hd => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
      exact hM (distance_cap i _ M v)
  have h₃ := PolyRaw.length_encode_list_le
    (S.toList.map fun v => (v.val, distance (i := i) (· ∈ F) M v)) (4 * N + 2) fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      have := hv v
      have := hM (distance_cap i (· ∈ F) M v)
      simp only [PolyRaw.length_encode_prod]
      omega
  have hc (A : Finset (Fin i.1)) : A.card ≤ N := (by simpa using A.card_le_univ : _ ≤ i.1).trans hn
  rw [List.length_map, Finset.length_toList] at h₁ h₃
  rw [List.length_ofFn] at h₂
  have k₁ := h₁.trans (Nat.mul_le_mul_right _ (hc F))
  have k₂ := h₂.trans (Nat.mul_le_mul_right _ hn)
  have k₃ := h₃.trans (Nat.mul_le_mul_right _ (hc S))
  change _ ≤ 20 * (N + 1) ^ 2
  simp only [PolyRaw.length_encode_prod]
  nlinarith

-- A decoded list entry can use at most one more bit than its entire raw list. This applies
-- to a weight directly and to an edge length after projecting twice.
public theorem entry_bound {A : Type} [BitstringEncoding A] (f : A → ℕ)
    (hf : ∀ s a, bitDecode s = some a → (f a).size ≤ s.length + 1)
    {r : Bits} {l : List A} (hr : bitDecode r = some l) {x : Bits} (hx : r.length ≤ x.length)
    (a : A) (ha : a ∈ l) : f a ≤ 2 ^ (x.length + 1) := by
  have hsum := sum_le_of_decode (fun b => (f b).size - 1) (fun s b h =>
    Nat.sub_le_iff_le_add.mpr (hf s b h)) hr
  have h : (f a).size - 1 ≤ r.length := (List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun b => (f b).size - 1) ha)).trans hsum
  exact (Nat.size_le.mp (show (f a).size ≤ x.length + 1 by omega)).le

/-- **DISCRETE (r|X_p)-MEDIANOID belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem competitiveLocationMedianoid_mem_NP :
    competitiveLocationMedianoidDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CompetitiveLocationMedianoidFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod cn cn))) (polyCanonical_prod cl (polyCanonical_prod cl
        (polyCanonical_prod cn cn)))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn dn))) (polyDecodable_prod dl (polyDecodable_prod dl
        (polyDecodable_prod dn dn)))))
    (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_list (polyCanonical_prod cn cn))))
    (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_list (polyDecodable_prod dn dn))))
    (fun x => ?_) polyRaw_check (fun _ _ h => sound (of_decide_eq_true h))
    (20 * (.X + 1) ^ 2) fun i ⟨hw, hf⟩ => ?_
  · unfold competitiveLocationMedianoidDec
    cases bitDecode (α := Input) x <;> simp
  · obtain ⟨c, hc, hl⟩ := complete hw hf
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid
