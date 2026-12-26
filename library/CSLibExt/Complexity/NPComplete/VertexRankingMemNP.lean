/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexRankingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# VERTEX RANKING belongs to NP

For each edge endpoint `u`, certify its rank and a set containing `u` but no other vertex
of that rank. Every neighbor outside the set must rank higher than `u`. A path to a different
vertex of the same rank crosses this boundary. Conversely a ranking gives such a set: take
all vertices reachable from `u` without exceeding its rank.

Only edge endpoints need records, even when the binary vertex count is exponentially large.
A separate GRAPH COLORING certificate checks the edge list, including duplicate edges.
The remaining tests are bounded quantifiers over decoded lists, implemented by frame loops.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring (GraphColoringInstance Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Sparse certificates -/

-- Vertex, rank and separating set.
private abbrev Row := ℕ × ℕ × List ℕ

private def Covers (C : List Row) (v : ℕ) : Prop := ∃ r ∈ C, r.1 = v

private def Touches (E : List (ℕ × ℕ)) (S : List ℕ) (v : ℕ) : Prop :=
  ∃ e ∈ E, (e.1 = v ∧ e.2 ∈ S) ∨ (e.2 = v ∧ e.1 ∈ S)

private def Checks (i : GraphColoringInstance) (C : List Row) : Prop :=
  0 < i.2.2 ∧ ¬ i.1 < i.2.2 ∧
  (∀ e ∈ i.2.1, Covers C e.1 ∧ Covers C e.2) ∧
  ∀ r ∈ C, r.2.1 < i.2.2 ∧ r.1 ∈ r.2.2 ∧
    ∀ s ∈ C, (s.2.1 = r.2.1 → s.1 ∈ r.2.2 → s.1 = r.1) ∧
      (Touches i.2.1 r.2.2 s.1 → s.1 ∈ r.2.2 ∨ r.2.1 < s.2.1)

-- If several rows name a vertex, choose any one. The boundary conditions hold for all of them.
private theorem checks_sound {i : GraphColoringInstance} {C : List Row} (h : Checks i C) :
    VertexRankingFeasible i := by
  classical
  obtain ⟨hk, -, hcov, hrow⟩ := h
  have select (v : Fin i.1) : ∃ j : Fin i.2.2, Covers C v.val →
      ∃ S, (v.val, j.val, S) ∈ C := by
    by_cases hv : Covers C v.val
    · obtain ⟨⟨a, b, S⟩, hr, ha⟩ := hv
      change a = v.val at ha
      subst a
      exact ⟨⟨b, (hrow _ hr).1⟩, fun _ => ⟨S, hr⟩⟩
    · exact ⟨⟨0, hk⟩, fun hc => (hv hc).elim⟩
  choose c hc using select
  have covered {a b : Fin i.1} (p : (Graph i).Walk a b) (hne : a ≠ b) : Covers C a.val := by
    obtain ⟨d, -, hd, -⟩ := p.exists_boundary_dart {a} rfl (by simpa [eq_comm] using hne)
    change d.fst = a at hd
    have hadj := d.adj
    rw [hd] at hadj
    change _ ∧ ((a.val, d.snd.val) ∈ i.2.1 ∨ (d.snd.val, a.val) ∈ i.2.1) at hadj
    rcases hadj.2 with he | he
    · exact (hcov _ he).1
    · exact (hcov _ he).2
  refine ⟨c, ?_⟩
  intro u v p _ huv heq
  obtain ⟨S, hu⟩ := hc u (covered p huv)
  obtain ⟨T, hv⟩ := hc v (covered p.reverse huv.symm)
  obtain ⟨-, hs, hr⟩ := hrow _ hu
  have hout : v.val ∉ S := fun hin => huv (Fin.ext ((hr _ hv).1
    (congrArg Fin.val heq.symm) hin).symm)
  obtain ⟨d, hd, ha, hb⟩ := p.exists_boundary_dart {w | w.val ∈ S} hs hout
  have hadj := d.adj
  change _ ∧ ((d.fst.val, d.snd.val) ∈ i.2.1 ∨ (d.snd.val, d.fst.val) ∈ i.2.1) at hadj
  have ht : Touches i.2.1 S d.snd.val := by
    rcases hadj.2 with he | he
    · exact ⟨_, he, .inr ⟨rfl, ha⟩⟩
    · exact ⟨_, he, .inl ⟨rfl, ha⟩⟩
  obtain ⟨_, hw⟩ := hc d.snd (covered d.adj.symm.toWalk d.adj.symm.ne)
  exact ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd, ((hr _ hw).2 ht).resolve_left hb⟩

private def ends (i : GraphColoringInstance) : List (Fin i.1) :=
  (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).filterMap fun a =>
    if h : a < i.1 then some ⟨a, h⟩ else none

private def LowWalk {i : GraphColoringInstance} (c : Fin i.1 → Fin i.2.2) (u v : Fin i.1) : Prop :=
  ∃ p : (Graph i).Walk u v, ∀ w ∈ p.support, c w ≤ c u

open Classical in
private noncomputable def region {i : GraphColoringInstance} (c : Fin i.1 → Fin i.2.2)
    (u : Fin i.1) : List ℕ :=
  ((ends i).filter fun v => decide (LowWalk (i := i) c u v)).map Fin.val

private theorem mem_region {i : GraphColoringInstance} {c : Fin i.1 → Fin i.2.2}
    {u v : Fin i.1} (hv : v ∈ ends i) :
    v.val ∈ region (i := i) c u ↔ LowWalk (i := i) c u v := by
  simp [region, List.mem_map, Fin.val_inj, hv]

private noncomputable def rows {i : GraphColoringInstance} (c : Fin i.1 → Fin i.2.2) : List Row :=
  (ends i).map fun u => (u.val, (c u).val, region (i := i) c u)

private theorem checks_complete {i : GraphColoringInstance} (hw : WellFormed i)
    {c : Fin i.1 → Fin i.2.2} (hc : IsVertexRanking (Graph i) c) : Checks i (rows (i := i) c) := by
  classical
  refine ⟨hw.2.1, not_lt.mpr hw.2.2, ?_, ?_⟩
  · have cover (a : ℕ) (ha : a < i.1) (hm : a ∈ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) :
        Covers (rows (i := i) c) a := by
      have h : (⟨a, ha⟩ : Fin i.1) ∈ ends i := List.mem_filterMap.mpr ⟨a, hm, by simp [ha]⟩
      exact ⟨_, List.mem_map_of_mem (f := fun u : Fin i.1 =>
        (u.val, (c u).val, region (i := i) c u)) h, rfl⟩
    intro e he
    obtain ⟨ha, hb, -⟩ := hw.1.2 e he
    exact ⟨cover _ ha (List.mem_append_left _ (List.mem_map_of_mem he)),
      cover _ hb (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  · intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    refine ⟨(c u).isLt, (mem_region hu).2 ⟨.nil, by simp⟩, ?_⟩
    intro s hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    dsimp only
    constructor
    · intro heq hin
      obtain ⟨p, hp⟩ := (mem_region hv).1 hin
      by_contra hne
      obtain ⟨w, hw', hlt⟩ := hc p.bypass p.bypass_isPath
        (fun h => hne (congrArg Fin.val h.symm)) (Fin.ext heq.symm)
      exact hlt.not_ge (hp w (p.support_bypass_subset_support hw'))
    · rintro ⟨⟨a, b⟩, he, hab⟩
      by_cases hlt : c u < c v
      · exact .inr hlt
      left
      apply (mem_region hv).2
      have step (z : ℕ) (hz : z ∈ region (i := i) c u)
          (hedge : (z, v.val) ∈ i.2.1 ∨ (v.val, z) ∈ i.2.1) : LowWalk (i := i) c u v := by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        obtain ⟨p, hp⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
        by_cases htv : t = v
        · exact htv ▸ (show LowWalk (i := i) c u t from ⟨p, hp⟩)
        have hadj : (Graph i).Adj t v := ⟨htv, hedge⟩
        refine ⟨p.concat hadj, ?_⟩
        intro w hw'
        simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hm | rfl
        · exact hp w hm
        · exact not_lt.mp hlt
      dsimp only at hab
      rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact step _ hb (.inr he)
      · exact step _ ha (.inl he)

/-! ### Certified tests on decoded records

A field extractor only has to return *some* encoding of the requested value. In particular,
we compare decoded numbers, not their bit strings. Each nested loop takes the previous
context and its current row as a pair.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- Bit strings used for field extraction and testing. -/
abbrev Bits := List Bool

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A field is extractable in polynomial time on any successfully decoded input. The output
need only decode to the field value. -/
def Field (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → bitDecode (F x) = some (f a)

/-- A predicate has a polynomial-time Boolean test correct on all successful decodings. -/
def Test (P : α → Prop) : Prop :=
  ∃ T : Bits → Bool, IsPolyTime T ∧ ∀ x a, bitDecode x = some a → (T x = true ↔ P a)

/-- The input itself is an extractable field. -/
theorem Field.self : Field (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Field.zero : Field (fun _ : α => (0 : ℕ)) :=
  ⟨_, polyConst [], fun _ _ _ => rfl⟩

/-- The first component of an extractable pair is extractable. -/
theorem Field.fst {f : α → β × γ} (h : Field f) : Field (fun a => (f a).1) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun x a hx => (decode_pair_fields (hf x a hx)).1⟩

/-- The second component of an extractable pair is extractable. -/
theorem Field.snd {f : α → β × γ} (h : Field f) : Field (fun a => (f a).2) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun x a hx => (decode_pair_fields (hf x a hx)).2⟩

/-- An extractable field stays extractable when a second input is appended. -/
theorem Field.lift {f : α → β} (h : Field f) : Field (fun a : α × γ => f a.1) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hp, fun _ _ hx => hf _ _ (decode_pair_fields hx).1⟩

/-- Strict order on extractable natural numbers is testable. -/
theorem Field.lt {f g : α → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a < g a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  refine ⟨_, polyNatLt hp hq, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf x a hx), Option.some.inj (hg x a hx)]

/-- Equality of extractable natural numbers is testable. -/
theorem Field.eq {f g : α → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a = g a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  refine ⟨_, polyNatEq hp hq, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf x a hx), Option.some.inj (hg x a hx)]

variable {P Q : α → Prop}

/-- Conjunction preserves polynomial-time testability. -/
theorem Test.and (h : Test P) (k : Test Q) : Test (fun a => P a ∧ Q a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  exact ⟨_, combine Bool.and hp hq, fun x a hx => by rw [Bool.and_eq_true, hf x a hx, hg x a hx]⟩

/-- Disjunction preserves polynomial-time testability. -/
theorem Test.or (h : Test P) (k : Test Q) : Test (fun a => P a ∨ Q a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  exact ⟨_, combine Bool.or hp hq, fun x a hx => by rw [Bool.or_eq_true, hf x a hx, hg x a hx]⟩

/-- Negation preserves polynomial-time testability. -/
theorem Test.not (h : Test P) : Test (fun a => ¬ P a) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, polyNotB hp, fun x a hx => by simp [← hf x a hx]⟩

/-- Implication between testable predicates is testable. -/
theorem Test.imp (h : Test P) (k : Test Q) : Test (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using h.not.or k

/-- Framing one successfully decoded input before another yields a decoding of the pair. -/
theorem decode_pack {x y : Bits} {a : α} {b : β} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, ha, hb]

/-- Existential quantification of a test over an extractable list is testable. -/
theorem Field.any {f : α → List β} (h : Field f) {R : α × β → Prop} (k : Test R) :
    Test (fun a => ∃ b ∈ f a, R (a, b)) := by
  classical
  obtain ⟨F, hp, hf⟩ := h
  obtain ⟨T, hq, ht⟩ := k
  let U (x y : Bits) := T (delimit x ++ y)
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := U) ((polyPack polyFirstFrame polyAfterFrame).comp hq) hi hp, ?_⟩
  intro x a hx
  have hu (y : Bits) (b : β) (hy : bitDecode y = some b) : U x y = decide (R (a, b)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ht _ _ (decode_pack hx hy)
  rw [anyF_decode (hf x a hx) hu, List.any_eq_true]
  simp only [decide_eq_true_eq]

/-- Universal quantification of a test over an extractable list is testable. -/
theorem Field.all {f : α → List β} (h : Field f) {R : α × β → Prop} (k : Test R) :
    Test (fun a => ∀ b ∈ f a, R (a, b)) := by
  simpa only [not_exists, not_and, not_not] using (h.any k.not).not

/-- Membership of an extractable natural number in an extractable list is testable. -/
theorem Field.mem {v : α → ℕ} {S : α → List ℕ} (hv : Field v) (hs : Field S) :
    Test (fun a => v a ∈ S a) := by
  have t : Field (fun p : α × ℕ => p) := Field.self
  simpa using hs.any (t.snd.eq hv.lift)

private theorem testCovers {C : α → List Row} {v : α → ℕ} (hc : Field C) (hv : Field v) :
    Test (fun a => Covers (C a) (v a)) := by
  have t : Field (fun p : α × Row => p) := Field.self
  exact hc.any (t.snd.fst.eq hv.lift)

private theorem testTouches {E : α → List (ℕ × ℕ)} {S : α → List ℕ} {v : α → ℕ}
    (he : Field E) (hs : Field S) (hv : Field v) : Test (fun a => Touches (E a) (S a) (v a)) := by
  have t : Field (fun p : α × (ℕ × ℕ) => p) := Field.self
  have x := t.snd.fst
  have y := t.snd.snd
  exact he.any (((x.eq hv.lift).and (y.mem hs.lift)).or ((y.eq hv.lift).and (x.mem hs.lift)))

end Tests

private theorem testChecks : Test (fun q : GraphColoringInstance × List Row => Checks q.1 q.2) := by
  have t : Field (fun q : GraphColoringInstance × List Row => q) := Field.self
  have e : Field (fun q : (GraphColoringInstance × List Row) × (ℕ × ℕ) => q) := Field.self
  have r : Field (fun q : (GraphColoringInstance × List Row) × Row => q) := Field.self
  have s : Field (fun q : ((GraphColoringInstance × List Row) × Row) × Row => q) := Field.self
  have k := t.fst.snd.snd
  have a := s.fst.snd
  have b := s.snd
  have sep := (b.snd.fst.eq a.snd.fst).imp ((b.fst.mem a.snd.snd).imp (b.fst.eq a.fst))
  have cut := (testTouches s.fst.fst.fst.snd.fst a.snd.snd b.fst).imp
    ((b.fst.mem a.snd.snd).or (a.snd.fst.lt b.snd.fst))
  have rowsOk := t.snd.all ((r.snd.snd.fst.lt r.fst.fst.snd.snd).and
    ((r.snd.fst.mem r.snd.snd.snd).and (r.fst.snd.all (sep.and cut))))
  have edgesOk := t.fst.snd.fst.all ((testCovers e.fst.snd e.snd.fst).and
    (testCovers e.fst.snd e.snd.snd))
  exact (Field.zero.lt k).and ((t.fst.fst.lt k).not.and (edgesOk.and rowsOk))

/-! ### Size and verification on the actual bit strings -/

-- Binary labels have at most the width of the vertex count. The number of rows and the
-- number of labels in each region are bounded by twice the number of edges, not by `i.1`.
private theorem rows_length {x : Bits} {i : GraphColoringInstance} (hx : bitDecode x = some i)
    (hk : i.2.2 ≤ i.1) (c : Fin i.1 → Fin i.2.2) :
    (bitEncode (rows (i := i) c)).length ≤ 2 * x.length * (20 * (x.length + 1) ^ 2 + 1) := by
  have hn : i.1.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  have he : (ends i).length ≤ 2 * x.length := by
    apply (List.length_filterMap_le _ _).trans
    rw [List.length_append, List.length_map, List.length_map]
    have : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    omega
  let row := fun u : Fin i.1 => (u.val, (c u).val, region (i := i) c u)
  have short (u : Fin i.1) : (bitEncode (row u)).length ≤ 10 * (x.length + 1) ^ 2 := by
    have hu := (Nat.size_le_size u.isLt.le).trans hn
    have hcu := (Nat.size_le_size ((c u).isLt.le.trans hk)).trans hn
    have hs : (region (i := i) c u).length ≤ 2 * x.length := by
      rw [region, List.length_map]
      exact (List.length_filter_le _ _).trans he
    have hb := list_nat_encode_length_le (region (i := i) c u) (x.length + 1) (by
      intro a ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact (Nat.size_le_size v.isLt.le).trans hn)
    have hl := hb.trans (Nat.mul_le_mul_right _ hs)
    change (delimit (bitEncode u.val) ++ (delimit (bitEncode (c u).val) ++
      bitEncode (region (i := i) c u))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  suffices ∀ l : List (Fin i.1), (bitEncode (l.map row)).length ≤
      l.length * (20 * (x.length + 1) ^ 2 + 1) from
    (this (ends i)).trans (Nat.mul_le_mul_right _ he)
  intro l
  induction l with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons v l ih =>
    change (delimit (bitEncode (row v)) ++ bitEncode (l.map row)).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := short v
    omega

open GraphColoring.Verification (gcCheck isPolyTime_gcCheck graphColoringDec_iff eval_witnessBound)

-- A ranking is a proper coloring, as witnessed by the path of length one on each edge.
private theorem proper {i : GraphColoringInstance} (hf : VertexRankingFeasible i) :
    GraphColoring.GraphColoringFeasible i := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v h heq
  obtain ⟨w, hw, hlt⟩ := hc h.toWalk h.isPath_toWalk h.ne heq
  change w ∈ [u, v] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp [heq] at hlt

-- The first frame supplies the coloring certificate. The remaining frames supply the rows.
private def verify (T : Bits → Bool) (q : Bits × Bits) : Bool :=
  gcCheck q.1 (firstFrame q.2) && (bitDecode (α := List Row) (afterFrame q.2)).isSome &&
    T (delimit q.1 ++ afterFrame q.2)

private theorem polyVerify {T : Bits → Bool} (hT : IsPolyTime T) : IsPolyTime (verify T) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hc : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
  have hg := (StreamScan.polyPair hx (hw.comp polyFirstFrame)).comp isPolyTime_gcCheck
  have hr := hw.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and hg (hc _ hr)) ((polyPack hx hr).comp hT)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **VERTEX RANKING (TREE-DEPTH) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem vertexRanking_mem_NP : vertexRankingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨T, hT, spec⟩ := testChecks
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 3, verify T, polyVerify hT, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [vertexRankingDec, hx, verify, gcCheck]
  | some i =>
    simp only [vertexRankingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, c, hc⟩
      have hg : GraphColoring.graphColoringDec x = true := by
        simp only [GraphColoring.graphColoringDec, hx, decide_eq_true_eq]
        exact ⟨hw.1, proper ⟨c, hc⟩⟩
      obtain ⟨w, hwlen, hgc⟩ := (graphColoringDec_iff x).mp hg
      refine ⟨delimit w ++ bitEncode (rows (i := i) c), ?_, ?_⟩
      · rw [eval_witnessBound] at hwlen
        have := rows_length hx hw.2.2 c
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith [Nat.zero_le (x.length ^ 3)]
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, hgc, bitDecode_bitEncode,
          Option.isSome_some, Bool.true_and]
        exact (spec _ _ (decode_pack hx (bitDecode_bitEncode _))).mpr (checks_complete hw hc)
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
      obtain ⟨⟨hg, C, hC⟩, ht⟩ := hv
      have h := (spec _ _ (decode_pack hx hC)).mp ht
      have hwell : GraphColoring.WellFormed i := by
        unfold gcCheck at hg
        rw [hx] at hg
        cases hd : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
        | none => simp [hd] at hg
        | some cs =>
          rw [hd] at hg
          exact (GraphColoring.Verification.sound hg).1
      exact ⟨⟨hwell, h.1, not_lt.mp h.2.1⟩, checks_sound h⟩

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
