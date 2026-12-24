/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PolarityDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-! # Polarity of claw-free graphs belongs to NP -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityClawFree

open MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
  (PolarityTwoKTwoCFiveFreeInstance Graph PolarityTwoKTwoCFiveFreeFeasible)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and the graph is
claw-free. -/
def WellFormed (i : PolarityTwoKTwoCFiveFreeInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsClawFree

open Classical in
/-- POLARITY OF CLAW-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def polarityClawFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PolarityTwoKTwoCFiveFreeInstance) x with
  | some i => decide (WellFormed i ∧ PolarityTwoKTwoCFiveFreeFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification (ok sound complete gcCheck isPolyTime_gcCheck witness_length_le)
open GraphColoring.Verification.Top (decode_delimit_append)
open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId)

private abbrev Certificate := List (ℕ × ℕ) × List ℕ
private abbrev Input := PolarityTwoKTwoCFiveFreeInstance × Certificate

private def ends (E : List (ℕ × ℕ)) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

private def linked (E : List (ℕ × ℕ)) :=
  (SimpleGraph.fromRel fun x y => (x, y) ∈ E).Adj

private def noClaw (E : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ ends E, ∀ x ∈ ends E, ∀ y ∈ ends E, ∀ z ∈ ends E,
    linked E c x → linked E c y → linked E c z → x ≠ y → x ≠ z → y ≠ z →
    ¬ linked E x y → ¬ linked E x z → linked E y z

private def splitOk (E : List (ℕ × ℕ)) (A : List ℕ) : Prop :=
  ∀ x ∈ ends E, ∀ y ∈ ends E, ∀ z ∈ ends E,
    (x ∈ A → y ∈ A → z ∈ A → ¬ linked E x y → ¬ linked E y z → ¬ linked E x z) ∧
    (x ∉ A → y ∉ A → z ∉ A → linked E x y → linked E y z → x ≠ z → linked E x z)

private def accepts (p : Input) : Prop :=
  ok p.1.1 p.1.1 p.1.2 p.2.1 = true ∧ noClaw p.1.2 ∧ splitOk p.1.2 p.2.2

/-! ### Correctness on decoded data -/

private theorem cluster_of_two_step {V : Type} {G : SimpleGraph V}
    (h : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z) :
    ClusterDeletion.IsClusterGraph G := by
  rintro u v huv ⟨p⟩
  induction p with
  | nil => exact (huv rfl).elim
  | @cons u v w he _ ih =>
    by_cases hvw : v = w
    · exact hvw ▸ he
    · exact h u v w he (ih hvw) huv

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem linked_iff {x y : Fin n} :
    linked E x.val y.val ↔ (Graph (n, E)).Adj x y := by
  change _ ↔ x ≠ y ∧ ((x.val, y.val) ∈ E ∨ (y.val, x.val) ∈ E)
  simp only [linked, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private theorem mem_ends {x y : Fin n} (h : (Graph (n, E)).Adj x y) : x.val ∈ ends E := by
  rcases (linked_iff.mpr h).2 with hxy | hyx
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hxy, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hyx, rfl⟩)

private theorem check_sound {cs : List (ℕ × ℕ)} {A : List ℕ} (h : accepts ((n, E), cs, A)) :
    WellFormed (n, E) ∧ PolarityTwoKTwoCFiveFreeFeasible (n, E) := by
  obtain ⟨hok, hc, hs⟩ := h
  let S : Set (Fin n) := {x | x.val ∈ ends E ∧ x.val ∈ A}
  refine ⟨⟨(sound hok).1, ?_⟩, S, ⟨?_⟩, cluster_of_two_step ?_⟩
  · rintro ⟨c, x, y, z, -, -, -, hxy, hxz, hyz, hx, hy, hz, h₁, h₂, h₃⟩
    exact h₃ (linked_iff.mp (hc _ (mem_ends hx) _ (mem_ends hx.symm) _ (mem_ends hy.symm)
      _ (mem_ends hz.symm) (linked_iff.mpr hx) (linked_iff.mpr hy) (linked_iff.mpr hz)
      (mt Fin.ext hxy) (mt Fin.ext hxz) (mt Fin.ext hyz) (mt linked_iff.mp h₁)
      (mt linked_iff.mp h₂)))
  · intro x y z hxy hyz hxz
    exact (hs _ x.property.1 _ y.property.1 _ z.property.1).1 x.property.2 y.property.2
      z.property.2 (mt linked_iff.mp hxy) (mt linked_iff.mp hyz) (linked_iff.mpr hxz)
  · intro x y z hxy hyz hxz
    have hx := mem_ends (E := E) (x := x.val) (y := y.val) hxy
    have hy := mem_ends (E := E) (x := y.val) (y := z.val) hyz
    have hz := mem_ends (E := E) (x := z.val) (y := y.val) hyz.symm
    exact linked_iff.mp ((hs _ hx _ hy _ hz).2 (fun h => x.property ⟨hx, h⟩)
      (fun h => y.property ⟨hy, h⟩) (fun h => z.property ⟨hz, h⟩)
      (linked_iff.mpr hxy) (linked_iff.mpr hyz) (mt (fun e => Subtype.ext (Fin.ext e)) hxz))

private theorem end_lt (hw : WellFormed (n, E)) (x : ℕ) (hx : x ∈ ends E) : x < n := by
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  · exact (hw.1.2 e he).1
  · exact (hw.1.2 e he).2.1

private theorem check_complete (hw : WellFormed (n, E))
    (hp : PolarityTwoKTwoCFiveFreeFeasible (n, E)) :
    ∃ cs A, accepts ((n, E), cs, A) ∧ cs.length = E.length ∧
      (∀ c ∈ cs, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) ∧ List.Sublist A (ends E) := by
  classical
  obtain ⟨S, hS, hT⟩ := hp
  obtain ⟨cs, hok, hlen, hcs⟩ := complete (n := n) (es := E) (K := n) hw.1 (by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype)
  let A := (ends E).filter fun x => decide (∃ v : Fin n, v.val = x ∧ v ∈ S)
  have hm (x : Fin n) (hx : x.val ∈ ends E) : x.val ∈ A ↔ x ∈ S := by
    simp [A, hx, Fin.val_inj]
  refine ⟨cs, A, ⟨hok, ?_, ?_⟩, hlen, hcs, List.filter_sublist⟩
  · intro c hc x hx y hy z hz hcx hcy hcz hxy hxz hyz h₁ h₂
    by_contra h₃
    apply hw.2
    refine ⟨⟨c, end_lt hw c hc⟩, ⟨x, end_lt hw x hx⟩, ⟨y, end_lt hw y hy⟩,
      ⟨z, end_lt hw z hz⟩, ?_, ?_, ?_, ?_, ?_, ?_, linked_iff.mp hcx, linked_iff.mp hcy,
      linked_iff.mp hcz, mt linked_iff.mpr h₁, mt linked_iff.mpr h₂, mt linked_iff.mpr h₃⟩
    all_goals simp only [ne_eq, Fin.mk.injEq]
    exacts [hcx.1, hcy.1, hcz.1, hxy, hxz, hyz]
  · intro x hx y hy z hz
    let u : Fin n := ⟨x, end_lt hw x hx⟩
    let v : Fin n := ⟨y, end_lt hw y hy⟩
    let w : Fin n := ⟨z, end_lt hw z hz⟩
    rw [hm u hx, hm v hy, hm w hz]
    constructor
    · intro hu hv hw huv hvw huw
      exact hS.trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (mt linked_iff.mpr huv) (mt linked_iff.mpr hvw)
        (linked_iff.mp huw)
    · intro hu hv hw huv hvw huw
      have h₁ : ((Graph (n, E)).induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := linked_iff.mp huv
      have h₂ : ((Graph (n, E)).induce Sᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ := linked_iff.mp hvw
      exact linked_iff.mpr (hT _ _ (fun e => huw (congrArg (fun a : ↥(Sᶜ) => a.val.val) e))
        (h₁.reachable.trans h₂.reachable))

/-! ### Polynomial tests on decoded fields -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem readPair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨_, hr, he⟩ := hf
  obtain ⟨_, ht, hd⟩ := hg
  refine ⟨_, polyPack hr ht, fun s a h => ?_⟩
  rw [decode_delimit_append, he s a h, hd s a h]
  rfl

private theorem testNot {P : α → Prop} (hp : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨_, ht, he⟩ := hp
  refine ⟨_, polyNotB ht, fun s a h => ?_⟩
  simp [← he s a h]

private theorem testMember {L : α → List ℕ} {f : α → ℕ} (hl : Reads L) (hf : Reads f) :
    Tests fun a => f a ∈ L a := by
  simpa using hl.ex (p := fun a b => b = f a) (readsId.snd.eq hf.up)

private theorem testEdge {L : α → List (ℕ × ℕ)} {x y : α → ℕ} (hl : Reads L) (hx : Reads x)
    (hy : Reads y) : Tests fun a => linked (L a) (x a) (y a) := by
  have listed {u v : α → ℕ} (hu : Reads u) (hv : Reads v) :
      Tests fun a => (u a, v a) ∈ L a := by
    have e := (readsId (α := α × (ℕ × ℕ))).snd
    have pair : Tests fun p : α × (ℕ × ℕ) => p.2 = (u p.1, v p.1) := by
      simp only [Prod.ext_iff]
      exact (e.fst.eq hu.up).and (e.snd.eq hv.up)
    simpa using hl.ex (p := fun a b => b = (u a, v a)) pair
  exact (testNot (hx.eq hy)).and ((listed hx hy).or (listed hy hx))

-- Test the body once for each projection of each edge, keeping the outer context.
private theorem testOnEnds {L : α → List (ℕ × ℕ)} {P : α → ℕ → Prop} (hl : Reads L)
    (hp : Tests fun p : α × ℕ => P p.1 p.2) : Tests fun a => ∀ b ∈ ends (L a), P a b := by
  have side {f : ℕ × ℕ → ℕ} (hf : Reads fun p : α × (ℕ × ℕ) => f p.2) :
      Tests fun a => ∀ e ∈ L a, P a (f e) := by
    apply hl.all
    obtain ⟨_, hr, he⟩ := readPair readsId.fst hf
    obtain ⟨_, ht, hd⟩ := hp
    exact ⟨_, hr.comp ht, fun s a h => hd _ _ (he s a h)⟩
  have h := (side (f := Prod.fst) readsId.snd.fst).and (side (f := Prod.snd) readsId.snd.snd)
  simpa only [ends, List.forall_mem_append, List.forall_mem_map] using h

private theorem checkClaw {L : α → List (ℕ × ℕ)} (hl : Reads L) : Tests fun a => noClaw (L a) := by
  unfold noClaw
  apply testOnEnds hl
  apply testOnEnds hl.up
  apply testOnEnds hl.up.up
  apply testOnEnds hl.up.up.up
  have h := readsId (α := (((α × ℕ) × ℕ) × ℕ) × ℕ)
  have he : Reads fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => L p.1.1.1.1 := hl.up.up.up.up
  have hc := h.fst.fst.fst.snd
  have hx := h.fst.fst.snd
  have hy := h.fst.snd
  have hz := h.snd
  simp only [imp_iff_not_or, ne_eq, not_not]
  apply (testNot (testEdge he hc hx)).or
  apply (testNot (testEdge he hc hy)).or
  apply (testNot (testEdge he hc hz)).or
  apply (hx.eq hy).or
  apply (hx.eq hz).or
  apply (hy.eq hz).or
  exact (testEdge he hx hy).or ((testEdge he hx hz).or (testEdge he hy hz))

private theorem checkSplit {L : α → List (ℕ × ℕ)} {A : α → List ℕ} (hl : Reads L) (ha : Reads A) :
    Tests fun a => splitOk (L a) (A a) := by
  unfold splitOk
  apply testOnEnds hl
  apply testOnEnds hl.up
  apply testOnEnds hl.up.up
  have h := readsId (α := ((α × ℕ) × ℕ) × ℕ)
  have hx := h.fst.fst.snd
  have hy := h.fst.snd
  have hz := h.snd
  have hu := testMember ha.up.up.up hx
  have hv := testMember ha.up.up.up hy
  have hw := testMember ha.up.up.up hz
  have huv := testEdge hl.up.up.up hx hy
  have hvw := testEdge hl.up.up.up hy hz
  have huw := testEdge hl.up.up.up hx hz
  simp only [imp_iff_not_or, ne_eq, not_not]
  exact ((testNot hu).or ((testNot hv).or ((testNot hw).or (huv.or (hvw.or (testNot huw)))))).and
    (hu.or (hv.or (hw.or ((testNot huv).or ((testNot hvw).or ((hx.eq hz).or huw))))))

end

private theorem checkColor : Tests (fun p : Input => ok p.1.1 p.1.1 p.1.2 p.2.1 = true) := by
  have h := readsId (α := Input)
  obtain ⟨r, hr, he⟩ := readPair h.fst.fst (readPair h.fst.snd h.fst.fst)
  obtain ⟨t, ht, hd⟩ := h.snd.fst
  refine ⟨_, (StreamScan.polyPair hr ht).comp isPolyTime_gcCheck, fun s p hp => ?_⟩
  change gcCheck (r s) (t s) = true ↔ _
  rw [gcCheck, he s p hp, hd s p hp]

private theorem checkAccepts : Tests accepts := by
  have h := readsId (α := Input)
  exact checkColor.and ((checkClaw h.fst.snd).and (checkSplit h.fst.snd h.snd.snd))

/-! ### The bit-string verifier and its certificate bound -/

private theorem verifier (test : Tests accepts) :
    ∃ v : List Bool × List Bool → Bool, IsPolyTime v ∧
    ∀ x w, v (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts (i, c) := by
  obtain ⟨t, ht, he⟩ := test
  let v := fun q : List Bool × List Bool => (bitDecode (α := PolarityTwoKTwoCFiveFreeInstance)
    q.1).isSome && (bitDecode (α := Certificate) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hE := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have hi := polyDecodable_prod polyDecodable_nat hE
    have hc := polyDecodable_prod hE (polyDecodable_list polyDecodable_nat)
    have hp := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp ht)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hp fun q => ?_
    obtain ⟨x, w⟩ := q
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, v]
  · intro x w
    cases hi : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) x with
    | none => simp [v, hi]
    | some i =>
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [v, hc]
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [decode_delimit_append, hi, hc]
          rfl
        simp [v, hi, hc, he _ _ h]

private theorem certificate_bound {x : List Bool} (hx : bitDecode x = some (n, E))
    (hw : WellFormed (n, E)) {cs : List (ℕ × ℕ)} {A : List ℕ} (hlen : cs.length = E.length)
    (hcs : ∀ c ∈ cs, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) (ha : List.Sublist A (ends E)) :
    (bitEncode (cs, A)).length ≤ (Polynomial.C 32 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hm := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have hd : decodeNat p = n := Option.some.inj hp
    rw [← hd, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      List.length_append, length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have hv := list_nat_encode_length_le A (x.length + 1) fun a h =>
    (Nat.size_le_size (end_lt hw a (ha.subset h)).le).trans hn
  have hl := ha.length_le
  simp only [ends, List.length_append, List.length_map] at hl
  have hA := hv.trans (Nat.mul_le_mul_right _ (show A.length ≤ 2 * x.length by omega))
  have hc := witness_length_le cs (2 * E.length) hcs
  rw [hlen] at hc
  have hC := hc.trans (Nat.mul_le_mul hm (show 6 * (2 * E.length) + 3 ≤ 12 * x.length + 3 by omega))
  change (delimit (bitEncode cs) ++ bitEncode A).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **POLARITY OF CLAW-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem polarityClawFree_mem_NP :
    polarityClawFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, he⟩ := verifier checkAccepts
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) x with
  | none => simp [polarityClawFreeDec, hx, he]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [polarityClawFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hp⟩
      obtain ⟨cs, A, hok, hlen, hcs, ha⟩ := check_complete hw hp
      exact ⟨bitEncode (cs, A), certificate_bound hx hw hlen hcs ha,
        (he _ _).mpr ⟨_, _, hx, bitDecode_bitEncode _, hok⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i, ⟨cs, A⟩, hi, -, hok⟩ := (he x w).mp h
      obtain rfl := Option.some.inj (hi.symm.trans hx)
      exact check_sound hok

end MetaMathlibExt.Complexity.NPComplete.PolarityClawFree
