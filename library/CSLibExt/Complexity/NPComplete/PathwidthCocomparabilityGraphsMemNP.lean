/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith

/-!
# PATHWIDTH on cocomparability graphs is in NP

With a binary vertex count, the graph can have exponentially many isolated vertices. The
certificate uses a colouring for edge-list validity, a list of endpoints, a strict order on
those endpoints for the complement, and sparse bags for the width bound. The verifier scans
lists of frames rather than iterating up to the vertex count or the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PathwidthChordalGraphs (Graph PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PathwidthBagCertificates ClosureCertificatesRaw
open MaximumLeafSpanningTree (inListRaw pairEqRaw)

private abbrev Certificate := List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)

/- `a` and `b` form a pair of `L`, in either order. -/
private def joined (L : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ L) || decide ((b, a) ∈ L)

/- `V` holds both ends of every edge, `P` is irreflexive and transitive, and two distinct entries
of `V` form a pair of `P` exactly when they are not joined by an edge. -/
private def orientOK (es : List (ℕ × ℕ)) (V : List ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (es.all fun e => V.contains e.1 && V.contains e.2) &&
  (P.all fun p => !decide (p.1 = p.2)) &&
  (P.all fun p => P.all fun q => !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ P)) &&
  V.all fun a => V.all fun b => decide (a = b) || (joined es a b != joined P a b)

private theorem joined_iff {L : List (ℕ × ℕ)} {a b : ℕ} :
    joined L a b = true ↔ (a, b) ∈ L ∨ (b, a) ∈ L := by
  simp [joined]

private theorem bool_ne_iff {x y : Bool} (h : x ≠ y) : x = true ↔ ¬y = true := by
  revert h
  cases x <;> cases y <;> decide

/-! ### The orientation of the complement -/

private theorem isComparabilityGraph_of_orientOK {n K : ℕ} {es : List (ℕ × ℕ)} {V : List ℕ}
    {P : List (ℕ × ℕ)} (h : orientOK es V P = true) :
    ComparabilityGraphSandwich.IsComparabilityGraph (Graph (n, es, K))ᶜ := by
  simp only [orientOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨hcov, hirr⟩, htr⟩, hV⟩ := h
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Fin n → Prop, ∀ u v, r u v ↔
      (u.val ∈ V ∧ v.val ∈ V ∧ (u.val, v.val) ∈ P) ∨ (u.val ∈ V ∧ v.val ∉ V) ∨
        (u.val ∉ V ∧ v.val ∉ V ∧ u < v) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have irr (u : Fin n) : ¬r u u := by
    intro h
    rcases (hr u u).1 h with ⟨-, -, hp⟩ | ⟨h₁, h₂⟩ | ⟨-, -, h⟩
    exacts [hirr _ hp rfl, h₂ h₁, lt_irrefl u h]
  have tr (a b c : Fin n) (hab : r a b) (hbc : r b c) : r a c := by
    rw [hr] at hab hbc ⊢
    rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ <;>
      rcases hbc with ⟨hb', hc, hbc⟩ | ⟨hb', hc⟩ | ⟨hb', hc, hbc⟩
    · exact Or.inl ⟨ha, hc, (htr _ hab _ hbc).resolve_left (not_not.mpr rfl)⟩
    · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · exact absurd hb hb'
    · exact absurd hb' hb
    · exact absurd hb' hb
    · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · exact absurd hb' hb
    · exact absurd hb' hb
    · exact Or.inr (Or.inr ⟨ha, hc, hab.trans hbc⟩)
  refine ⟨r, { irrefl := irr, trans := tr }, fun u v => ?_⟩
  rw [SimpleGraph.compl_adj, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  by_cases huv : u = v
  · subst huv
    exact ⟨fun h => absurd rfl h.1, fun h => (h.elim (irr u) (irr u)).elim⟩
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rw [hr, hr]
  by_cases hu : u.val ∈ V <;> by_cases hv : v.val ∈ V
  · have h' := bool_ne_iff ((hV _ hu _ hv).resolve_left hne)
    rw [joined_iff, joined_iff] at h'
    constructor
    · rintro ⟨-, hn⟩
      have hnot : ¬((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := fun h => hn ⟨huv, h⟩
      rcases not_not.mp (mt h'.2 hnot) with h | h
      · exact Or.inl (Or.inl ⟨hu, hv, h⟩)
      · exact Or.inr (Or.inl ⟨hv, hu, h⟩)
    · rintro (h | h)
      · rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact ⟨huv, fun ⟨_, he⟩ => h'.1 he (Or.inl h)⟩
        · exact absurd hv h
        · exact absurd hu h
      · rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact ⟨huv, fun ⟨_, he⟩ => h'.1 he (Or.inr h)⟩
        · exact absurd hu h
        · exact absurd hv h
  · refine ⟨fun _ => Or.inl (Or.inr (Or.inl ⟨hu, hv⟩)), fun _ => ⟨huv, fun ⟨_, he⟩ => ?_⟩⟩
    rcases he with h | h
    exacts [hv (hcov _ h).2, hv (hcov _ h).1]
  · refine ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨hv, hu⟩)), fun _ => ⟨huv, fun ⟨_, he⟩ => ?_⟩⟩
    rcases he with h | h
    exacts [hu (hcov _ h).1, hu (hcov _ h).2]
  · constructor
    · intro _
      rcases lt_or_gt_of_ne huv with h | h
      exacts [Or.inl (Or.inr (Or.inr ⟨hu, hv, h⟩)), Or.inr (Or.inr (Or.inr ⟨hv, hu, h⟩))]
    · intro _
      refine ⟨huv, fun ⟨_, he⟩ => ?_⟩
      rcases he with h | h
      exacts [hu (hcov _ h).1, hu (hcov _ h).2]

/- Restrict a transitive orientation of the complement to the ends of the edges. -/
private theorem exists_orientOK {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K)) :
    ∃ V : List ℕ, ∃ P : List (ℕ × ℕ), orientOK es V P = true ∧ V.length ≤ 2 * es.length ∧
      (∀ v ∈ V, v < n) ∧ P.length ≤ V.length * V.length ∧ ∀ p ∈ P, p.1 < n ∧ p.2 < n := by
  classical
  obtain ⟨⟨-, hes⟩, ⟨r, hr, hadj⟩, -⟩ := hw
  let V := es.map Prod.fst ++ es.map Prod.snd
  have hVn : ∀ v ∈ V, v < n := by
    intro v hv
    rcases List.mem_append.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exacts [(hes e he).1, (hes e he).2.1]
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ → Prop, ∀ a b, R a b ↔
      ∃ ha : a < n, ∃ hb : b < n, r ⟨a, ha⟩ ⟨b, hb⟩ :=
    ⟨_, fun _ _ => Iff.rfl⟩
  let P := (V ×ˢ V).filter fun p => decide (R p.1 p.2)
  have hP (p : ℕ × ℕ) : p ∈ P ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ R p.1 p.2 := by
    cases p
    simp only [P, List.mem_filter, List.mem_product, decide_eq_true_eq, and_assoc]
  refine ⟨V, P, ?_, by simp [V, two_mul], hVn,
    (List.length_filter_le _ _).trans_eq (List.length_product V V),
    fun p hp => ⟨hVn _ ((hP p).1 hp).1, hVn _ ((hP p).1 hp).2.1⟩⟩
  simp only [orientOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨fun e he => ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩, ?_⟩, ?_⟩, ?_⟩
  · intro p hp heq
    obtain ⟨-, -, hpr⟩ := (hP p).1 hp
    obtain ⟨ha, hb, hpr⟩ := (hR _ _).1 hpr
    have e : (⟨p.1, ha⟩ : Fin n) = ⟨p.2, hb⟩ := Fin.ext heq
    rw [e] at hpr
    exact hr.irrefl _ hpr
  · intro p hp q hq
    by_cases hpq : p.2 = q.1
    · right
      obtain ⟨hp1, -, hpr⟩ := (hP p).1 hp
      obtain ⟨-, hq2, hqr⟩ := (hP q).1 hq
      obtain ⟨ha, hb, hab⟩ := (hR _ _).1 hpr
      obtain ⟨hb', hc, hbc⟩ := (hR _ _).1 hqr
      have e : (⟨p.2, hb⟩ : Fin n) = ⟨q.1, hb'⟩ := Fin.ext hpq
      rw [e] at hab
      exact (hP _).2 ⟨hp1, hq2, (hR _ _).2 ⟨ha, hc, hr.trans _ _ _ hab hbc⟩⟩
    · exact Or.inl hpq
  · intro a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    refine Or.inr fun heq => ?_
    have hu := hVn a ha
    have hv := hVn b hb
    have hne : (⟨a, hu⟩ : Fin n) ≠ ⟨b, hv⟩ := fun h => hab (congrArg Fin.val h)
    have key := hadj ⟨a, hu⟩ ⟨b, hv⟩
    rw [SimpleGraph.compl_adj] at key
    have hE : joined es a b = true ↔ (Graph (n, es, K)).Adj ⟨a, hu⟩ ⟨b, hv⟩ := by
      rw [joined_iff, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩
    have hPj : joined P a b = true ↔ r ⟨a, hu⟩ ⟨b, hv⟩ ∨ r ⟨b, hv⟩ ⟨a, hu⟩ := by
      rw [joined_iff, hP, hP, hR, hR]
      constructor
      · rintro (⟨-, -, _, _, h⟩ | ⟨-, -, _, _, h⟩)
        exacts [Or.inl h, Or.inr h]
      · rintro (h | h)
        exacts [Or.inl ⟨ha, hb, hu, hv, h⟩, Or.inr ⟨hb, ha, hv, hu, h⟩]
    rw [heq] at hE
    by_cases hG : (Graph (n, es, K)).Adj ⟨a, hu⟩ ⟨b, hv⟩
    · exact (key.2 (hPj.1 (hE.2 hG))).2 hG
    · exact hG (hE.1 (hPj.2 (key.1 ⟨hne, hG⟩)))

/-! ### The certificate check -/

/- Check the simple edge list with `n` colours, positivity of the bound, the orientation of the
complement and the sparse bags. -/
private def check (i : PathwidthChordalGraphsInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (0 < i.2.2) &&
    orientOK i.2.1 c.2.1 c.2.2.1 && bagsOK i.2.1 i.2.2 c.2.2.2

private theorem check_sound {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, V, P, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hK⟩, ho⟩, hb⟩ := h
  exact ⟨⟨(GraphColoring.Verification.sound hok).1, isComparabilityGraph_of_orientOK ho, hK⟩,
    feasible_of_bagsOK hb⟩

private theorem check_complete {x : List Bool} {i : PathwidthChordalGraphsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 256 * (x.length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  have hes := hw.1.2
  obtain ⟨R, hR, hlen, hrow⟩ := exists_bagsOK_of_feasible (n := n) (K := K) (es := es)
    (fun e he => ⟨(hes e he).1, (hes e he).2.1, (hes e he).2.2.1⟩) hf
  obtain ⟨V, P, hVP, hVlen, hVn, hPlen, hPn⟩ := exists_orientOK hw
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have h := (GraphColoring.Graph (n, es, n)).colorable_of_fintype
    rwa [Fintype.card_fin] at h
  obtain ⟨cs, hcs, hc, hb⟩ := GraphColoring.Verification.complete
    (n := n) (K := n) (es := es) hw.1 hcol
  refine ⟨(cs, V, P, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hcs, hw.2.2⟩, hVP⟩, hR⟩
  set L := x.length with hL
  have he : es.length ≤ L := decoded_middle_list_length_le hx
  have hn : n.size ≤ L + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have hs := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at hs
    simp only [hL, List.length_append, length_delimit]
    omega
  have hcolors := GraphColoring.Verification.witness_length_le cs _ hb
  rw [hc] at hcolors
  have h₁ : (bitEncode cs).length ≤ L * (12 * L + 3) :=
    hcolors.trans (Nat.mul_le_mul he (by omega))
  have h₂ : (bitEncode V).length ≤ (2 * L) * (2 * (L + 1) + 1) :=
    (list_nat_encode_length_le V (L + 1) fun v hv =>
      (Nat.size_le_size (hVn v hv).le).trans hn).trans
        (Nat.mul_le_mul_right _ (hVlen.trans (by omega)))
  have hpair (p : ℕ × ℕ) (hp : p ∈ P) : (bitEncode p).length ≤ 4 * L + 5 := by
    have h := BinaryNatEncoding.bitEncode_pair_nat_length_le p
    have h₁ := (Nat.size_le_size (hPn p hp).1.le).trans hn
    have h₂ := (Nat.size_le_size (hPn p hp).2.le).trans hn
    omega
  have hPl : P.length ≤ (2 * L) * (2 * L) :=
    hPlen.trans (Nat.mul_le_mul (hVlen.trans (by omega)) (hVlen.trans (by omega)))
  have h₃ : (bitEncode P).length ≤ (2 * L) * (2 * L) * (2 * (4 * L + 5) + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le P _ hpair).trans (Nat.mul_le_mul_right _ hPl)
  have hbits := MinimumEquivalentDigraph.length_encode_list_le R
    (2 * L + 1 + 2 * L * (2 * (L + 1) + 1)) fun b h => by
      obtain ⟨ht, hl, hv⟩ := hrow b h
      have hs : b.1.size ≤ L := Nat.size_le.mpr ((ht.trans_le he).trans Nat.lt_two_pow_self)
      have hu := list_nat_encode_length_le b.2 (L + 1) fun v hv' =>
        (Nat.size_le_size (hv v hv').le).trans hn
      change (delimit (bitEncode b.1) ++ bitEncode b.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (by omega) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
  have h₄ := hbits.trans (Nat.mul_le_mul_right _ (hlen.trans he))
  change (delimit (bitEncode cs) ++ (delimit (bitEncode V) ++
    (delimit (bitEncode P) ++ bitEncode R))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 2), Nat.zero_le L]

/-! ### Reading the certificate on raw strings

In each nested loop the first argument is the context and the second is the current frame.
We compare decoded vertex numbers even when their input bit strings are noncanonical. -/

private abbrev Bits := List Bool

private def joinedRaw (L a b : Bits) : Bool :=
  inListRaw L (delimit a ++ b) || inListRaw L (delimit b ++ a)

/- Context `V`, frame an edge `e`. -/
private def coverRaw (V e : Bits) : Bool :=
  natMemRaw V (firstFrame e) && natMemRaw V (afterFrame e)

/- Frame a pair `p`; the context is unused. -/
private def irreflRaw (_ p : Bits) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p))

/- Context `delimit P ++ p`, frame a pair `q`. -/
private def transTwo (Pp q : Bits) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame Pp)) = decodeNat (firstFrame q)) ||
    inListRaw (firstFrame Pp) (delimit (firstFrame (afterFrame Pp)) ++ afterFrame q)

/- Context `P`, frame a pair `p`. -/
private def transOne (P p : Bits) : Bool := allF transTwo (delimit P ++ p) P

/- Context `delimit E ++ (delimit P ++ a)`, frame a vertex `b`. -/
private def compTwo (EPa b : Bits) : Bool :=
  let E := firstFrame EPa
  let P := firstFrame (afterFrame EPa)
  let a := afterFrame (afterFrame EPa)
  decide (decodeNat a = decodeNat b) || (joinedRaw E a b != joinedRaw P a b)

/- Context `delimit E ++ (delimit P ++ V)`, frame a vertex `a`. -/
private def compOne (EPV a : Bits) : Bool :=
  allF compTwo (delimit (firstFrame EPV) ++ (delimit (firstFrame (afterFrame EPV)) ++ a))
    (afterFrame (afterFrame EPV))

private def readOrient (E V P : Bits) : Bool :=
  allF coverRaw V E && allF irreflRaw [] P && allF transOne P P &&
    allF compOne (delimit E ++ (delimit P ++ V)) V

private def readCheck (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let V := firstFrame (afterFrame w)
  let P := firstFrame (afterFrame (afterFrame w))
  let R := afterFrame (afterFrame (afterFrame w))
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) (firstFrame w) &&
    decide (0 < decodeNat K) && readOrient E V P && readBags E K R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PathwidthChordalGraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && readCheck q.1 q.2

private theorem inListRaw_eq {L : Bits} {l : List (ℕ × ℕ)} (hL : bitDecode L = some l)
    (ab : Bits) :
    inListRaw L ab = decide ((decodeNat (firstFrame ab), decodeNat (afterFrame ab)) ∈ l) := by
  unfold inListRaw
  rw [anyF_decode
    (Q := fun q => decide ((decodeNat (firstFrame ab), decodeNat (afterFrame ab)) = q)) hL]
  · rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]
  · intro b q hb
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    rw [pairEqRaw, (Option.some.inj h₁ : decodeNat (firstFrame b) = q₁),
      (Option.some.inj h₂ : decodeNat (afterFrame b) = q₂), Bool.eq_iff_iff]
    simp

private theorem joinedRaw_eq {L a b : Bits} {l : List (ℕ × ℕ)} {u v : ℕ}
    (hL : bitDecode L = some l) (hu : bitDecode a = some u) (hv : bitDecode b = some v) :
    joinedRaw L a b = joined l u v := by
  simp only [joinedRaw, inListRaw_eq hL, firstFrame_delimit, afterFrame_delimit,
    (Option.some.inj hu : decodeNat a = u), (Option.some.inj hv : decodeNat b = v), joined]

private theorem readOrient_eq {E V P : Bits} {es : List (ℕ × ℕ)} {vs : List ℕ}
    {ps : List (ℕ × ℕ)} (hE : bitDecode E = some es) (hV : bitDecode V = some vs)
    (hP : bitDecode P = some ps) : readOrient E V P = orientOK es vs ps := by
  have h₁ : allF coverRaw V E = es.all fun e => vs.contains e.1 && vs.contains e.2 :=
    allF_decode hE fun e p hp => by
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      simp only [coverRaw, natMemRaw_eq hV, (Option.some.inj h₁ : decodeNat (firstFrame e) = p₁),
        (Option.some.inj h₂ : decodeNat (afterFrame e) = p₂)]
  have h₂ : allF irreflRaw [] P = ps.all fun p => !decide (p.1 = p.2) :=
    allF_decode hP fun p q hq => by
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
      simp only [irreflRaw, (Option.some.inj h₁ : decodeNat (firstFrame p) = q₁),
        (Option.some.inj h₂ : decodeNat (afterFrame p) = q₂)]
  have h₃ : allF transOne P P = ps.all fun p => ps.all fun q =>
      !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ ps) :=
    allF_decode hP fun p a ha => by
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
      unfold transOne
      refine allF_decode hP fun q b hb => ?_
      obtain ⟨b₁, b₂⟩ := b
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      simp only [transTwo, firstFrame_delimit, afterFrame_delimit, inListRaw_eq hP,
        (Option.some.inj ha₁ : decodeNat (firstFrame p) = a₁),
        (Option.some.inj ha₂ : decodeNat (afterFrame p) = a₂),
        (Option.some.inj hb₁ : decodeNat (firstFrame q) = b₁),
        (Option.some.inj hb₂ : decodeNat (afterFrame q) = b₂)]
  have h₄ : allF compOne (delimit E ++ (delimit P ++ V)) V = vs.all fun a => vs.all fun b =>
      decide (a = b) || (joined es a b != joined ps a b) :=
    allF_decode hV fun a u hu => by
      simp only [compOne, firstFrame_delimit, afterFrame_delimit]
      refine allF_decode hV fun b v hv => ?_
      simp only [compTwo, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hE hu hv,
        joinedRaw_eq hP hu hv, (Option.some.inj hu : decodeNat a = u),
        (Option.some.inj hv : decodeNat b = v)]
  simp only [readOrient, orientOK, h₁, h₂, h₃, h₄]

private theorem readCheck_eq {x w : Bits} {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : readCheck x w = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, vs, ps, rs⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hcs, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hv, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hp, hr⟩ := decode_pair_fields hw₂
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [readCheck, check, GraphColoring.Verification.gcCheck, hg, hcs, Option.some.inj hk,
    readOrient_eq he hv hp, readBags_eq he hk hr]

/-! ### Polynomial time on all inputs -/

private theorem polyInListRaw {L ab : Bits → Bits} (hL : IsPolyTime L) (hab : IsPolyTime ab) :
    IsPolyTime fun s => inListRaw (L s) (ab s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact polyAnyF (P := pairEqRaw) (combine Bool.and (polyNatEq (F.comp F) (A.comp F))
    (polyNatEq (F.comp A) (A.comp A))) hab hL

private theorem polyJoinedRaw {L a b : Bits → Bits} (hL : IsPolyTime L) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => joinedRaw (L s) (a s) (b s) :=
  combine Bool.or (polyInListRaw hL (polyPack ha hb)) (polyInListRaw hL (polyPack hb ha))

private theorem polyReadOrient {E V P : Bits → Bits} (he : IsPolyTime E) (hv : IsPolyTime V)
    (hp : IsPolyTime P) : IsPolyTime fun s => readOrient (E s) (V s) (P s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hcov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatMemRaw F (A.comp F)) (polyNatMemRaw F (A.comp A))
  have hirr : IsPolyTime fun s => irreflRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq (A.comp F) (A.comp A))
  have htwo : IsPolyTime fun s => transTwo (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((F.comp A).comp A) (A.comp F)))
      (polyInListRaw (F.comp F) (polyPack ((F.comp A).comp F) (A.comp A)))
  have hone : IsPolyTime fun s => transOne (firstFrame s) (afterFrame s) :=
    polyAllF htwo (polyPack F A) F
  have hctwo : IsPolyTime fun s => compTwo (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((F.comp A).comp A) A)
      (combine (fun x y => x != y) (polyJoinedRaw (F.comp F) ((F.comp A).comp A) A)
        (polyJoinedRaw ((F.comp A).comp F) ((F.comp A).comp A) A))
  have hcone : IsPolyTime fun s => compOne (firstFrame s) (afterFrame s) :=
    polyAllF hctwo (polyPack (F.comp F) (polyPack ((F.comp A).comp F) A)) ((F.comp A).comp A)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hcov hv he) (polyAllF hirr (const []) hp)) (polyAllF hone hp hp))
    (polyAllF hcone (polyPack he (polyPack hp hv)) hv)

private theorem polyReadCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => readCheck (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hN := hx.comp F
  have hE := (hx.comp A).comp F
  have hK := (hx.comp A).comp A
  have hV := (hw.comp A).comp F
  have hP := ((hw.comp A).comp A).comp F
  have hR := ((hw.comp A).comp A).comp A
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hgraph := polyPack hN (polyPack hE hN)
  have hgc := (StreamScan.polyPair hgraph (hw.comp F)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and hgc (polyNatLt (const []) hK))
    (polyReadOrient hE hV hP)) (polyReadBags hE hK hR)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have hi : PolyDecodable PathwidthChordalGraphsInstance :=
    polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod pairs (polyDecodable_prod (polyDecodable_list nat)
      (polyDecodable_prod pairs
        (polyDecodable_list (polyDecodable_prod nat (polyDecodable_list nat)))))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyReadCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **PATHWIDTH OF COCOMPARABILITY GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pathwidthCocomparabilityGraphs_mem_NP :
    pathwidthCocomparabilityGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none => simp [pathwidthCocomparabilityGraphsDec, hx, verify]
  | some i =>
    simp only [pathwidthCocomparabilityGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      simp [verify, hx, readCheck_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (c := c)
        rwa [← readCheck_eq hx hw, ← show verify (x, w) = readCheck x w by simp [verify, hx, hw]]

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs
