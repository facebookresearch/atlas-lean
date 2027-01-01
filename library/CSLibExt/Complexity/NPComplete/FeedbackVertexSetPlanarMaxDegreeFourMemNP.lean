/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFourDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage

/-!
# FEEDBACK VERTEX SET on planar graphs of maximum degree 4 belongs to NP

This module proves `feedbackVertexSetPlanarMaxDegreeFour_mem_NP`: the decision problem
`feedbackVertexSetPlanarMaxDegreeFourDec` belongs to `Cslib.Complexity.NP`. Membership is derived
here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFour

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_le_length_bitEncode)
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)
open FeedbackVertexSet (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)
open FeedbackVertexSetBipartite (Arc represents agree forest_of_arcs forest_depth)
open GraphColoring (GraphColoringInstance GraphColoringFeasible)
open ChromaticNumberPlanarMaxDegreeFour (chromaticNumberPlanarMaxDegreeFourDec
  chromaticNumberPlanarMaxDegreeFour_mem_NP)

-- The decision problem is the conjunction of two problems in NP. The first is CHROMATIC NUMBER for
-- planar graphs of maximum degree 4, asked with one color per vertex: such a coloring always
-- exists, so what remains is that the edge list is well formed and that the graph is planar with
-- every degree at most 4. The second asks for a feedback vertex set of at most `K` vertices.

/-! ### Planarity and the degree bound -/

/-- The GRAPH COLORING instance `(n, E, n)` of an instance `(n, E, K)`, or `(1, E, 1)` when `n = 0`,
since CHROMATIC NUMBER asks for at least one color. -/
private def coloringInstance (i : FeedbackVertexSetInstance) : GraphColoringInstance :=
  if i.1 = 0 then (1, i.2.1, 1) else (i.1, i.2.1, i.1)

private theorem coloringInstance_iff (i : FeedbackVertexSetInstance) :
    ChromaticNumberPlanarMaxDegreeFour.WellFormed (coloringInstance i) ∧
      GraphColoringFeasible (coloringInstance i) ↔ WellFormed i := by
  classical
  obtain ⟨n, E, K⟩ := i
  have colorable (m : ℕ) : GraphColoringFeasible (m, E, m) := by
    simpa [GraphColoringFeasible] using (GraphColoring.Graph (m, E, m)).colorable_of_fintype
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show coloringInstance (0, E, K) = (1, E, 1) from rfl]
    cases E with
    | nil =>
      exact iff_of_true ⟨⟨⟨List.nodup_nil, by simp⟩, Nat.one_pos, le_rfl, Or.inr ⟨fun _ => 0,
        Function.injective_of_subsingleton _, fun v w h => (h.ne (Subsingleton.elim _ _)).elim,
        fun v w _ _ h => (h.ne (Subsingleton.elim _ _)).elim⟩, fun v =>
          (SimpleGraph.degree_lt_card_verts v).le.trans (by simp)⟩, colorable 1⟩
        ⟨⟨List.nodup_nil, by simp⟩, Or.inl (by simp), fun v => v.elim0⟩
    | cons e E =>
      refine iff_of_false (fun h => ?_) fun h => Nat.not_lt_zero _ (h.1.2 e List.mem_cons_self).1
      have := h.1.1.2 e List.mem_cons_self
      omega
  · rw [show coloringInstance (n, E, K) = (n, E, n) from ite_eq_right hn.ne']
    exact ⟨fun ⟨⟨h, _, _, hp, hd⟩, _⟩ => ⟨h, hp, hd⟩,
      fun ⟨h, hp, hd⟩ => ⟨⟨h, hn, le_rfl, hp, hd⟩, colorable n⟩⟩

/-! ### Certificates of a feedback vertex set -/

/-- A certificate `(L, R)` of a feedback vertex set: `L` lists deleted vertices, and `R` lists arcs
`(v, p, d)`, each a vertex `v` of depth `d` with its parent `p` in the remaining forest. -/
private abbrev Certificate := List ℕ × List Arc

/-- The test of a certificate `(L, R)` for an instance `(n, E, K)`: `L` has at most `K` entries,
every pair of `E` that is an edge of the graph has an end in `L` or joins the two vertices of an arc
of `R`, and every two arcs of `R` agree (`FeedbackVertexSetBipartite.agree`). -/
private def forestTest (q : FeedbackVertexSetInstance × Certificate) : Bool :=
  !decide (q.1.2.2 < q.2.1.length) &&
  q.1.2.1.all (fun e => !decide (e.1 < q.1.1) || !decide (e.2 < q.1.1) || decide (e.1 = e.2) ||
    decide (e.1 ∈ q.2.1) || decide (e.2 ∈ q.2.1) || q.2.2.any (represents e)) &&
  q.2.2.all fun r => q.2.2.all (agree r)

private theorem polyRaw_forestTest : PolyRaw forestTest := by
  unfold forestTest represents agree
  fun_prop

private theorem forestTest_sound {i : FeedbackVertexSetInstance} {c : Certificate}
    (h : forestTest (i, c) = true) : FeedbackVertexSetFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨L, R⟩ := c
  simp only [forestTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt] at h
  obtain ⟨⟨hL, hE⟩, hR⟩ := h
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ L
  have hS : S.card ≤ L.toFinset.card := Finset.card_le_card_of_injOn Fin.val
    (fun v hv => by simpa [S] using hv) Fin.val_injective.injOn
  have notMem (v : ↥(↑Sᶜ : Set (Fin n))) : v.1.val ∉ L := by simpa [S] using v.2
  have arc (u v : ↥(↑Sᶜ : Set (Fin n))) (hne : u.1 ≠ v.1) (h : (u.1.val, v.1.val) ∈ E) :
      ∃ r ∈ R, represents (u.1.val, v.1.val) r = true := by
    simpa [notMem, Fin.val_inj, hne, u.1.isLt.not_ge, v.1.isLt.not_ge] using hE _ h
  refine ⟨S, hS.trans ((List.toFinset_card_le L).trans hL), forest_of_arcs (fun v => v.1.val)
    (Fin.val_injective.comp Subtype.val_injective) R (fun u v huv => ?_) hR⟩
  rcases huv.2 with h | h
  · exact arc u v huv.1 h
  · obtain ⟨r, hr, h⟩ := arc v u huv.1.symm h
    exact ⟨r, hr, by simpa [represents, Bool.or_comm] using h⟩

/-- For a feasible instance `(n, E, K)`, some certificate with at most `2 |E|` deleted vertices and
at most `|E|` arcs, in which every number is at most `n`, passes the test. -/
private theorem forestTest_complete {i : FeedbackVertexSetInstance}
    (h : FeedbackVertexSetFeasible i) : ∃ c : Certificate, forestTest (i, c) = true ∧
      (c.1.length ≤ 2 * i.2.1.length ∧ ∀ a ∈ c.1, a ≤ i.1) ∧
      c.2.length ≤ i.2.1.length ∧ ∀ r ∈ c.2, r.1 ≤ i.1 ∧ r.2.1 ≤ i.1 ∧ r.2.2 ≤ i.1 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hS, hforest⟩ := h
  obtain ⟨d, hd, hne, huniq⟩ := forest_depth hforest
  -- Only the deleted vertices that are ends of a pair of `E` are listed.
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let L := (S.map Fin.valEmbedding ∩ ends.toFinset).toList
  have kept {a : ℕ} (ha : a < n) (hE : a ∈ ends) (hL : a ∉ L) :
      (⟨a, ha⟩ : Fin n) ∈ (↑Sᶜ : Set (Fin n)) :=
    Finset.mem_coe.2 (Finset.mem_compl.2 fun h => hL (Finset.mem_toList.2 (Finset.mem_inter.2
      ⟨Finset.mem_map.2 ⟨_, h, rfl⟩, List.mem_toFinset.2 hE⟩)))
  -- Every remaining edge gives an arc from its deeper end.
  let Remains (e : ℕ × ℕ) : Prop := e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ e.1 ∉ L ∧ e.2 ∉ L
  let IsArc (r : Arc) : Prop := ∃ u v : ↥(↑Sᶜ : Set (Fin n)),
    ((Graph (n, E, K)).induce (↑Sᶜ : Set (Fin n))).Adj u v ∧ d v < d u ∧
      r = (u.1.val, v.1.val, d u)
  have arc : ∀ e ∈ E, Remains e → ∃ r, IsArc r ∧ represents e r = true := by
    rintro ⟨a, b⟩ he ⟨ha, hb, hab, haL, hbL⟩
    let u : ↥(↑Sᶜ : Set (Fin n)) :=
      ⟨⟨a, ha⟩, kept ha (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)) haL⟩
    let v : ↥(↑Sᶜ : Set (Fin n)) :=
      ⟨⟨b, hb⟩, kept hb (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)) hbL⟩
    have adj : ((Graph (n, E, K)).induce (↑Sᶜ : Set (Fin n))).Adj u v :=
      ⟨fun h => hab (congrArg Fin.val h), Or.inl he⟩
    rcases (hne u v adj).lt_or_gt with h | h
    · exact ⟨_, ⟨v, u, adj.symm, h, rfl⟩, by simp [represents, u, v]⟩
    · exact ⟨_, ⟨u, v, adj, h, rfl⟩, by simp [represents, u, v]⟩
  choose! f hf using arc
  let R := (E.filter fun e => Remains e).map f
  have isArc : ∀ r ∈ R, IsArc r := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    obtain ⟨he, h⟩ := List.mem_filter.1 he
    exact (hf e he (of_decide_eq_true h)).1
  refine ⟨(L, R), ?_, ⟨?_, fun a ha => ?_⟩, ?_, fun r hr => ?_⟩
  · simp only [forestTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨?_, fun e he => ?_⟩, fun r hr s hs => ?_⟩
    · rw [Finset.length_toList, not_lt]
      exact (Finset.card_le_card Finset.inter_subset_left).trans ((Finset.card_map _).le.trans hS)
    · by_cases h : Remains e
      · exact Or.inr ⟨f e, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true h⟩, rfl⟩,
          (hf e he h).2⟩
      · left
        simp only [Remains] at h
        tauto
    · obtain ⟨u, v, huv, hv, rfl⟩ := isArc r hr
      obtain ⟨w, z, hwz, hz, rfl⟩ := isArc s hs
      simp only [agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl : u = w := Subtype.ext (Fin.ext h)
        exact congrArg (fun x => x.1.val) (huniq _ _ _ huv hwz hv hz)
      · obtain rfl : v = w := Subtype.ext (Fin.ext h)
        exact hv
  · rw [Finset.length_toList]
    refine (Finset.card_le_card Finset.inter_subset_right).trans
      ((List.toFinset_card_le ends).trans ?_)
    simp [ends, two_mul]
  · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_inter.1 (Finset.mem_toList.1 ha)).1
    exact v.isLt.le
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · obtain ⟨u, v, -, -, rfl⟩ := isArc r hr
    exact ⟨u.1.isLt.le, v.1.isLt.le, (hd u).le.trans ((Fintype.card_le_of_injective (fun v => v.1)
      Subtype.val_injective).trans_eq (Fintype.card_fin n))⟩

private theorem length_encode_certificate_le {i : FeedbackVertexSetInstance} {c : Certificate}
    (hL : c.1.length ≤ 2 * i.2.1.length ∧ ∀ a ∈ c.1, a ≤ i.1)
    (hR : c.2.length ≤ i.2.1.length ∧ ∀ r ∈ c.2, r.1 ≤ i.1 ∧ r.2.1 ≤ i.1 ∧ r.2.2 ≤ i.1) :
    (bitEncode c).length ≤ 9 * (bitEncode i).length ^ 2 + 1 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨L, R⟩ := c
  dsimp only at hL hR
  have h₁ := length_bitEncode_list_le (l := L) (m := n.size) fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le_size (hL.2 a ha)
  have h₂ := length_bitEncode_list_le (l := R) (m := 5 * n.size + 2) fun r hr => by
    obtain ⟨hv, hp, hd⟩ := hR.2 r hr
    have := Nat.size_le_size hv
    have := Nat.size_le_size hp
    have := Nat.size_le_size hd
    rw [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have h₃ := Nat.mul_le_mul_right (2 * n.size + 1) hL.1
  have h₄ := Nat.mul_le_mul_right (2 * (5 * n.size + 2) + 1) hR.1
  have hE := length_le_length_bitEncode E
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, pow_two]
  generalize hN : 2 * n.size + 1 + (2 * (bitEncode E).length + 1 + K.size) = N
  have h₅ := Nat.mul_le_mul (show E.length ≤ N by omega) (show 2 * n.size + 1 ≤ N by omega)
  linarith

open Classical in
/-- The decision problem that accepts the bitstrings decoding to a feasible instance, whether or not
its edge list is well formed. -/
private noncomputable def feasibleDec : DecisionProblem := fun x =>
  match bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (FeedbackVertexSetFeasible i)
  | none => false

private theorem polyCanonical_instance : PolyCanonical FeedbackVertexSetInstance :=
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)

private theorem polyDecodable_instance : PolyDecodable FeedbackVertexSetInstance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)

private theorem feasibleDec_mem_NP : feasibleDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw polyCanonical_instance polyDecodable_instance
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
    (P := FeedbackVertexSetFeasible) (fun x => ?_) polyRaw_forestTest
    (fun _ _ => forestTest_sound) (9 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · cases h : bitDecode (α := FeedbackVertexSetInstance) x <;> simp [feasibleDec, h]
  · obtain ⟨c, hc, hL, hR⟩ := forestTest_complete h
    exact ⟨c, hc, by simpa using length_encode_certificate_le hL hR⟩

/-! ### Membership in NP -/

/-- **FEEDBACK VERTEX SET on planar graphs of maximum degree 4 belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetPlanarMaxDegreeFour_mem_NP :
    feedbackVertexSetPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP := by
  classical
  have poly : PolyRaw coloringInstance := by
    unfold coloringInstance
    fun_prop
  have eq : feedbackVertexSetPlanarMaxDegreeFourDec = fun x =>
      chromaticNumberPlanarMaxDegreeFourDec (bitEncode ((bitDecode x).elim (0, [], 0)
        coloringInstance)) && feasibleDec x := by
    funext x
    cases h : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetPlanarMaxDegreeFourDec, feasibleDec, h]
    | some i => simp [feedbackVertexSetPlanarMaxDegreeFourDec, feasibleDec,
        chromaticNumberPlanarMaxDegreeFourDec, h, coloringInstance_iff]
  rw [eq]
  exact Cslib.Complexity.and_mem_NP (comp_mem_NP chromaticNumberPlanarMaxDegreeFour_mem_NP
    ((PolyRaw.decodeElim polyCanonical_instance polyDecodable_instance poly _).comp
      KeyTheorems.PHCollapse.polyEncode)) feasibleDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFour
