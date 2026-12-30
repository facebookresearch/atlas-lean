/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BridgeConnectivityAugmentationDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP

For each pair of vertices, the certificate supplies ranks witnessing connectivity after
that edge is deleted. Every nonroot must have a neighbour of smaller rank. Distances from
vertex zero suffice. The other fields supply the added edges, their suffix costs, indices
for the bounded quantifiers and a GRAPH COLORING certificate to check the original edge list.
All loops scan supplied lists rather than counting up to a binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (Decodable length_bitEncode_list_le length_bitEncode_prod)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open BiconnectivityAugmentation (weight BiconnectivityAugmentationInstance)
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring.Verification (ok)

private abbrev Inst := BiconnectivityAugmentationInstance
private abbrev Ranks := List (List (List ℕ))

-- Added edges, index list, suffix costs, colouring of the original edges, deletion ranks.
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List ℕ × List (ℕ × ℕ) × Ranks

/-! ### Local certificate conditions -/

private def Adjacent (E A : List (ℕ × ℕ)) (a b u v : ℕ) : Prop :=
  u ≠ v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
    ((∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)) ∨
      ∃ e ∈ A, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

private def Descent (n : ℕ) (E A : List (ℕ × ℕ)) (I : List ℕ) (D : Ranks) : Prop :=
  ∀ a ∈ I, a < n → ∀ b ∈ I, b < n → ∀ u ∈ I, u < n → u ≠ 0 →
    ∃ v ∈ I, v < n ∧ Adjacent E A a b u v ∧
      weight (D.getD a []) b v < weight (D.getD a []) b u

-- Successor checks force the index list to cover both the vertices (below) and the
-- positions of A. Nonnegative final balance suffices, so no last-entry check is needed.
private def Costs (W : List (List ℕ)) (B : ℕ) (A : List (ℕ × ℕ)) (I S : List ℕ) : Prop :=
  ¬ B < S.getD 0 0 ∧ ∀ j ∈ I, j < A.length → ∃ k ∈ I, j + 1 = k ∧
    weight W (A.getD j (0, 0)).1 (A.getD j (0, 0)).2 + S.getD k 0 = S.getD j 0

private def Certifies (i : Inst) (c : Cert) : Prop :=
  0 < i.1 ∧ ok i.1 i.1 i.2.1 c.2.2.2.1 = true ∧
  (∃ j ∈ c.2.1, j = 0) ∧ (∀ j ∈ c.2.1, j < i.1 → ∃ k ∈ c.2.1, j + 1 = k) ∧
  i.2.2.1.length = i.1 ∧ (∀ row ∈ i.2.2.1, row.length = i.1) ∧
  (∀ u ∈ c.2.1, u < i.1 → ∀ v ∈ c.2.1, v < i.1 →
    weight i.2.2.1 u v = weight i.2.2.1 v u ∧ (u ≠ v → 0 < weight i.2.2.1 u v)) ∧
  0 < i.2.2.2 ∧ (∀ e ∈ c.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
  Costs i.2.2.1 i.2.2.2 c.1 c.2.1 c.2.2.1 ∧ Descent i.1 i.2.1 c.1 c.2.1 c.2.2.2.2

/-! ### Polynomial-time tests on decoded fields -/

section Tests

variable {α : Type} [enc : BitstringEncoding α]

private theorem testAdjacent {E A : α → List (ℕ × ℕ)} {a b u v : α → ℕ}
    (he : Readable E) (ha : Readable A) (hx : Readable a) (hy : Readable b)
    (hu : Readable u) (hv : Readable v) :
    Test fun z => Adjacent (E z) (A z) (a z) (b z) (u z) (v z) := by
  have edge {L : α → List (ℕ × ℕ)} (hl : Readable L) : Test fun z =>
      ∃ e ∈ L z, (e.1 = u z ∧ e.2 = v z) ∨ (e.1 = v z ∧ e.2 = u z) := by
    apply Test.ex hl
    have p := (Readable.input (Γ := α × (ℕ × ℕ))).snd
    exact ((Test.eq p.fst hu.lift).and (Test.eq p.snd hv.lift)).or
      ((Test.eq p.fst hv.lift).and (Test.eq p.snd hu.lift))
  unfold Adjacent
  apply Test.and (Test.eq hu hv).not
  exact (((Test.eq hu hx).and (Test.eq hv hy)).or
    ((Test.eq hu hy).and (Test.eq hv hx))).not.and ((edge he).or (edge ha))

private theorem testDescent {n : α → ℕ} {E A : α → List (ℕ × ℕ)} {I : α → List ℕ}
    {D : α → Ranks} (hn : Readable n) (he : Readable E) (ha : Readable A)
    (hi : Readable I) (hd : Readable D) :
    Test fun z => Descent (n z) (E z) (A z) (I z) (D z) := by
  unfold Descent
  apply Test.all hi
  apply Test.imp (Test.lt Readable.input.snd hn.lift)
  apply Test.all hi.lift
  apply Test.imp (Test.lt Readable.input.snd hn.lift.lift)
  apply Test.all hi.lift.lift
  apply Test.imp (Test.lt Readable.input.snd hn.lift.lift.lift)
  apply Test.imp (Test.eq Readable.input.snd (Readable.const 0)).not
  apply Test.ex hi.lift.lift.lift
  have z := Readable.input (Γ := (((α × ℕ) × ℕ) × ℕ) × ℕ)
  have a := z.fst.fst.fst.snd
  have b := z.fst.fst.snd
  have row := (hd.lift.lift.lift.lift.get a []).get b []
  apply Test.and (Test.lt z.snd hn.lift.lift.lift.lift)
  apply Test.and (testAdjacent he.lift.lift.lift.lift ha.lift.lift.lift.lift a b z.fst.snd z.snd)
  exact Test.lt (row.get z.snd 0) (row.get z.fst.snd 0)

private theorem testCosts {W : α → List (List ℕ)} {B : α → ℕ} {A : α → List (ℕ × ℕ)}
    {I S : α → List ℕ} (hw : Readable W) (hb : Readable B) (ha : Readable A)
    (hi : Readable I) (hs : Readable S) :
    Test fun z => Costs (W z) (B z) (A z) (I z) (S z) := by
  unfold Costs
  apply Test.and (Test.lt hb (hs.get (Readable.const 0) 0)).not
  apply Test.all hi
  apply Test.imp (Test.lt Readable.input.snd ha.len.lift)
  apply Test.ex hi.lift
  have z := Readable.input (Γ := (α × ℕ) × ℕ)
  have e := ha.lift.lift.get z.fst.snd (0, 0)
  have cost := (hw.lift.lift.get e.fst []).get e.snd 0
  exact (Test.eq (z.fst.snd.add (Readable.const 1)) z.snd).and
    (Test.eq (cost.add (hs.lift.lift.get z.snd 0)) (hs.lift.lift.get z.fst.snd 0))

end Tests

private theorem testCertifies : Test fun z : Inst × Cert => Certifies z.1 z.2 := by
  have h := Readable.input (Γ := Inst × Cert)
  have n := h.fst.fst
  have e := h.fst.snd.fst
  have w := h.fst.snd.snd.fst
  have b := h.fst.snd.snd.snd
  have a := h.snd.fst
  have i := h.snd.snd.fst
  have s := h.snd.snd.snd.fst
  have c := h.snd.snd.snd.snd.fst
  have d := h.snd.snd.snd.snd.snd
  unfold Certifies
  apply Test.and (Test.lt (Readable.const 0) n)
  apply Test.and
  · exact DecodedInputTests.Checks.colour n e c
  apply Test.and
  · apply Test.ex i
    exact Test.eq Readable.input.snd (Readable.const 0)
  apply Test.and
  · apply Test.all i
    apply Test.imp (Test.lt Readable.input.snd n.lift)
    apply Test.ex i.lift
    exact Test.eq (Readable.input.fst.snd.add (Readable.const 1)) Readable.input.snd
  apply Test.and (Test.eq w.len n)
  apply Test.and
  · apply Test.all w
    exact Test.eq Readable.input.snd.len n.lift
  apply Test.and
  · apply Test.all i
    apply Test.imp (Test.lt Readable.input.snd n.lift)
    apply Test.all i.lift
    apply Test.imp (Test.lt Readable.input.snd n.lift.lift)
    have z := Readable.input (Γ := ((Inst × Cert) × ℕ) × ℕ)
    have uv := (w.lift.lift.get z.fst.snd []).get z.snd 0
    have vu := (w.lift.lift.get z.snd []).get z.fst.snd 0
    exact (Test.eq uv vu).and ((Test.eq z.fst.snd z.snd).not.imp (Test.lt (Readable.const 0) uv))
  apply Test.and (Test.lt (Readable.const 0) b)
  apply Test.and
  · apply Test.all a
    apply Test.and (Test.lt Readable.input.snd.fst n.lift)
    exact (Test.lt Readable.input.snd.snd n.lift).and
      (Test.eq Readable.input.snd.fst Readable.input.snd.snd).not
  exact (testCosts w b a i s).and (testDescent n e a i d)

/-! ### Soundness -/

private theorem adjacent_iff {n : ℕ} {E A : List (ℕ × ℕ)} {a b u v : Fin n} :
    Adjacent E A a b u v ↔ ((edgeGraph n (E ++ A)).deleteEdges {s(a, b)}).Adj u v := by
  have aux (L : List (ℕ × ℕ)) : (∃ e ∈ L, (e.1 = u.val ∧ e.2 = v.val) ∨
      (e.1 = v.val ∧ e.2 = u.val)) ↔ (u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L := by
    simp only [← Prod.ext_iff (y := (u.val, v.val)), ← Prod.ext_iff (y := (v.val, u.val))]
    simp [and_or_left, exists_or]
  rw [Adjacent, aux, aux, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  change _ ↔ (u ≠ v ∧ ((u.val, v.val) ∈ E ++ A ∨ (v.val, u.val) ∈ E ++ A)) ∧ _
  simp only [List.mem_append, ne_eq, Fin.ext_iff]
  tauto

private theorem Descent.connected {n : ℕ} {E A : List (ℕ × ℕ)} {I : List ℕ} {D : Ranks}
    (h : Descent n E A I D) (hn : 0 < n) (hi : ∀ j < n, j ∈ I) :
    (edgeGraph n (E ++ A)).IsEdgeConnected 2 := by
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
  refine Sym2.ind fun a b => ?_
  let G := (edgeGraph n (E ++ A)).deleteEdges {s(a, b)}
  let r : Fin n := ⟨0, hn⟩
  let rank := fun u : Fin n => weight (D.getD a []) b u
  have reach (u : Fin n) : G.Reachable u r := by
    induction u using (measure rank).wf.induction with
    | h u ih =>
      by_cases hu : u.val = 0
      · exact (show u = r from Fin.ext hu) ▸ SimpleGraph.Reachable.rfl
      obtain ⟨v, -, hv, hadj, hlt⟩ := h a (hi _ a.isLt) a.isLt b (hi _ b.isLt) b.isLt
        u (hi _ u.isLt) u.isLt hu
      have hadj' : G.Adj u ⟨v, hv⟩ := adjacent_iff.mp hadj
      exact hadj'.reachable.trans (ih ⟨v, hv⟩ hlt)
  exact fun u v => (reach u).trans (reach v).symm

private def total (W : List (List ℕ)) (A : List (ℕ × ℕ)) : ℕ :=
  (A.map fun e => weight W e.1 e.2).sum

private theorem total_step (W : List (List ℕ)) {A : List (ℕ × ℕ)} {j : ℕ} (hj : j < A.length) :
    total W (A.drop j) = weight W (A.getD j (0, 0)).1 (A.getD j (0, 0)).2 +
      total W (A.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
  simp only [total, List.map_cons, List.sum_cons]

private theorem Costs.bound {W : List (List ℕ)} {B : ℕ} {A : List (ℕ × ℕ)} {I S : List ℕ}
    (h : Costs W B A I S) (h0 : 0 ∈ I) : total W A ≤ B := by
  have aux (j : ℕ) (hj : j ≤ A.length) : j ∈ I → total W (A.drop j) ≤ S.getD j 0 := by
    induction hj using Nat.decreasingInduction with
    | self => simp [total]
    | of_succ j hlt ih =>
      intro hmem
      obtain ⟨k, hk, rfl, he⟩ := h.2 j hmem hlt
      rw [total_step W hlt, ← he]
      exact Nat.add_le_add_left (ih hk) _
  simpa using (aux 0 (Nat.zero_le _) h0).trans (le_of_not_gt h.1)

private theorem Certifies.sound {i : Inst} {c : Cert} (h : Certifies i c) :
    WellFormed i ∧ BridgeConnectivityAugmentationFeasible i := by
  obtain ⟨hn, hg, ⟨_, h0, rfl⟩, hnext, hw, hr, hmat, hb, ha, hs, hd⟩ := h
  have hi (j : ℕ) (hj : j < i.1) : j ∈ c.2.1 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨_, hk, rfl⟩ := hnext j (ih (by omega)) (by omega)
      exact hk
  obtain ⟨hnd, he⟩ := (GraphColoring.Verification.sound hg).1
  refine ⟨⟨hn, hnd, he, hw, hr, ?_, ?_, hb⟩, c.1, ha, hs.bound h0, hd.connected hn hi⟩
  · exact fun u hu v hv => (hmat u (hi u hu) hu v (hi v hv) hv).1
  · exact fun u hu v hv => (hmat u (hi u hu) hu v (hi v hv) hv).2

/-! ### Short certificates -/

private theorem short_edges {i : Inst} (h : BridgeConnectivityAugmentationFeasible i) :
    ∃ A : List (ℕ × ℕ), A.length ≤ i.1 * i.1 ∧
      (∀ e ∈ A, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧ total i.2.2.1 A ≤ i.2.2.2 ∧
      (edgeGraph i.1 (i.2.1 ++ A)).IsEdgeConnected 2 := by
  obtain ⟨A, ha, hb, hc⟩ := h
  have hsub : A.dedup ⊆ List.range i.1 ×ˢ List.range i.1 := by
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, -⟩ := ha _ (List.mem_dedup.mp he)
    exact List.mem_product.mpr ⟨List.mem_range.mpr hu, List.mem_range.mpr hv⟩
  refine ⟨A.dedup, ?_, fun e he => ha e (List.mem_dedup.mp he), ?_, ?_⟩
  · simpa only [List.length_product, List.length_range] using
      (List.nodup_dedup A).length_le_of_subset hsub
  · exact ((A.dedup_sublist.map (fun e => weight i.2.2.1 e.1 e.2)).sum_le_sum
      (fun _ _ => Nat.zero_le _)).trans hb
  · have heq : edgeGraph i.1 (i.2.1 ++ A.dedup) = edgeGraph i.1 (i.2.1 ++ A) := by
      ext u v
      simp [edgeGraph, SimpleGraph.fromRel_adj]
    rwa [heq]

private noncomputable def distances {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Ranks :=
  List.ofFn fun a : Fin n => List.ofFn fun b : Fin n =>
    List.ofFn fun u : Fin n => (G.deleteEdges {s(a, b)}).dist r u

private theorem distance_lookup {n : ℕ} (G : SimpleGraph (Fin n)) (r a b u : Fin n) :
    weight ((distances G r).getD a []) b u = (G.deleteEdges {s(a, b)}).dist r u := by
  simp [distances, weight, List.getD_eq_getElem?_getD]

private theorem distances_descent {n : ℕ} {E A : List (ℕ × ℕ)} (hn : 0 < n)
    (hg : (edgeGraph n (E ++ A)).IsEdgeConnected 2) {m : ℕ} (hm : n ≤ m) :
    Descent n E A (List.range m) (distances (edgeGraph n (E ++ A)) ⟨0, hn⟩) := by
  intro a _ ha b _ hb u _ hu hu0
  let G := edgeGraph n (E ++ A)
  let r : Fin n := ⟨0, hn⟩
  let x : Fin n := ⟨a, ha⟩
  let y : Fin n := ⟨b, hb⟩
  let z : Fin n := ⟨u, hu⟩
  have hc : (G.deleteEdges {s(x, y)}).Connected :=
    { preconnected := SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hg _
      nonempty := ⟨r⟩ }
  obtain ⟨v, hv, hdist⟩ := SimpleGraph.exists_parent hc (s := r) (v := z)
    (fun h => hu0 (congrArg Fin.val h))
  refine ⟨v, List.mem_range.mpr (v.isLt.trans_le hm), v.isLt, adjacent_iff.mpr hv, ?_⟩
  change weight ((distances G r).getD x []) y v < weight ((distances G r).getD x []) y z
  rw [distance_lookup, distance_lookup, ← hdist]
  exact Nat.lt_succ_self _

private theorem distances_length {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.IsEdgeConnected 2)
    (r : Fin n) : (bitEncode (distances G r)).length ≤
      n * (2 * (n * (2 * (n * (2 * n + 1)) + 1)) + 1) := by
  have layer {α : Type} [BitstringEncoding α] (f : Fin n → α) (M : ℕ)
      (h : ∀ i, (bitEncode (f i)).length ≤ M) :
      (bitEncode (List.ofFn f)).length ≤ n * (2 * M + 1) := by
    suffices hb : ∀ v ∈ List.ofFn f, (bitEncode v).length ≤ M by
      simpa using length_bitEncode_list_le hb
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact h i
  unfold distances
  apply layer
  intro a
  apply layer
  intro b
  apply layer
  intro u
  have hc : (G.deleteEdges {s(a, b)}).Connected :=
    { preconnected := SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hg _
      nonempty := ⟨r⟩ }
  -- A shortest path is a path, so it has fewer edges than there are vertices.
  obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist r u
  have hd : (G.deleteEdges {s(a, b)}).dist r u < n := by
    simpa [hlen] using hp.length_lt
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr (hd.trans Nat.lt_two_pow_self)

private def suffixes (W : List (List ℕ)) (A : List (ℕ × ℕ)) : List ℕ :=
  List.ofFn fun j : Fin (A.length + 1) => total W (A.drop j)

private theorem suffixes_costs {W : List (List ℕ)} {A : List (ℕ × ℕ)} {B m : ℕ} (hb : total W A ≤ B)
    (hm : A.length < m) : Costs W B A (List.range m) (suffixes W A) := by
  have look (j : ℕ) (hj : j ≤ A.length) : (suffixes W A).getD j 0 = total W (A.drop j) :=
    by rw [suffixes, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  constructor
  · rw [look 0 (Nat.zero_le _), List.drop_zero]
    exact not_lt.mpr hb
  · intro j _ hj
    refine ⟨j + 1, List.mem_range.mpr (lt_of_le_of_lt hj hm), rfl, ?_⟩
    rw [look _ hj, look j hj.le, total_step W hj]

private theorem suffixes_length {W : List (List ℕ)} {A : List (ℕ × ℕ)} {B N : ℕ}
    (hb : total W A ≤ B) (hB : B.size ≤ N + 1) : (bitEncode (suffixes W A)).length ≤
      (A.length + 1) * (2 * (N + 1) + 1) := by
  have h : ∀ v ∈ suffixes W A, v.size ≤ N + 1 := by
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    have hsub : total W (A.drop j) ≤ total W A :=
      ((List.drop_sublist j.val A).map (fun e : ℕ × ℕ => weight W e.1 e.2)).sum_le_sum
        (fun _ _ => Nat.zero_le _)
    exact (Nat.size_le_size (hsub.trans hb)).trans hB
  simpa [suffixes] using list_nat_encode_length_le _ (N + 1) h

-- The four framed fields each have length at most M * (12M + 3). The remaining
-- field is a cube of ranks, with one framing overhead per level.
private noncomputable def sizeBound : Polynomial ℕ :=
  let M := Polynomial.X * Polynomial.X + Polynomial.X + 1
  Polynomial.C 8 * (M * (Polynomial.C 12 * M + Polynomial.C 3)) + Polynomial.C 4 +
    M * (Polynomial.C 2 * (M * (Polynomial.C 2 * (M * (Polynomial.C 2 * M + 1)) + 1)) + 1)

private theorem input_bounds {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) : i.1 ≤ x.length ∧ i.2.1.length ≤ x.length ∧
      i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, E, W, B⟩ := i
  have ht := (decode_pair_fields hx).2
  have hwlen := (show W.length = n from hw.2.2.2.1).symm.le.trans
    (decoded_middle_list_length_le ht)
  have hb := (decode_pair_fields (decode_pair_fields ht).2).2
  have hB := length_normalizeNat_le (afterFrame (afterFrame (afterFrame x)))
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hb] at hB
  refine ⟨hwlen.trans (length_afterFrame_le x), decoded_middle_list_length_le hx, hB.trans ?_⟩
  exact Nat.add_le_add_right ((length_afterFrame_le _).trans
    ((length_afterFrame_le _).trans (length_afterFrame_le x))) 1

private theorem complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : BridgeConnectivityAugmentationFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ sizeBound.eval x.length ∧ Certifies i c := by
  obtain ⟨hnx, hex, hbx⟩ := input_bounds hx hw
  obtain ⟨hn, hnd, he, hrows, hcols, hsymm, hpos, hb⟩ := hw
  obtain ⟨A, hlen, ha, hle, hg⟩ := short_edges hf
  have hc : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
    unfold GraphColoring.GraphColoringFeasible
    simpa using (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype
  obtain ⟨cs, hok, hcs, hcol⟩ := GraphColoring.Verification.complete ⟨hnd, he⟩ hc
  let M := x.length * x.length + x.length + 1
  have hM : x.length < M := by unfold M; omega
  have hnM := hnx.trans_lt hM
  have haM : A.length < M := by
    have := hlen.trans (Nat.mul_le_mul hnx hnx)
    unfold M
    omega
  let S := suffixes i.2.2.1 A
  let D := distances (edgeGraph i.1 (i.2.1 ++ A)) ⟨0, hn⟩
  refine ⟨(A, List.range M, S, cs, D), ?_, hn, hok, ⟨0, List.mem_range.mpr (by omega), rfl⟩,
    ?_, hrows, hcols, ?_, hb, ha, suffixes_costs hle haM, distances_descent hn hg hnM.le⟩
  · let L := M * (12 * M + 3)
    have aL : (bitEncode A).length ≤ L := by
      refine (GraphColoring.Verification.witness_length_le A i.1 fun e h =>
        ⟨(ha e h).1, (ha e h).2.1⟩).trans (Nat.mul_le_mul haM.le ?_)
      omega
    have iL : (bitEncode (List.range M)).length ≤ L := by
      refine (bounded_nat_list_encode_length_le _ M (by simp) fun _ h =>
        List.mem_range.mp h).trans (Nat.mul_le_mul_left M ?_)
      omega
    have sL : (bitEncode S).length ≤ L :=
      (suffixes_length hle hbx).trans (Nat.mul_le_mul haM (by omega))
    have cL : (bitEncode cs).length ≤ L := by
      refine (GraphColoring.Verification.witness_length_le cs _ hcol).trans
        (Nat.mul_le_mul (hcs.le.trans (hex.trans hM.le)) ?_)
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 12 (hex.trans hM.le)) 3
    have dL : (bitEncode D).length ≤
        M * (2 * (M * (2 * (M * (2 * M + 1)) + 1)) + 1) := by
      apply (distances_length hg ⟨0, hn⟩).trans
      gcongr
    simp only [length_bitEncode_prod, sizeBound, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    unfold L M at *
    omega
  · exact fun j _ hj => ⟨j + 1, List.mem_range.mpr (lt_of_le_of_lt hj hnM), rfl⟩
  · exact fun u _ hu v _ hv => ⟨hsymm u hu v hv, hpos u hu v hv⟩

/-- **BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bridgeConnectivityAugmentation_mem_NP :
    bridgeConnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  refine DecodedInputTests.mem_NP_of_checks (check := Certifies)
    (good := fun i => WellFormed i ∧ BridgeConnectivityAugmentationFeasible i)
    (fun _ hf => hf.comp (Decodable.isSome (α := Inst)))
    (fun _ hf => hf.comp (Decodable.isSome (α := Cert)))
    sizeBound (fun x => ?_) testCertifies (fun _ _ h => h.sound) (fun _ _ hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [bridgeConnectivityAugmentationDec, hx]
  · obtain ⟨c, hlen, hc⟩ := complete hx h.1 h.2
    exact ⟨c, hc, hlen⟩

end MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation
