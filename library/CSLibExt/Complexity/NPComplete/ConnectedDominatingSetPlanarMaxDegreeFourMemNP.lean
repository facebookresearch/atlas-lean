/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# CONNECTED DOMINATING SET on planar graphs of maximum degree 4 belongs to NP

This module proves `connectedDominatingSetPlanarMaxDegreeFour_mem_NP`: the decision problem
`connectedDominatingSetPlanarMaxDegreeFourDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ConnectedDominatingSet (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)

-- A certificate has two parts. The first lists the members of a connected dominating set, each with
-- a parent and a depth: a member of depth `0` is its own parent, every other member is joined by an
-- edge to its parent, which is a member of smaller depth, and all members of depth `0` are the same
-- vertex. It also names, for every vertex, a member equal or adjacent to it. Following parents from
-- any member reaches the member of depth `0`, so the members induce a connected subgraph;
-- conversely, the distances inside the induced subgraph to a fixed member are suitable depths. The
-- second part is a drawing certificate for planar graphs of maximum degree 4
-- (`ChromaticNumberPlanarMaxDegreeFour.drawingCheck`).

/-- The first part of a certificate: the members of the set, each given as its vertex, its parent
and its depth, and the dominator of every vertex in order. -/
private abbrev Cert := List (ℕ × ℕ × ℕ) × List ℕ

/-! ### The set test -/

/-- The test of the first part of a certificate for an instance `(n, E, K)`: the instance is well
formed; there is at least one and at most `K` members, all below `n`; a member of depth `0` is its
own parent, and every other member is joined by an edge to a parent which is a member of smaller
depth; all members of depth `0` have the same vertex; and the list of dominators has length `n`,
the dominator of `v` being a member equal to `v` or joined to it by an edge. -/
private def setTest (q : ConnectedDominatingSetInstance × Cert) : Bool :=
  decide (q.1.2.1.dedup.length = q.1.2.1.length) &&
  q.1.2.1.all (fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ q.1.2.1)) &&
  !q.2.1.isEmpty && decide (q.2.1.length < q.1.2.2 + 1) &&
  q.2.1.all (fun m => decide (m.1 < q.1.1) &&
    ((decide (m.2.2 = 0) && decide (m.2.1 = m.1)) ||
      ((decide ((m.1, m.2.1) ∈ q.1.2.1) || decide ((m.2.1, m.1) ∈ q.1.2.1)) &&
        q.2.1.any (fun m' => decide (m'.1 = m.2.1) && decide (m'.2.2 < m.2.2))))) &&
  q.2.1.all (fun m => q.2.1.all (fun m' =>
    !decide (m.2.2 = 0) || !decide (m'.2.2 = 0) || decide (m.1 = m'.1))) &&
  decide (q.2.2.length = q.1.1) &&
  q.2.2.zipIdx.all (fun t => decide (t.1 ∈ q.2.1.map Prod.fst) &&
    (decide (t.1 = t.2) || decide ((t.1, t.2) ∈ q.1.2.1) || decide ((t.2, t.1) ∈ q.1.2.1)))

/-! ### Soundness of the set test -/

private theorem setTest_sound {i : ConnectedDominatingSetInstance} {c : Cert}
    (h : setTest (i, c) = true) :
    ConnectedDominatingSet.WellFormed i ∧ ConnectedDominatingSetFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, T⟩ := c
  have adj_iff {u v : Fin n} :
      (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [setTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hnd, hE⟩, hne⟩, hK⟩, hS⟩, hroot⟩, hT⟩, hdom⟩ := h
  refine ⟨⟨List.dedup_eq_self.mp ((List.dedup_sublist E).eq_of_length hnd), fun e he =>
    ⟨(hE e he).1.1.1, (hE e he).1.1.2, (hE e he).1.2, (hE e he).2⟩⟩, ?_⟩
  let D : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ S.map Prod.fst
  have hD {v : Fin n} : v ∈ D ↔ v.val ∈ S.map Prod.fst := by simp [D]
  have edge_ne {a b : ℕ} (h : (a, b) ∈ E) : a ≠ b := (hE _ h).1.2
  refine ⟨D, ?_, ?_, ?_⟩
  · have h1 : D.card ≤ (S.map Prod.fst).toFinset.card :=
      Finset.card_le_card_of_injOn (fun v => v.val) (fun v hv => by simpa using hD.mp hv)
        (fun a _ b _ hab => Fin.ext hab)
    have h2 := List.toFinset_card_le (S.map Prod.fst)
    rw [List.length_map] at h2
    change D.card ≤ K
    omega
  · intro v
    have hv : v.val < T.length := hT ▸ v.isLt
    have hmem : (T[v.val], v.val) ∈ T.zipIdx := by
      have hl : v.val < T.zipIdx.length := by simpa using hv
      simpa [List.getElem_zipIdx] using List.getElem_mem hl
    obtain ⟨hw, hadj⟩ := hdom _ hmem
    rcases hadj with (heq | he) | he
    · have heq' : T[v.val] = v.val := heq
      exact Or.inl (hD.mpr (heq' ▸ hw))
    · refine Or.inr ⟨⟨T[v.val], (hE _ he).1.1.1⟩, hD.mpr hw, adj_iff.mpr ⟨fun h => ?_, Or.inl he⟩⟩
      exact edge_ne he (congrArg Fin.val h)
    · refine Or.inr ⟨⟨T[v.val], (hE _ he).1.1.2⟩, hD.mpr hw, adj_iff.mpr ⟨fun h => ?_, Or.inr he⟩⟩
      exact edge_ne he (congrArg Fin.val h).symm
  · -- A member of least depth has depth `0`.
    obtain ⟨m0, hm0, hmin⟩ := S.toFinset.exists_min_image (fun m => m.2.2)
      (List.toFinset_nonempty_iff S |>.mpr hne)
    rw [List.mem_toFinset] at hm0
    have h0 : m0.2.2 = 0 := by
      by_contra hz
      rcases (hS m0 hm0).2 with ⟨h, -⟩ | ⟨-, m', hm', -, hlt⟩
      · exact hz h
      · exact absurd (hmin m' (List.mem_toFinset.mpr hm')) (not_le.mpr hlt)
    have memD {a : ℕ} (ha : a < n) (hm : a ∈ S.map Prod.fst) :
        (⟨a, ha⟩ : Fin n) ∈ (↑D : Set (Fin n)) := Finset.mem_coe.mpr (hD.mpr hm)
    let r : ↥(↑D : Set (Fin n)) :=
      ⟨⟨m0.1, (hS m0 hm0).1⟩, memD _ (List.mem_map_of_mem hm0)⟩
    -- Every member reaches the member of depth `0`.
    have reach : ∀ (d : ℕ) (m : ℕ × ℕ × ℕ) (hmS : m ∈ S), m.2.2 = d → ∀ (hm : m.1 < n),
        ((Graph (n, E, K)).induce (↑D : Set (Fin n))).Reachable
          ⟨⟨m.1, hm⟩, memD hm (List.mem_map_of_mem hmS)⟩ r := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro m hmS hd hm
        rcases (hS m hmS).2 with ⟨hz, -⟩ | ⟨hedge, m', hm'S, hp, hlt⟩
        · have he : m.1 = m0.1 := by
            rcases hroot m hmS m0 hm0 with (h1 | h1) | h1
            · exact absurd hz h1
            · exact absurd h0 h1
            · exact h1
          have : (⟨⟨m.1, hm⟩, memD hm (List.mem_map_of_mem hmS)⟩ :
              ↥(↑D : Set (Fin n))) = r := Subtype.ext (Fin.ext he)
          rw [this]
        · have hm' : m'.1 < n := (hS m' hm'S).1
          refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
            (ih m'.2.2 (hd ▸ hlt) m' hm'S rfl hm')
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
          refine adj_iff.mpr ⟨fun h => ?_, ?_⟩
          · have h' : m.1 = m'.1 := congrArg Fin.val h
            rw [hp] at h'
            rcases hedge with h2 | h2
            · exact edge_ne h2 h'
            · exact edge_ne h2 h'.symm
          · simpa only [hp] using hedge
    have toR (a : ↥(↑D : Set (Fin n))) :
        ((Graph (n, E, K)).induce (↑D : Set (Fin n))).Reachable a r := by
      obtain ⟨m, hmS, hma⟩ := List.mem_map.mp (hD.mp (Finset.mem_coe.mp a.2))
      have : (⟨⟨m.1, hma ▸ a.1.isLt⟩, memD _ (List.mem_map_of_mem hmS)⟩ :
          ↥(↑D : Set (Fin n))) = a := Subtype.ext (Fin.ext hma)
      exact this ▸ reach _ m hmS rfl _
    have : Nonempty ↥(↑D : Set (Fin n)) := ⟨r⟩
    exact ⟨fun a b => (toR a).trans (toR b).symm⟩

/-! ### Completeness of the set test -/

private theorem setTest_complete {i : ConnectedDominatingSetInstance}
    (hw : ConnectedDominatingSet.WellFormed i) (hf : ConnectedDominatingSetFeasible i) :
    ∃ c : Cert, setTest (i, c) = true ∧ c.1.length ≤ i.1 ∧ c.2.length = i.1 ∧
      (∀ m ∈ c.1, m.1 < i.1 ∧ m.2.1 < i.1 ∧ m.2.2 < i.1) ∧ ∀ t ∈ c.2, t < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hnd, hE⟩ := hw
  obtain ⟨D, hcard, hdom, hconn⟩ := hf
  have adj_iff {u v : Fin n} :
      (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  set H := (Graph (n, E, K)).induce (↑D : Set (Fin n)) with hH
  obtain ⟨r⟩ := hconn.nonempty
  have par (s : ↥(↑D : Set (Fin n))) :
      ∃ p, (s = r ∧ p = s) ∨ (H.Adj s p ∧ H.dist r p + 1 = H.dist r s) := by
    by_cases hs : s = r
    · exact ⟨s, Or.inl ⟨hs, rfl⟩⟩
    · obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hconn hs
      exact ⟨p, Or.inr ⟨hp, hd⟩⟩
  choose parent hparent using par
  have dom (v : Fin n) : ∃ u : Fin n, u ∈ D ∧ (u = v ∨ (Graph (n, E, K)).Adj u v) := by
    rcases hdom v with h | ⟨u, hu, ha⟩
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr ha⟩
  choose dm hdm using dom
  let mem (s : ↥(↑D : Set (Fin n))) : ℕ × ℕ × ℕ := (s.1.val, (parent s).1.val, H.dist r s)
  let S : List (ℕ × ℕ × ℕ) := (Finset.univ : Finset ↥(↑D : Set (Fin n))).toList.map mem
  let T : List ℕ := (List.finRange n).map fun v => (dm v).val
  have hmemS {m : ℕ × ℕ × ℕ} : m ∈ S ↔ ∃ s, mem s = m := by simp [S]
  have hcardS : Fintype.card ↥(↑D : Set (Fin n)) = D.card := by simp
  have hlenS : S.length = D.card := by simp [S]
  have hdist (s : ↥(↑D : Set (Fin n))) : H.dist r s < D.card := by
    obtain ⟨q, hq, hql⟩ := (hconn.preconnected r s).exists_path_of_dist
    rw [← hql, ← hcardS]
    exact hq.length_lt
  have hzero {s : ↥(↑D : Set (Fin n))} (h : H.dist r s = 0) : s = r :=
    ((hconn.preconnected r s).dist_eq_zero_iff.mp h).symm
  have hDn : D.card ≤ n := by simpa using Finset.card_le_univ D
  have adj_edge {u v : Fin n} (h : (Graph (n, E, K)).Adj u v) :
      (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E := (adj_iff.mp h).2
  refine ⟨(S, T), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [setTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, List.isEmpty_eq_false_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨by rw [List.dedup_eq_self.mpr hnd], fun e he => ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hE e he
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact List.ne_nil_of_mem (hmemS.mpr ⟨r, rfl⟩)
    · have hK : D.card ≤ K := hcard
      omega
    · rintro m hm
      obtain ⟨s, rfl⟩ := hmemS.mp hm
      refine ⟨s.1.isLt, ?_⟩
      rcases hparent s with ⟨hs, hp⟩ | ⟨hp, hd⟩
      · left
        subst hs
        exact ⟨SimpleGraph.dist_self, by simp [mem, hp]⟩
      · right
        refine ⟨adj_edge hp, mem (parent s), hmemS.mpr ⟨_, rfl⟩, rfl, ?_⟩
        change H.dist r (parent s) < H.dist r s
        omega
    · rintro m hm m' hm'
      obtain ⟨s, rfl⟩ := hmemS.mp hm
      obtain ⟨s', rfl⟩ := hmemS.mp hm'
      by_cases h1 : H.dist r s = 0
      · by_cases h2 : H.dist r s' = 0
        · right
          change s.1.val = s'.1.val
          rw [hzero h1, hzero h2]
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    · simp [T]
    · rintro ⟨w, j⟩ hj
      obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp hj
      have hkT : k < T.length := by simpa using hk
      rw [List.getElem_zipIdx] at hkt
      simp only [Prod.mk.injEq, zero_add] at hkt
      obtain ⟨hw', rfl⟩ := hkt
      have hkn : k < n := by simpa [T] using hkT
      have hwk : w = (dm ⟨k, hkn⟩).val := by rw [← hw']; simp [T]
      subst hwk
      refine ⟨List.mem_map.mpr ⟨mem ⟨dm ⟨k, hkn⟩, (hdm _).1⟩, hmemS.mpr ⟨_, rfl⟩, rfl⟩, ?_⟩
      rcases (hdm ⟨k, hkn⟩).2 with h | h
      · exact Or.inl (Or.inl (congrArg Fin.val h))
      · rcases adj_edge h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  · change S.length ≤ n
    omega
  · simp [T]
  · rintro m hm
    obtain ⟨s, rfl⟩ := hmemS.mp hm
    exact ⟨s.1.isLt, (parent s).1.isLt, (hdist s).trans_le hDn⟩
  · intro t ht
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
    exact (dm v).isLt

/-- A feasible instance has at most `2 |E| + 1` vertices: every vertex other than a fixed member of
the set has a neighbour, so it is an end of a pair of `E`. -/
private theorem vertices_le_of_feasible {i : ConnectedDominatingSetInstance}
    (hf : ConnectedDominatingSetFeasible i) : i.1 ≤ 2 * i.2.1.length + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨D, -, hdom, hconn⟩ := hf
  have adj_iff {u v : Fin n} :
      (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  obtain ⟨r⟩ := hconn.nonempty
  have hnb (v : Fin n) (hv : v ≠ r.1) : ∃ u, (Graph (n, E, K)).Adj v u := by
    by_cases hvD : v ∈ D
    · obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent hconn (v := ⟨v, hvD⟩) (s := r)
        (fun h => hv (congrArg Subtype.val h))
      exact ⟨p.1, hp⟩
    · rcases hdom v with h | ⟨u, -, hu⟩
      · exact absurd h hvD
      · exact ⟨u, hu.symm⟩
  let ends : Finset ℕ := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  have hcard : (Finset.univ.erase r.1).card ≤ ends.card := by
    refine Finset.card_le_card_of_injOn (fun v => v.val) (fun v hv => ?_)
      (fun a _ b _ h => Fin.ext h)
    obtain ⟨u, hu⟩ := hnb v (Finset.ne_of_mem_erase hv)
    simp only [ends, Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map]
    rcases (adj_iff.mp hu).2 with h | h
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  have hends : ends.card ≤ 2 * E.length := by
    refine (List.toFinset_card_le _).trans ?_
    simp [two_mul]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  change n ≤ 2 * E.length + 1
  omega

/-! ### Size of certificates -/

private theorem length_encode_member_le {N : ℕ} {m : ℕ × ℕ × ℕ} (h1 : m.1 < N)
    (h2 : m.2.1 < N) (h3 : m.2.2 < N) : (bitEncode m).length ≤ 5 * N + 2 := by
  obtain ⟨a, b, c⟩ := m
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode] at h1 h2 h3 ⊢
  have ha : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hc : c.size ≤ c := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem length_encode_cert_le {N : ℕ} {c : Cert} (hS : c.1.length ≤ N)
    (hT : c.2.length ≤ N) (hm : ∀ m ∈ c.1, m.1 < N ∧ m.2.1 < N ∧ m.2.2 < N)
    (ht : ∀ t ∈ c.2, t < N) : (bitEncode c).length ≤ 22 * N ^ 2 + 11 * N + 1 := by
  obtain ⟨S, T⟩ := c
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  have h1 : (bitEncode S).length ≤ S.length * (2 * (5 * N + 2) + 1) :=
    Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le fun m hm' =>
      length_encode_member_le (hm m hm').1 (hm m hm').2.1 (hm m hm').2.2
  have h2 : (bitEncode T).length ≤ T.length * (2 * N + 1) :=
    Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le fun t ht' => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (ht t ht').le
  have h3 : S.length * (2 * (5 * N + 2) + 1) ≤ N * (10 * N + 5) := Nat.mul_le_mul hS (by omega)
  have h4 : T.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ hT
  nlinarith

/-! ### The verifier -/

/-- Drawing certificates (`ChromaticNumberPlanarMaxDegreeFour.drawingCheck`). -/
private abbrev Drawing := List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)

-- The verifier also checks that the instance is well formed. A yes-instance has at most
-- `2 |E| + 1` vertices, since every vertex other than a fixed member of the set has a neighbour, so
-- a certificate of polynomial length exists.

/-- The verifier reads the first part of a certificate from the first frame of the witness and the
drawing certificate from the rest of it. -/
private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConnectedDominatingSetInstance × Cert) (delimit p.1 ++ firstFrame p.2)).elim
      false setTest &&
    (bitDecode (α := ConnectedDominatingSetInstance × Drawing) (delimit p.1 ++ afterFrame p.2)).elim
      false ChromaticNumberPlanarMaxDegreeFour.drawingCheck

private theorem polyVerify : IsPolyTime verify := by
  have rawSetTest : PolyRaw setTest := by
    unfold setTest
    fun_prop
  have hdel (l : List Bool) : (l.flatMap fun b => [true, b]) ++ [false] = delimit l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [delimit, ← ih]
  have rawDelimit : PolyRaw delimit :=
    (PolyRaw.append (PolyRaw.listFlatMap PolyRaw.id (PolyRaw.cons (PolyRaw.const true)
      (PolyRaw.singleton PolyRaw.snd))) (PolyRaw.const [false])).congr hdel
  have hn : PolyCanonical ℕ := polyCanonical_nat
  have hm : PolyCanonical (ℕ × ℕ × ℕ) := polyCanonical_prod hn (polyCanonical_prod hn hn)
  have hi : PolyCanonical ConnectedDominatingSetInstance :=
    polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn)
  have hc : PolyCanonical Cert := polyCanonical_prod (polyCanonical_list hm) (polyCanonical_list hn)
  have hd : PolyCanonical Drawing :=
    polyCanonical_list (polyCanonical_prod hm (polyCanonical_prod hm hn))
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have dm : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod dn (polyDecodable_prod dn dn)
  have di : PolyDecodable ConnectedDominatingSetInstance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)
  have dc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list dm) (polyDecodable_list dn)
  have dd : PolyDecodable Drawing :=
    polyDecodable_list (polyDecodable_prod dm (polyDecodable_prod dm dn))
  have first := PolyRaw.of_bits (PolyRaw.decodeElim (polyCanonical_prod hi hc)
    (polyDecodable_prod di dc) rawSetTest false)
  have rest := PolyRaw.of_bits (PolyRaw.decodeElim (polyCanonical_prod hi hd)
    (polyDecodable_prod di dd) ChromaticNumberPlanarMaxDegreeFour.drawingCheck_polyRaw false)
  have packFirst : PolyRaw fun p : List Bool × List Bool => delimit p.1 ++ firstFrame p.2 :=
    PolyRaw.append (PolyRaw.fst.comp rawDelimit) (PolyRaw.snd.comp (PolyRaw.of_bits polyFirstFrame))
  have packRest : PolyRaw fun p : List Bool × List Bool => delimit p.1 ++ afterFrame p.2 :=
    PolyRaw.append (PolyRaw.fst.comp rawDelimit) (PolyRaw.snd.comp (PolyRaw.of_bits polyAfterFrame))
  exact (PolyRaw.boolOp Bool.and (packFirst.comp first) (packRest.comp rest)).isPolyTime

/-! ### Membership in NP -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 14300 * (Polynomial.X + 1) ^ 3

private theorem verify_iff (x : List Bool) :
    connectedDominatingSetPlanarMaxDegreeFourDec x = true ↔
      ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true := by
  classical
  unfold connectedDominatingSetPlanarMaxDegreeFourDec
  cases hd : bitDecode (α := ConnectedDominatingSetInstance) x with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _ h
    simp [verify, GraphColoring.Verification.Top.decode_delimit_append, hd] at h
  | some i =>
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hS, hT, hm, ht⟩ := setTest_complete hw.1 hf
      obtain ⟨rs, hr, hb⟩ := ChromaticNumberPlanarMaxDegreeFour.drawingCheck_complete hw hd
      refine ⟨delimit (bitEncode c) ++ bitEncode rs, ?_, ?_⟩
      · have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le hd
        have hn := vertices_le_of_feasible hf
        have hcl := length_encode_cert_le (N := i.1) hS hT.le hm ht
        rw [List.length_append, length_delimit]
        simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have hN : i.1 ≤ 2 * (x.length + 1) := by omega
        have h1 : i.1 * i.1 ≤ 2 * (x.length + 1) * (2 * (x.length + 1)) := Nat.mul_le_mul hN hN
        have h2 : (x.length + 1) * (x.length + 1) ≤ (x.length + 1) ^ 3 := by
          rw [pow_succ, pow_two]
          exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have h3 : x.length + 1 ≤ (x.length + 1) * (x.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        nlinarith
      · simp [verify, GraphColoring.Verification.Top.decode_delimit_append, hd, hc, hr]
    · rintro ⟨w, -, h⟩
      rw [verify, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [GraphColoring.Verification.Top.decode_delimit_append, hd] at h1 h2
      cases hc : bitDecode (α := Cert) (firstFrame w) with
      | none => simp [hc] at h1
      | some c =>
        cases hr : bitDecode (α := Drawing) (afterFrame w) with
        | none => simp [hr] at h2
        | some rs =>
          simp only [hc, hr, Option.bind_some, Option.map_some, Option.elim_some] at h1 h2
          obtain ⟨hwf, hfe⟩ := setTest_sound h1
          exact ⟨ChromaticNumberPlanarMaxDegreeFour.drawingCheck_sound hwf h2, hfe⟩

/-- **CONNECTED DOMINATING SET on planar graphs of maximum degree 4 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem connectedDominatingSetPlanarMaxDegreeFour_mem_NP :
    connectedDominatingSetPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  ⟨bound, verify, polyVerify, verify_iff⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour
