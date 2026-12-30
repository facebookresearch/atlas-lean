/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# GEOMETRIC STEINER TREE belongs to NP

A certificate consists of a root point and a list of records `(v, p, d, w, s)`, where `v` is a
point in `ℤ × ℤ` (in positive/negative-part binary encoding), `p` is its parent point, `d` is a
depth, `w` is an integer upper bound on the discretized Euclidean distance between `v` and `p`,
and `s` is the suffix sum of weights from this record onward.

The verifier checks that the bound `B` is positive, every input terminal matches the root or some
record's vertex, every record's parent matches the root or a record of strictly smaller depth,
every record satisfies `(v.1 - p.1)² + (v.2 - p.2)² ≤ w²` (checked over `ℕ` without subtraction
or square roots), and the suffix sums chain to at most `B`. Soundness constructs a connected graph
on the distinct points whose spanning tree has total weight at most the sum of the record weights.

For completeness on instances with at least two distinct terminals, minimizing the vertex count of
a feasible tree forces every Steiner point to have degree at least `3` (by the triangle inequality
for the discretized Euclidean distance), yielding at most `2 |P| - 2` vertices in total. Path
lengths along the tree bound every vertex coordinate within `B` of a terminal, so each coordinate
encodes in `O(|x|)` bits and the whole certificate has at most `300 (|x| + 1)²` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GeometricTravelingSalesman (toInt point discreteDist)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumLeafSpanningTree (decode_shift length_encode_list_le)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

private abbrev Bits := List Bool
private abbrev EncPoint := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Entry := EncPoint × EncPoint × ℕ × ℕ × ℕ
private abbrev Cert := EncPoint × List Entry

private def zeroPoint : EncPoint := ((0, 0), (0, 0))
private def zeroEntry : Entry := (zeroPoint, zeroPoint, 0, 0, 0)

/-! ### Metric properties of the discretized Euclidean distance -/

private theorem discreteDist_le_iff (p q : ℤ × ℤ) (w : ℕ) :
    discreteDist p q ≤ w ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ (w : ℤ) ^ 2 := by
  unfold discreteDist
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  simp only [hw, true_and]
  exact_mod_cast Iff.rfl

private theorem discreteDist_triangle (p q r : ℤ × ℤ) :
    discreteDist p r ≤ discreteDist p q + discreteDist q r := by
  let a : ℝ := (p.1 - q.1 : ℤ)
  let b : ℝ := (p.2 - q.2 : ℤ)
  let c : ℝ := (q.1 - r.1 : ℤ)
  let d : ℝ := (q.2 - r.2 : ℤ)
  let u : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let v : ℝ := Real.sqrt (c ^ 2 + d ^ 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : a * c + b * d ≤ u * v := by
    by_cases h : a * c + b * d ≤ 0
    · nlinarith
    · have hsq : (a * c + b * d) ^ 2 ≤ (u * v) ^ 2 := by
        have hlag : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 =
            (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
        nlinarith [sq_nonneg (a * d - b * c)]
      nlinarith [mul_nonneg hu hv]
  have hsum : (a + c) ^ 2 + (b + d) ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  have hu_le : u ≤ (discreteDist p q : ℝ) := by
    unfold discreteDist
    have heq : a ^ 2 + b ^ 2 = (((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
      simp only [a, b]; push_cast; rfl
    simpa only [u, heq] using
      Nat.le_ceil (Real.sqrt (((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 : ℤ) : ℝ))
  have hv_le : v ≤ (discreteDist q r : ℝ) := by
    unfold discreteDist
    have heq : c ^ 2 + d ^ 2 = (((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2 : ℤ) : ℝ) := by
      simp only [c, d]; push_cast; rfl
    simpa only [v, heq] using
      Nat.le_ceil (Real.sqrt (((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2 : ℤ) : ℝ))
  have hbound : (((p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2 : ℤ) : ℝ) ≤
      ((discreteDist p q + discreteDist q r : ℕ) : ℝ) ^ 2 := by
    have h1 : (((p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2 : ℤ) : ℝ) = (a + c) ^ 2 + (b + d) ^ 2 := by
      simp only [a, b, c, d]
      push_cast
      ring
    rw [h1, Nat.cast_add]
    nlinarith
  rw [discreteDist_le_iff]
  exact_mod_cast hbound

private theorem natAbs_sub_le_discreteDist (p q : ℤ × ℤ) :
    (p.1 - q.1).natAbs ≤ discreteDist p q ∧ (p.2 - q.2).natAbs ≤ discreteDist p q := by
  have h := (discreteDist_le_iff p q (discreteDist p q)).mp le_rfl
  constructor
  · have h1 : ((p.1 - q.1).natAbs : ℤ) ^ 2 ≤ (discreteDist p q : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      nlinarith [sq_nonneg (p.2 - q.2)]
    have h2 : ((p.1 - q.1).natAbs : ℤ) ≤ (discreteDist p q : ℤ) := by nlinarith
    exact_mod_cast h2
  · have h1 : ((p.2 - q.2).natAbs : ℤ) ^ 2 ≤ (discreteDist p q : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      nlinarith [sq_nonneg (p.1 - q.1)]
    have h2 : ((p.2 - q.2).natAbs : ℤ) ≤ (discreteDist p q : ℤ) := by nlinarith
    exact_mod_cast h2

private theorem discreteDist_le_walk_sum {V : Finset (ℤ × ℤ)} {T : SimpleGraph {x // x ∈ V}}
    {u v : {x // x ∈ V}} (w : T.Walk u v) :
    discreteDist u.val v.val ≤ (w.edges.map fun e => edgeLength (e.map Subtype.val)).sum := by
  induction w with
  | nil => simp [discreteDist]
  | @cons a b c hab w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.map_mk,
      edgeLength, Sym2.lift_mk]
    exact (discreteDist_triangle a.val b.val c.val).trans (Nat.add_le_add_left ih _)

private theorem discreteDist_le_tree_weight {V : Finset (ℤ × ℤ)} {T : SimpleGraph {x // x ∈ V}}
    [DecidableRel T.Adj] (hT : T.IsTree) (u v : {x // x ∈ V}) :
    discreteDist u.val v.val ≤ ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) := by
  classical
  obtain ⟨w⟩ := hT.connected u v
  let p := w.toPath
  have h1 := discreteDist_le_walk_sum p.val
  have h2 : (p.val.edges.map fun e => edgeLength (e.map Subtype.val)).sum =
      ∑ e ∈ p.val.edges.toFinset, edgeLength (e.map Subtype.val) :=
    (List.sum_toFinset _ p.property.isTrail.edges_nodup).symm
  have hsub : p.val.edges.toFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact p.val.edges_subset_edgeSet (List.mem_toFinset.mp he)
  exact h1.trans (h2 ▸ Finset.sum_le_sum_of_subset hsub)

/-! ### Steiner point degree pruning -/

open Classical in
private theorem prune_deg_le_two {V : Finset (ℤ × ℤ)} {T : SimpleGraph {x // x ∈ V}}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ V.card) (q : {x // x ∈ V})
    (hd : T.degree q ≤ 2) :
    ∃ T' : SimpleGraph {x // x ∈ V.erase q.val}, T'.IsTree ∧
      ∑ e ∈ T'.edgeFinset, edgeLength (e.map Subtype.val) ≤
        ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) := by
  let V' := V.erase q.val
  let ι : {x // x ∈ V'} → {x // x ∈ V} := fun u => ⟨u.val, Finset.mem_of_mem_erase u.property⟩
  have hι_inj : Function.Injective ι := fun u v h =>
    Subtype.ext (congrArg (Subtype.val : {x // x ∈ V} → ℤ × ℤ) h)
  have hι_ne : ∀ u : {x // x ∈ V'}, ι u ≠ q := fun u h =>
    (Finset.mem_erase.mp u.property).1 (congrArg (Subtype.val : {x // x ∈ V} → ℤ × ℤ) h)
  have hV'_pos : 0 < V'.card := by
    have : V'.card = V.card - 1 := Finset.card_erase_of_mem q.property
    omega
  have hnonempty : Nonempty {x // x ∈ V'} := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hV'_pos
    exact ⟨⟨x, hx⟩⟩
  have : Nontrivial {x // x ∈ V} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have hdeg_pos : 1 ≤ T.degree q := hT.connected.preconnected.degree_pos_of_nontrivial q
  by_cases hd1 : T.degree q = 1
  · -- Degree-1 Steiner point: remove `q` from the vertex set.
    let G : SimpleGraph {x // x ∈ V'} := SimpleGraph.comap ι T
    let e : {x // x ∈ V'} ≃ ({q}ᶜ : Set {x // x ∈ V}) :=
      { toFun := fun u => ⟨ι u, hι_ne u⟩
        invFun := fun u => ⟨u.val.val, Finset.mem_erase.mpr
          ⟨fun h => u.property (Subtype.ext h), u.val.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hconn : G.Connected :=
      (SimpleGraph.Iso.comap e (T.induce ({q}ᶜ : Set {x // x ∈ V}))).connected_iff.mpr
        (hT.connected.induce_compl_singleton_of_degree_eq_one hd1)
    obtain ⟨T', hle, hT'⟩ := hconn.exists_isTree_le
    refine ⟨T', hT', ?_⟩
    have hsub : T'.edgeFinset.image (Sym2.map ι) ⊆ T.edgeFinset := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      induction e' using Sym2.ind with
      | _ u v => exact hle he'
    have hsum : ∑ e ∈ T'.edgeFinset, edgeLength (e.map Subtype.val) =
        ∑ e ∈ T'.edgeFinset.image (Sym2.map ι), edgeLength (e.map Subtype.val) := by
      rw [Finset.sum_image (fun a _ b _ hab => Sym2.map.injective hι_inj hab)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Sym2.map_map]
      rfl
    rw [hsum]
    exact Finset.sum_le_sum_of_subset hsub
  · -- Degree-2 Steiner point: bypass `q` by adding the direct edge between its two neighbours.
    have hd2 : (T.neighborFinset q).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨a, b, hab, hN⟩ := Finset.card_eq_two.mp hd2
    have hqa : T.Adj q a := (T.mem_neighborFinset q a).mp (by simp [hN])
    have hqb : T.Adj q b := (T.mem_neighborFinset q b).mp (by simp [hN])
    let a' : {x // x ∈ V'} := ⟨a.val, Finset.mem_erase.mpr
      ⟨fun h => hqa.ne.symm (Subtype.ext h), a.property⟩⟩
    let b' : {x // x ∈ V'} := ⟨b.val, Finset.mem_erase.mpr
      ⟨fun h => hqb.ne.symm (Subtype.ext h), b.property⟩⟩
    have hab' : a' ≠ b' := fun h =>
      hab (Subtype.ext (congrArg (Subtype.val : {x // x ∈ V'} → ℤ × ℤ) h))
    let G : SimpleGraph {x // x ∈ V'} := SimpleGraph.comap ι T ⊔ SimpleGraph.edge a' b'
    have hreach : ∀ (n : ℕ) (u v : {x // x ∈ V'}) (p : T.Walk (ι u) (ι v)),
        p.IsPath → p.length ≤ n → G.Reachable u v := by
      intro n
      induction n with
      | zero =>
        intro u v p _ hlen
        have hp : p.length = 0 := by omega
        have heq : ι u = ι v := SimpleGraph.Walk.eq_of_length_eq_zero hp
        rw [hι_inj heq]
      | succ n ih =>
        intro u v p hp hlen
        generalize hs : ι u = s at p hp hlen
        generalize ht : ι v = t at p hp hlen
        cases p with
        | nil =>
          rw [hι_inj (hs.trans ht.symm)]
        | @cons _ x _ hux p' =>
          subst hs
          by_cases hxq : x = q
          · subst x
            cases p' with
            | nil => exact absurd ht (hι_ne v)
            | @cons _ y _ hqy p'' =>
              subst ht
              have hne_uy : ι u ≠ y := by
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
                  not_or] at hnd
                exact fun heq => hnd.1.2 (heq ▸ p''.start_mem_support)
              have huN : ι u = a ∨ ι u = b := by
                have := (T.mem_neighborFinset q (ι u)).mpr hux.symm
                simpa [hN] using this
              have hyN : y = a ∨ y = b := by
                have := (T.mem_neighborFinset q y).mpr hqy
                simpa [hN] using this
              have hy_ne : y ≠ q := hqy.ne.symm
              let y' : {x // x ∈ V'} := ⟨y.val, Finset.mem_erase.mpr
                ⟨fun h => hy_ne (Subtype.ext h), y.property⟩⟩
              have huy' : G.Adj u y' := by
                rcases huN with hua | hub <;> rcases hyN with hya | hyb
                · exact absurd (hua.trans hya.symm) hne_uy
                · have hu' : u = a' := hι_inj hua
                  have hy' : y' = b' := hι_inj hyb
                  exact Or.inr ((SimpleGraph.edge_adj a' b' u y').mpr
                    ⟨Or.inl ⟨hu', hy'⟩, by rwa [hu', hy']⟩)
                · have hu' : u = b' := hι_inj hub
                  have hy' : y' = a' := hι_inj hya
                  exact Or.inr ((SimpleGraph.edge_adj a' b' u y').mpr
                    ⟨Or.inr ⟨hu', hy'⟩, by rw [hu', hy']; exact hab'.symm⟩)
                · exact absurd (hub.trans hyb.symm) hne_uy
              have hlen'' : p''.length ≤ n := by simp at hlen; omega
              exact huy'.reachable.trans (ih y' v p'' hp.of_cons.of_cons hlen'')
          · subst ht
            let x' : {x // x ∈ V'} := ⟨x.val, Finset.mem_erase.mpr
              ⟨fun h => hxq (Subtype.ext h), x.property⟩⟩
            have hux' : G.Adj u x' := Or.inl hux
            have hlen' : p'.length ≤ n := by simp at hlen; omega
            exact hux'.reachable.trans (ih x' v p' hp.of_cons hlen')
    have hconn : G.Connected :=
      SimpleGraph.connected_iff G |>.mpr ⟨fun u v => by
        obtain ⟨w⟩ := hT.connected (ι u) (ι v)
        exact hreach _ u v w.toPath.val w.toPath.property le_rfl, hnonempty⟩
    obtain ⟨T', hle, hT'⟩ := hconn.exists_isTree_le
    refine ⟨T', hT', ?_⟩
    have hle_sum : ∑ e ∈ T'.edgeFinset, edgeLength (e.map Subtype.val) ≤
        ∑ e ∈ G.edgeFinset, edgeLength (e.map Subtype.val) :=
      Finset.sum_le_sum_of_subset (SimpleGraph.edgeFinset_mono hle)
    refine hle_sum.trans ?_
    have hab_mem : s(a', b') ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact Or.inr ((SimpleGraph.edge_adj a' b' a' b').mpr ⟨Or.inl ⟨rfl, rfl⟩, hab'⟩)
    have hqa_mem : s(q, a) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hqa
    have hqb_mem : s(q, b) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hqb
    have hqab_ne : s(q, b) ≠ s(q, a) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, hba⟩ | ⟨hqb', _⟩
      · exact hab hba.symm
      · exact hqa.ne hqb'
    have hqb_er : s(q, b) ∈ T.edgeFinset.erase s(q, a) :=
      Finset.mem_erase.mpr ⟨hqab_ne, hqb_mem⟩
    have hsub : (G.edgeFinset.erase s(a', b')).image (Sym2.map ι) ⊆
        (T.edgeFinset.erase s(q, a)).erase s(q, b) := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hne', hm'⟩ := Finset.mem_erase.mp he'
      rw [SimpleGraph.mem_edgeFinset] at hm'
      induction e' using Sym2.ind with
      | _ u v =>
        have hTuv : T.Adj (ι u) (ι v) := by
          rcases hm' with h | h
          · exact h
          · rw [SimpleGraph.edge_adj] at h
            rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd rfl hne'
            · exact absurd Sym2.eq_swap hne'
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
          ⟨?_, (SimpleGraph.mem_edgeFinset).mpr hTuv⟩⟩
        · intro h
          rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact hι_ne u hu
          · exact hι_ne v hv
        · intro h
          rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact hι_ne u hu
          · exact hι_ne v hv
    have hG_split := Finset.add_sum_erase G.edgeFinset
      (fun e => edgeLength (e.map Subtype.val)) hab_mem
    have hT_split1 := Finset.add_sum_erase T.edgeFinset
      (fun e => edgeLength (e.map Subtype.val)) hqa_mem
    have hT_split2 := Finset.add_sum_erase (T.edgeFinset.erase s(q, a))
      (fun e => edgeLength (e.map Subtype.val)) hqb_er
    have her_le : ∑ e ∈ G.edgeFinset.erase s(a', b'), edgeLength (e.map Subtype.val) ≤
        ∑ e ∈ (T.edgeFinset.erase s(q, a)).erase s(q, b), edgeLength (e.map Subtype.val) := by
      have himg : ∑ e ∈ G.edgeFinset.erase s(a', b'), edgeLength (e.map Subtype.val) =
          ∑ e ∈ (G.edgeFinset.erase s(a', b')).image (Sym2.map ι),
            edgeLength (e.map Subtype.val) := by
        rw [Finset.sum_image (fun x _ y _ hxy => Sym2.map.injective hι_inj hxy)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Sym2.map_map]
        rfl
      rw [himg]
      exact Finset.sum_le_sum_of_subset hsub
    have htri : edgeLength (s(a', b').map Subtype.val) ≤
        edgeLength (s(q, a).map Subtype.val) + edgeLength (s(q, b).map Subtype.val) := by
      simp only [Sym2.map_mk, edgeLength, Sym2.lift_mk, a', b']
      rw [discreteDist_comm q.val a.val]
      exact discreteDist_triangle a.val q.val b.val
    omega

open Classical in
private theorem exists_reduced_tree (P : Finset (ℤ × ℤ)) (B : ℕ) (hP2 : 2 ≤ P.card)
    (hfeas : ∃ Q : Finset (ℤ × ℤ), ∃ T : SimpleGraph {x // x ∈ P ∪ Q}, T.IsTree ∧
      ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) ≤ B) :
    ∃ V : Finset (ℤ × ℤ), P ⊆ V ∧ V.card ≤ 2 * P.card ∧
      ∃ T : SimpleGraph {x // x ∈ V}, T.IsTree ∧
        ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) ≤ B := by
  let Φ (n : ℕ) : Prop :=
    ∃ V : Finset (ℤ × ℤ), V.card = n ∧ P ⊆ V ∧
      ∃ T : SimpleGraph {x // x ∈ V}, T.IsTree ∧
        ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) ≤ B
  have hex : ∃ n, Φ n := by
    obtain ⟨Q, T, hT, hw⟩ := hfeas
    exact ⟨(P ∪ Q).card, P ∪ Q, rfl, Finset.subset_union_left, T, hT, hw⟩
  let n := Nat.find hex
  obtain ⟨V, hVcard, hPV, T, hT, hw⟩ := Nat.find_spec hex
  have hV2 : 2 ≤ V.card := hP2.trans (Finset.card_le_card hPV)
  have hdeg3 : ∀ q : {x // x ∈ V}, q.val ∉ P → 3 ≤ T.degree q := by
    intro q hqP
    by_contra hlt
    have hd : T.degree q ≤ 2 := by omega
    obtain ⟨T', hT', hw'⟩ := prune_deg_le_two hT hV2 q hd
    have hV'card : (V.erase q.val).card = n - 1 := by
      rw [Finset.card_erase_of_mem q.property, hVcard]
    have hPV' : P ⊆ V.erase q.val := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hqP (heq ▸ hx), hPV hx⟩
    have hlt' : n - 1 < n := by omega
    exact Nat.find_min hex hlt' ⟨V.erase q.val, hV'card, hPV', T', hT', hw'.trans hw⟩
  have : Nontrivial {x // x ∈ V} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have hdeg1 : ∀ v : {x // x ∈ V}, 1 ≤ T.degree v :=
    fun v => hT.connected.preconnected.degree_pos_of_nontrivial v
  have hshake : ∑ v : {x // x ∈ V}, T.degree v = 2 * (V.card - 1) := by
    have hce := hT.card_edgeFinset
    simp only [Fintype.card_coe] at hce
    rw [T.sum_degrees_eq_twice_card_edges]
    omega
  let S_P : Finset {x // x ∈ V} := Finset.univ.filter fun v => v.val ∈ P
  let S_Q : Finset {x // x ∈ V} := Finset.univ.filter fun v => v.val ∉ P
  have hcardP : S_P.card = P.card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hPV hx⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hcardPQ : S_P.card + S_Q.card = V.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _)]
    have hun : S_P ∪ S_Q = Finset.univ := Finset.filter_union_filter_not_eq _ _
    rw [hun, Finset.card_univ, Fintype.card_coe]
  have hsum_split : ∑ v ∈ S_P, T.degree v + ∑ v ∈ S_Q, T.degree v =
      ∑ v : {x // x ∈ V}, T.degree v :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : {x // x ∈ V} => v.val ∈ P) _
  have hlowP : S_P.card ≤ ∑ v ∈ S_P, T.degree v := by
    simpa using Finset.card_nsmul_le_sum S_P _ 1 fun v _ => hdeg1 v
  have hlowQ : 3 * S_Q.card ≤ ∑ v ∈ S_Q, T.degree v := by
    simpa [mul_comm] using Finset.card_nsmul_le_sum S_Q _ 3 fun v hv =>
      hdeg3 v (Finset.mem_filter.mp hv).2
  refine ⟨V, hPV, by omega, T, hT, hw⟩

/-! ### Decoded check, soundness and completeness -/

private def sameInt (a b : ℕ × ℕ) : Bool := decide (a.1 + b.2 = b.1 + a.2)

private theorem sameInt_iff (a b : ℕ × ℕ) : sameInt a b = true ↔ toInt a = toInt b := by
  simp only [sameInt, decide_eq_true_eq, toInt]
  omega

private def samePoint (a b : EncPoint) : Bool := sameInt a.1 b.1 && sameInt a.2 b.2

private theorem samePoint_iff (a b : EncPoint) : samePoint a b = true ↔ point a = point b := by
  simp only [samePoint, Bool.and_eq_true, sameInt_iff, point, Prod.mk.injEq]

private def distLe (a b : EncPoint) (w : ℕ) : Bool :=
  let ax := a.1.1 + b.1.2
  let bx := b.1.1 + a.1.2
  let ay := a.2.1 + b.2.2
  let by' := b.2.1 + a.2.2
  !decide (w * w + (ax * bx + ax * bx) + (ay * by' + ay * by') <
    ax * ax + bx * bx + ay * ay + by' * by')

private theorem distLe_iff (a b : EncPoint) (w : ℕ) :
    distLe a b w = true ↔ discreteDist (point a) (point b) ≤ w := by
  rw [discreteDist_le_iff]
  simp only [distLe, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  let ax : ℤ := (a.1.1 + b.1.2 : ℕ)
  let bx : ℤ := (b.1.1 + a.1.2 : ℕ)
  let ay : ℤ := (a.2.1 + b.2.2 : ℕ)
  let by' : ℤ := (b.2.1 + a.2.2 : ℕ)
  have hx : (point a).1 - (point b).1 = ax - bx := by
    simp only [point, toInt, ax, bx]; push_cast; ring
  have hy : (point a).2 - (point b).2 = ay - by' := by
    simp only [point, toInt, ay, by']; push_cast; ring
  rw [hx, hy]
  have hcast : (a.1.1 + b.1.2) * (a.1.1 + b.1.2) + (b.1.1 + a.1.2) * (b.1.1 + a.1.2) +
      (a.2.1 + b.2.2) * (a.2.1 + b.2.2) + (b.2.1 + a.2.2) * (b.2.1 + a.2.2) ≤
      w * w + ((a.1.1 + b.1.2) * (b.1.1 + a.1.2) + (a.1.1 + b.1.2) * (b.1.1 + a.1.2)) +
      ((a.2.1 + b.2.2) * (b.2.1 + a.2.2) + (a.2.1 + b.2.2) * (b.2.1 + a.2.2)) ↔
      ax * ax + bx * bx + ay * ay + by' * by' ≤
      (w : ℤ) * (w : ℤ) + (ax * bx + ax * bx) + (ay * by' + ay * by') := by
    simp only [ax, bx, ay, by']
    norm_cast
  rw [hcast]
  constructor <;> intro h <;> nlinarith

private def covers (c : Cert) (a : EncPoint) : Bool :=
  samePoint a c.1 || c.2.any fun e => samePoint a e.1

private def hasParent (c : Cert) (e : Entry) : Bool :=
  samePoint e.2.1 c.1 ||
    c.2.any fun p => decide (p.2.2.1 < e.2.2.1) && samePoint p.1 e.2.1

private def entryOk (c : Cert) (e : Entry) : Bool :=
  hasParent c e && distLe e.1 e.2.1 e.2.2.2.1

private def chainOk (B : ℕ) (es : List Entry) : Bool :=
  es.isEmpty ||
    ((es.zip (es.tail ++ [zeroEntry])).all
        (fun p => decide (p.1.2.2.2.1 + p.2.2.2.2.2 = p.1.2.2.2.2)) &&
      !decide (B < (es.headD zeroEntry).2.2.2.2))

private def check (i : GeometricSteinerTreeInstance) (c : Cert) : Bool :=
  decide (0 < i.2) && i.1.all (covers c) && c.2.all (entryOk c) && chainOk i.2 c.2

private theorem sum_eq_of_zip (e : Entry) (es : List Entry)
    (h : ∀ p ∈ (e :: es).zip (es ++ [zeroEntry]), p.1.2.2.2.1 + p.2.2.2.2.2 = p.1.2.2.2.2) :
    ((e :: es).map fun x => x.2.2.2.1).sum = e.2.2.2.2 := by
  induction es generalizing e with
  | nil =>
    have h0 := h (e, zeroEntry) (by simp)
    simpa [zeroEntry] using h0
  | cons e' es ih =>
    have h1 : e.2.2.2.1 + e'.2.2.2.2 = e.2.2.2.2 := h (e, e') (by simp)
    have h2 := ih e' fun p hp => h p (by simp [hp])
    simp only [List.map_cons, List.sum_cons] at h2 ⊢
    omega

private theorem sum_le_of_chainOk {B : ℕ} {es : List Entry} (h : chainOk B es = true) :
    (es.map fun x => x.2.2.2.1).sum ≤ B := by
  cases es with
  | nil => simp
  | cons e es =>
    simp only [chainOk, List.isEmpty_cons, Bool.false_or, List.tail_cons, List.headD_cons,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rw [sum_eq_of_zip e es h.1]
    have hle : ¬ B < e.2.2.2.2 := decide_eq_false_iff_not.mp h.2
    omega

private theorem sound {i : GeometricSteinerTreeInstance} {c : Cert} (hc : check i c = true) :
    WellFormed i ∧ GeometricSteinerTreeFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hB, hcov⟩, hent⟩, hchain⟩ := hc
  let V : Finset (ℤ × ℤ) := insert (point c.1) (c.2.map fun e => point e.1).toFinset
  have hPV : points i ⊆ V := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hca := hcov a ha
    simp only [covers, Bool.or_eq_true, samePoint_iff, List.any_eq_true] at hca
    rcases hca with h | ⟨e, he, h⟩
    · exact h ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, h.symm⟩))
  have hUV : points i ∪ V = V := Finset.union_eq_right.mpr hPV
  have hmem_r : point c.1 ∈ points i ∪ V := by
    rw [hUV]
    exact Finset.mem_insert_self _ _
  have hmem_v : ∀ e ∈ c.2, point e.1 ∈ points i ∪ V := fun e he => by
    rw [hUV]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
  let G : SimpleGraph {x // x ∈ points i ∪ V} :=
    { Adj := fun u v => u ≠ v ∧ ∃ e ∈ c.2,
        (point e.1 = u.val ∧ point e.2.1 = v.val) ∨ (point e.1 = v.val ∧ point e.2.1 = u.val)
      symm := ⟨fun u v ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
  let root : {x // x ∈ points i ∪ V} := ⟨point c.1, hmem_r⟩
  have hreach : ∀ d : ℕ, ∀ e, ∀ he : e ∈ c.2, e.2.2.1 = d →
      G.Reachable ⟨point e.1, hmem_v e he⟩ root := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro e he hd
      have hpe := (Bool.and_eq_true _ _).mp (hent e he) |>.1
      simp only [hasParent, Bool.or_eq_true, samePoint_iff, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hpe
      rcases hpe with hr | ⟨p, hp, hlt, hpeq⟩
      · by_cases heq : point e.1 = point c.1
        · exact (Subtype.ext heq : (⟨point e.1, hmem_v e he⟩ : _) = root) ▸
            SimpleGraph.Reachable.refl _
        · have hadj : G.Adj ⟨point e.1, hmem_v e he⟩ root :=
            ⟨fun h => heq (congrArg Subtype.val h), e, he, Or.inl ⟨rfl, hr⟩⟩
          exact hadj.reachable
      · have hpr := ih p.2.2.1 (hd ▸ hlt) p hp rfl
        by_cases heq : point e.1 = point p.1
        · exact (Subtype.ext heq : (⟨point e.1, hmem_v e he⟩ : _) = ⟨point p.1, hmem_v p hp⟩) ▸ hpr
        · have hadj : G.Adj ⟨point e.1, hmem_v e he⟩ ⟨point p.1, hmem_v p hp⟩ :=
            ⟨fun h => heq (congrArg Subtype.val h), e, he, Or.inl ⟨rfl, hpeq.symm⟩⟩
          exact hadj.reachable.trans hpr
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨root, fun v => ?_⟩
    have hv : v.val ∈ V := (Finset.mem_union.mp v.property).elim (fun h => hPV h) id
    rcases Finset.mem_insert.mp hv with hr | hm
    · have hv' : v = root := Subtype.ext hr
      rw [hv']
    · obtain ⟨e, he, hve⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      have hv' : v = ⟨point e.1, hmem_v e he⟩ := Subtype.ext hve.symm
      rw [hv']
      exact (hreach e.2.2.1 e he rfl).symm
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  refine ⟨hB, V, T, hT, ?_⟩
  have hTleG : ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) ≤
      ∑ e ∈ G.edgeFinset, edgeLength (e.map Subtype.val) :=
    Finset.sum_le_sum_of_subset (SimpleGraph.edgeFinset_mono hle)
  -- Each edge of `G` is witnessed by some entry of `c.2`; that assignment is injective.
  have hex_idx : ∀ e : G.edgeFinset,
      ∃ j : Fin c.2.length, s(point c.2[j].1, point c.2[j].2.1) = e.val.map Subtype.val := by
    intro ⟨e, he⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, ent, hent_mem, hpair⟩ := he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hent_mem
      refine ⟨⟨j, hj⟩, ?_⟩
      simp only [Sym2.map_mk]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2, Sym2.eq_swap]
  let pick : G.edgeFinset → Fin c.2.length := fun e => (hex_idx e).choose
  have hpick_spec : ∀ e : G.edgeFinset,
      s(point c.2[pick e].1, point c.2[pick e].2.1) = e.val.map Subtype.val :=
    fun e => (hex_idx e).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ h
    have hmap : e₁.val.map Subtype.val = e₂.val.map Subtype.val := by
      rw [← hpick_spec e₁, ← hpick_spec e₂]
      simp only [h]
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective hmap)
  have hG_le : ∑ e ∈ G.edgeFinset, edgeLength (e.map Subtype.val) ≤
      (c.2.map fun e => e.2.2.2.1).sum := by
    rw [← Finset.sum_coe_sort G.edgeFinset]
    have h1 : ∑ e : G.edgeFinset, edgeLength (e.val.map Subtype.val) ≤
        ∑ e : G.edgeFinset, c.2[pick e].2.2.2.1 := by
      refine Finset.sum_le_sum fun e _ => ?_
      conv_lhs => rw [← hpick_spec e]
      simp only [edgeLength, Sym2.lift_mk]
      have hd := ((Bool.and_eq_true _ _).mp (hent _ (List.getElem_mem (pick e).isLt))).2
      exact (distLe_iff _ _ _).mp hd
    have h2 : ∑ e : G.edgeFinset, c.2[pick e].2.2.2.1 =
        ∑ j ∈ Finset.univ.image pick, c.2[j].2.2.2.1 :=
      (Finset.sum_image (f := fun j : Fin c.2.length => c.2[j].2.2.2.1)
        fun a _ b _ hab => hpick_inj hab).symm
    have h3 : ∑ j ∈ Finset.univ.image pick, c.2[j].2.2.2.1 ≤
        ∑ j : Fin c.2.length, c.2[j].2.2.2.1 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h4 : ∑ j : Fin c.2.length, c.2[j].2.2.2.1 = (c.2.map fun e => e.2.2.2.1).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ofFn_getElem_eq_map c.2 fun e => e.2.2.2.1
    omega
  exact hTleG.trans (hG_le.trans (sum_le_of_chainOk hchain))

/-! ### Constructing a short certificate for a feasible instance -/

private def encInt (z : ℤ) : ℕ × ℕ :=
  if 0 ≤ z then (z.toNat, 0) else (0, (-z).toNat)

private theorem toInt_encInt (z : ℤ) : toInt (encInt z) = z := by
  unfold encInt toInt
  split <;> omega

private theorem encInt_le_natAbs (z : ℤ) :
    (encInt z).1 ≤ z.natAbs ∧ (encInt z).2 ≤ z.natAbs := by
  unfold encInt
  split <;> omega

private def encPt (p : ℤ × ℤ) : EncPoint := (encInt p.1, encInt p.2)

private theorem point_encPt (p : ℤ × ℤ) : point (encPt p) = p :=
  Prod.ext (toInt_encInt p.1) (toInt_encInt p.2)

private def rawWeight (l : List (EncPoint × EncPoint × ℕ × ℕ)) : ℕ :=
  (l.map fun e => e.2.2.2).sum

private def attachSuffix : List (EncPoint × EncPoint × ℕ × ℕ) → List Entry
  | [] => []
  | (v, p, d, w) :: t => (v, p, d, w, w + rawWeight t) :: attachSuffix t

private theorem attachSuffix_length (l : List (EncPoint × EncPoint × ℕ × ℕ)) :
    (attachSuffix l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨v, p, d, w⟩
    simp [attachSuffix, ih]

private theorem attachSuffix_head_sum (l : List (EncPoint × EncPoint × ℕ × ℕ)) :
    ((attachSuffix l).headD zeroEntry).2.2.2.2 = rawWeight l := by
  cases l with
  | nil => rfl
  | cons a t =>
    rcases a with ⟨v, p, d, w⟩
    simp [attachSuffix, rawWeight]

private theorem attachSuffix_chain (l : List (EncPoint × EncPoint × ℕ × ℕ)) :
    ∀ p ∈ (attachSuffix l).zip ((attachSuffix l).tail ++ [zeroEntry]),
      p.1.2.2.2.1 + p.2.2.2.2.2 = p.1.2.2.2.2 := by
  induction l with
  | nil => simp [attachSuffix]
  | cons a t ih =>
    rcases a with ⟨v, p, d, w⟩
    simp only [attachSuffix, List.tail_cons]
    cases t with
    | nil => simp [attachSuffix, zeroEntry, rawWeight]
    | cons b t' =>
      rcases b with ⟨v', p', d', w'⟩
      simp only [attachSuffix, List.cons_append, List.zip_cons_cons, List.mem_cons]
      rintro x (rfl | hx)
      · simp [rawWeight]
      · exact ih x (by simpa [attachSuffix] using hx)

private theorem attachSuffix_mem_iff (l : List (EncPoint × EncPoint × ℕ × ℕ)) (e : Entry) :
    e ∈ attachSuffix l → ∃ s, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ l ∧ e.2.2.2.2 = s ∧
      s ≤ rawWeight l := by
  induction l with
  | nil => simp [attachSuffix]
  | cons a t ih =>
    rcases a with ⟨v, p, d, w⟩
    simp only [attachSuffix, List.mem_cons]
    rintro (rfl | h)
    · exact ⟨w + rawWeight t, Or.inl rfl, rfl, by simp [rawWeight]⟩
    · obtain ⟨s, hm, heq, hs⟩ := ih h
      exact ⟨s, Or.inr hm, heq, hs.trans (by simp [rawWeight])⟩

private theorem attachSuffix_of_mem (l : List (EncPoint × EncPoint × ℕ × ℕ))
    {a : EncPoint × EncPoint × ℕ × ℕ} (ha : a ∈ l) :
    ∃ s, (a.1, a.2.1, a.2.2.1, a.2.2.2, s) ∈ attachSuffix l := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rcases b with ⟨v, p, d, w⟩
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨w + rawWeight t, by simp [attachSuffix]⟩
    · obtain ⟨s, hs⟩ := ih ht
      exact ⟨s, List.mem_cons_of_mem _ hs⟩

private theorem complete {i : GeometricSteinerTreeInstance} (hw : WellFormed i)
    (hf : GeometricSteinerTreeFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.2.length ≤ 2 * i.1.length ∧
      (∀ e ∈ c.2, e.2.2.1 < 2 * i.1.length ∧ e.2.2.2.1 ≤ i.2 ∧ e.2.2.2.2 ≤ i.2) ∧
      ((c.1 = zeroPoint ∧ c.2 = []) ∨
        ∃ a₀ ∈ i.1,
          (point c.1).1.natAbs ≤ (point a₀).1.natAbs + i.2 ∧
          (point c.1).2.natAbs ≤ (point a₀).2.natAbs + i.2 ∧
          ∀ e ∈ c.2,
            (point e.1).1.natAbs ≤ (point a₀).1.natAbs + i.2 ∧
            (point e.1).2.natAbs ≤ (point a₀).2.natAbs + i.2 ∧
            (point e.2.1).1.natAbs ≤ (point a₀).1.natAbs + i.2 ∧
            (point e.2.1).2.natAbs ≤ (point a₀).2.natAbs + i.2 ∧
            e.1 = encPt (point e.1) ∧ e.2.1 = encPt (point e.2.1)) ∧
      c.1 = encPt (point c.1) := by
  classical
  by_cases hP0 : (points i).card = 0
  · have hi0 : i.1 = [] := by
      cases hl : i.1 with
      | nil => rfl
      | cons a l =>
        have : point a ∈ points i := by simp [points, hl]
        have := Finset.card_pos.mpr ⟨point a, this⟩
        omega
    refine ⟨(zeroPoint, []), ?_, by simp, by simp, Or.inl ⟨rfl, rfl⟩, rfl⟩
    simp [check, chainOk, hi0, show 0 < i.2 from hw]
  by_cases hP1 : (points i).card = 1
  · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hP1
    have hp₀_mem : p₀ ∈ points i := by simp [hp₀]
    obtain ⟨a₀, ha₀, ha₀_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hp₀_mem)
    refine ⟨(encPt p₀, []), ?_, by simp, by simp, Or.inr ⟨a₀, ha₀, ?_, ?_, by simp⟩,
      by rw [point_encPt]⟩
    · simp only [check, chainOk, List.isEmpty_nil, Bool.true_or, Bool.and_true,
        List.all_nil, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hw, fun a ha => ?_⟩
      have hpa : point a = p₀ := Finset.mem_singleton.mp (hp₀ ▸ List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨a, ha, rfl⟩))
      simp [covers, samePoint_iff, point_encPt, hpa]
    · rw [point_encPt, ha₀_eq]; omega
    · rw [point_encPt, ha₀_eq]; omega
  · have hP2 : 2 ≤ (points i).card := by omega
    obtain ⟨V, hPV, hVcard, T, hT, hweight⟩ := exists_reduced_tree (points i) i.2 hP2 hf
    have hPcard_le : (points i).card ≤ i.1.length :=
      (List.toFinset_card_le _).trans (by simp)
    have hV_le_len : V.card ≤ 2 * i.1.length := hVcard.trans (by omega)
    obtain ⟨p₀, hp₀P⟩ := Finset.card_pos.mp (by omega : 0 < (points i).card)
    obtain ⟨a₀, ha₀, ha₀_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hp₀P)
    let root : {x // x ∈ V} := ⟨p₀, hPV hp₀P⟩
    have hcoord : ∀ v : {x // x ∈ V},
        v.val.1.natAbs ≤ (point a₀).1.natAbs + i.2 ∧
        v.val.2.natAbs ≤ (point a₀).2.natAbs + i.2 := by
      intro v
      have hd := (discreteDist_le_tree_weight hT v root).trans hweight
      have ha := natAbs_sub_le_discreteDist v.val root.val
      have hr1 : root.val.1 = (point a₀).1 := congrArg Prod.fst ha₀_eq.symm
      have hr2 : root.val.2 = (point a₀).2 := congrArg Prod.snd ha₀_eq.symm
      rw [hr1] at ha
      rw [hr2] at ha
      omega
    have hparent : ∀ u : {x // x ∈ V}, u ≠ root →
        ∃ p : {x // x ∈ V}, T.Adj u p ∧ T.dist root p + 1 = T.dist root u :=
      fun u hu => SimpleGraph.exists_parent hT.connected hu
    let par (u : {x // x ∈ V}) : {x // x ∈ V} :=
      if hu : u = root then root else (hparent u hu).choose
    have hpar_adj : ∀ u : {x // x ∈ V}, u ≠ root → T.Adj u (par u) := fun u hu => by
      simp only [par, dite_eq_right hu]
      exact (hparent u hu).choose_spec.1
    have hpar_dist : ∀ u : {x // x ∈ V}, u ≠ root → T.dist root (par u) + 1 = T.dist root u :=
      fun u hu => by
        simp only [par, dite_eq_right hu]
        exact (hparent u hu).choose_spec.2
    let others : List {x // x ∈ V} := (Finset.univ.erase root).toList
    have hothers_nd : others.Nodup := Finset.nodup_toList _
    have hothers_mem : ∀ u : {x // x ∈ V}, u ∈ others ↔ u ≠ root := fun u => by
      simp [others]
    have hothers_len : others.length = V.card - 1 := by
      simp [others, Finset.card_erase_of_mem]
    let mkRow (u : {x // x ∈ V}) : EncPoint × EncPoint × ℕ × ℕ :=
      (encPt u.val, encPt (par u).val, T.dist root u, discreteDist u.val (par u).val)
    let raw := others.map mkRow
    let es := attachSuffix raw
    -- The parent edges of `others` inject into `T.edgeFinset`, so their weight sum is at most `B`.
    have hraw_le : rawWeight raw ≤ i.2 := by
      have hinj : ∀ u ∈ Finset.univ.erase root, ∀ v ∈ Finset.univ.erase root,
          s(u, par u) = s(v, par v) → u = v := by
        intro u hu v hv heq
        have hu' : u ≠ root := (Finset.mem_erase.mp hu).1
        have hv' : v ≠ root := (Finset.mem_erase.mp hv).1
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨huv, hvu⟩
        · rfl
        · have d1 := hpar_dist u hu'
          have d2 := hpar_dist v hv'
          rw [← huv] at d2
          rw [hvu] at d1
          omega
      have hsub : (Finset.univ.erase root).image (fun u => s(u, par u)) ⊆ T.edgeFinset := by
        intro e he
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        exact (SimpleGraph.mem_edgeFinset).mpr (hpar_adj u (Finset.mem_erase.mp hu).1)
      have hsum_eq : rawWeight raw =
          ∑ u ∈ Finset.univ.erase root, edgeLength (s(u, par u).map Subtype.val) := by
        unfold rawWeight raw
        rw [List.map_map, ← List.sum_toFinset _ hothers_nd]
        have htf : others.toFinset = Finset.univ.erase root := by
          ext u; simp [others]
        rw [htf]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [mkRow, edgeLength]
      have himg := Finset.sum_image
        (f := fun e : Sym2 {x // x ∈ V} => edgeLength (e.map Subtype.val))
        (g := fun u => s(u, par u)) hinj
      rw [hsum_eq, ← himg]
      exact (Finset.sum_le_sum_of_subset hsub).trans hweight
    have hdist_lt : ∀ u : {x // x ∈ V}, T.dist root u < V.card := by
      intro u
      obtain ⟨p, hp, hd⟩ := hT.connected.exists_path_of_dist root u
      have := hp.length_lt
      rw [hd, Fintype.card_coe] at this
      exact this
    have hchk : check i (encPt root.val, es) = true := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hw, ?_⟩, ?_⟩, ?_⟩
      · intro a ha
        have hpaV : point a ∈ V := hPV (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))
        let u : {x // x ∈ V} := ⟨point a, hpaV⟩
        simp only [covers, Bool.or_eq_true, samePoint_iff, List.any_eq_true, point_encPt]
        by_cases hur : u = root
        · exact Or.inl (congrArg Subtype.val hur)
        · obtain ⟨s, hs⟩ := attachSuffix_of_mem raw (List.mem_map.mpr
            ⟨u, (hothers_mem u).mpr hur, rfl⟩)
          exact Or.inr ⟨_, hs, by simp [mkRow, point_encPt, u]⟩
      · intro e he
        obtain ⟨s, hm, -, -⟩ := attachSuffix_mem_iff raw e he
        obtain ⟨u, hu, hrow⟩ := List.mem_map.mp hm
        have hur : u ≠ root := (hothers_mem u).mp hu
        have he1 : e.1 = encPt u.val := congrArg Prod.fst hrow.symm
        have he2 : e.2.1 = encPt (par u).val := congrArg (fun x => x.2.1) hrow.symm
        have he3 : e.2.2.1 = T.dist root u := congrArg (fun x => x.2.2.1) hrow.symm
        have he4 : e.2.2.2.1 = discreteDist u.val (par u).val :=
          congrArg (fun x => x.2.2.2) hrow.symm
        simp only [entryOk, Bool.and_eq_true, distLe_iff, he1, he2, he4, point_encPt]
        refine ⟨?_, le_rfl⟩
        simp only [hasParent, Bool.or_eq_true, samePoint_iff, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, he2, he3, point_encPt]
        by_cases hpr : par u = root
        · exact Or.inl (congrArg Subtype.val hpr)
        · obtain ⟨sp, hsp⟩ := attachSuffix_of_mem raw (List.mem_map.mpr
            ⟨par u, (hothers_mem (par u)).mpr hpr, rfl⟩)
          refine Or.inr ⟨_, hsp, ?_, by simp [mkRow, point_encPt]⟩
          have hd := hpar_dist u hur
          simp only [mkRow]
          omega
      · cases hes : es with
        | nil => simp [chainOk]
        | cons e₀ rest =>
          simp only [chainOk, List.isEmpty_cons, Bool.false_or, List.tail_cons, List.headD_cons,
            Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          refine ⟨fun p hp => attachSuffix_chain raw p (by simpa [es, hes] using hp), ?_⟩
          have hh := attachSuffix_head_sum raw
          rw [show attachSuffix raw = e₀ :: rest from hes, List.headD_cons] at hh
          simp [show ¬ i.2 < e₀.2.2.2.2 by omega]
    refine ⟨(encPt root.val, es), hchk, ?_, ?_, Or.inr ⟨a₀, ha₀, ?_, ?_, ?_⟩,
      by rw [point_encPt]⟩
    · simp only [es, attachSuffix_length, raw, List.length_map, hothers_len]
      omega
    · intro e he
      obtain ⟨s, hm, hs_eq, hs_le⟩ := attachSuffix_mem_iff raw e he
      obtain ⟨u, hu, hrow⟩ := List.mem_map.mp hm
      have he3 : e.2.2.1 = T.dist root u := congrArg (fun x => x.2.2.1) hrow.symm
      have he4 : e.2.2.2.1 = discreteDist u.val (par u).val :=
        congrArg (fun x => x.2.2.2) hrow.symm
      have hw_le : e.2.2.2.1 ≤ rawWeight raw := by
        rw [he4]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨mkRow u, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩)
      refine ⟨by rw [he3]; exact (hdist_lt u).trans_le hV_le_len, hw_le.trans hraw_le,
        hs_eq ▸ hs_le.trans hraw_le⟩
    · rw [point_encPt]; exact (hcoord root).1
    · rw [point_encPt]; exact (hcoord root).2
    · intro e he
      obtain ⟨_, hm, -, -⟩ := attachSuffix_mem_iff raw e he
      obtain ⟨u, _, hrow⟩ := List.mem_map.mp hm
      have he1 : e.1 = encPt u.val := congrArg Prod.fst hrow.symm
      have he2 : e.2.1 = encPt (par u).val := congrArg (fun x => x.2.1) hrow.symm
      rw [he1, he2, point_encPt, point_encPt]
      exact ⟨(hcoord u).1, (hcoord u).2, (hcoord (par u)).1, (hcoord (par u)).2, rfl, rfl⟩

/-! ### Certificate bit-length bound -/

private theorem point_coord_sizes {x : Bits} {i : GeometricSteinerTreeInstance}
    (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.size ≤ x.length + 1 ∧
      ∀ a ∈ i.1, a.1.1.size ≤ x.length ∧ a.1.2.size ≤ x.length ∧
        a.2.1.size ≤ x.length ∧ a.2.2.size ≤ x.length := by
  obtain ⟨ps, b, rfl, hps, hb⟩ := decoded_pair_parts hx
  have hlen : i.1.length ≤ ps.length := decoded_list_length_le hps
  have hbsize : i.2.size ≤ b.length + 1 := by
    have := size_decodeNat_le b
    rwa [Option.some.inj hb] at this
  have hpair : ∀ q (z : ℕ × ℕ), bitDecode q = some z →
      z.1.size ≤ q.length ∧ z.2.size ≤ q.length := by
    intro q z hq
    obtain ⟨p₁, p₂, rfl, hp₁, hp₂⟩ := decoded_pair_parts hq
    have h₁ := size_decodeNat_le p₁
    have h₂ := size_decodeNat_le p₂
    rw [Option.some.inj hp₁] at h₁
    rw [Option.some.inj hp₂] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have hpt : ∀ q (a : EncPoint), bitDecode q = some a →
      a.1.1.size ≤ q.length ∧ a.1.2.size ≤ q.length ∧
      a.2.1.size ≤ q.length ∧ a.2.2.size ≤ q.length := by
    intro q a hq
    obtain ⟨q₁, q₂, rfl, hq₁, hq₂⟩ := decoded_pair_parts hq
    obtain ⟨h11, h12⟩ := hpair q₁ a.1 hq₁
    obtain ⟨h21, h22⟩ := hpair q₂ a.2 hq₂
    simp only [List.length_append, length_delimit]
    omega
  have hs11 := sum_le_of_decode (fun a : EncPoint => a.1.1.size)
    (fun q a hq => (hpt q a hq).1) hps
  have hs12 := sum_le_of_decode (fun a : EncPoint => a.1.2.size)
    (fun q a hq => (hpt q a hq).2.1) hps
  have hs21 := sum_le_of_decode (fun a : EncPoint => a.2.1.size)
    (fun q a hq => (hpt q a hq).2.2.1) hps
  have hs22 := sum_le_of_decode (fun a : EncPoint => a.2.2.size)
    (fun q a hq => (hpt q a hq).2.2.2) hps
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, fun a ha => ?_⟩
  have m11 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : EncPoint => a.1.1.size) ha)
  have m12 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : EncPoint => a.1.2.size) ha)
  have m21 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : EncPoint => a.2.1.size) ha)
  have m22 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : EncPoint => a.2.2.size) ha)
  omega

private theorem encPt_bitEncode_length {p : ℤ × ℤ} {M : ℕ}
    (h1 : p.1.natAbs.size ≤ M) (h2 : p.2.natAbs.size ≤ M) :
    (bitEncode (encPt p)).length ≤ 6 * M + 4 := by
  have he1 := encInt_le_natAbs p.1
  have he2 := encInt_le_natAbs p.2
  have s11 := (Nat.size_le_size he1.1).trans h1
  have s12 := (Nat.size_le_size he1.2).trans h1
  have s21 := (Nat.size_le_size he2.1).trans h2
  have s22 := (Nat.size_le_size he2.2).trans h2
  have hzero : ∀ z : ℤ, (encInt z).1 = 0 ∨ (encInt z).2 = 0 := fun z => by
    unfold encInt; split <;> simp
  have hlen1 : (bitEncode (encInt p.1)).length ≤ 2 * M + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    rcases hzero p.1 with h | h <;> rw [h, Nat.size_zero] <;> omega
  have hlen2 : (bitEncode (encInt p.2)).length ≤ 2 * M + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    rcases hzero p.2 with h | h <;> rw [h, Nat.size_zero] <;> omega
  change (delimit (bitEncode (encInt p.1)) ++ bitEncode (encInt p.2)).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

private theorem coord_size_bound {L B : ℕ} {a : ℕ × ℕ} {z : ℤ}
    (h1 : a.1.size ≤ L) (h2 : a.2.size ≤ L) (hB : B.size ≤ L + 1)
    (hz : z.natAbs ≤ (toInt a).natAbs + B) :
    z.natAbs.size ≤ L + 2 := by
  rw [Nat.size_le]
  have ha1 : a.1 < 2 ^ L := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) h1)
  have ha2 : a.2 < 2 ^ L := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) h2)
  have hBb : B < 2 ^ (L + 1) := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hB)
  have ht : (toInt a).natAbs ≤ a.1 + a.2 := by unfold toInt; omega
  have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have hpow2 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_succ, hpow1]; ring
  omega

private theorem short_certificate {x : Bits} {i : GeometricSteinerTreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : GeometricSteinerTreeFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 300 * (x.length + 1) ^ 2 := by
  obtain ⟨c, hchk, hlen, hbd, hpts, hr_canon⟩ := complete hw hf
  obtain ⟨hPlen, hBsize, hcoordSizes⟩ := point_coord_sizes hx
  refine ⟨c, hchk, ?_⟩
  rcases hpts with ⟨hr0, hes0⟩ | ⟨a₀, ha₀, hr1, hr2, he_pts⟩
  · have hc0 : c = (zeroPoint, []) := Prod.ext hr0 hes0
    rw [hc0]
    have : (bitEncode (zeroPoint, ([] : List Entry))).length = 9 := by decide
    nlinarith
  · obtain ⟨hs11, hs12, hs21, hs22⟩ := hcoordSizes a₀ ha₀
    have hr_len : (bitEncode c.1).length ≤ 6 * (x.length + 2) + 4 := by
      rw [hr_canon]
      exact encPt_bitEncode_length
        (coord_size_bound hs11 hs12 hBsize hr1)
        (coord_size_bound hs21 hs22 hBsize hr2)
    have hent_len : ∀ e ∈ c.2, (bitEncode e).length ≤ 31 * x.length + 71 := by
      intro e he
      obtain ⟨hd_lt, hw_le, hs_le⟩ := hbd e he
      obtain ⟨hv1, hv2, hp1, hp2, hv_canon, hp_canon⟩ := he_pts e he
      have hvl : (bitEncode e.1).length ≤ 6 * (x.length + 2) + 4 := by
        rw [hv_canon]
        exact encPt_bitEncode_length
          (coord_size_bound hs11 hs12 hBsize hv1)
          (coord_size_bound hs21 hs22 hBsize hv2)
      have hpl : (bitEncode e.2.1).length ≤ 6 * (x.length + 2) + 4 := by
        rw [hp_canon]
        exact encPt_bitEncode_length
          (coord_size_bound hs11 hs12 hBsize hp1)
          (coord_size_bound hs21 hs22 hBsize hp2)
      have hds : e.2.2.1.size ≤ 2 * x.length :=
        Nat.size_le.mpr ((hd_lt.trans_le (by omega : 2 * i.1.length ≤ 2 * x.length)).trans
          Nat.lt_two_pow_self)
      have hws : e.2.2.2.1.size ≤ x.length + 1 := (Nat.size_le_size hw_le).trans hBsize
      have hss : e.2.2.2.2.size ≤ x.length + 1 := (Nat.size_le_size hs_le).trans hBsize
      change (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
        (delimit (bitEncode e.2.2.1) ++ (delimit (bitEncode e.2.2.2.1) ++
          bitEncode e.2.2.2.2)))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    have hes_len : (bitEncode c.2).length ≤ (2 * x.length) * (2 * (31 * x.length + 71) + 1) :=
      (length_encode_list_le c.2 hent_len).trans
        (Nat.mul_le_mul_right _ (hlen.trans (by omega)))
    change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Raw bit-string verifier and polynomial running time -/

private def sameIntRaw (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) + decodeNat (afterFrame b) =
    decodeNat (firstFrame b) + decodeNat (afterFrame a))

private def samePointRaw (a b : Bits) : Bool :=
  sameIntRaw (firstFrame a) (firstFrame b) && sameIntRaw (afterFrame a) (afterFrame b)

private def distLeRaw (a b w : Bits) : Bool :=
  let ax := decodeNat (firstFrame (firstFrame a)) + decodeNat (afterFrame (firstFrame b))
  let bx := decodeNat (firstFrame (firstFrame b)) + decodeNat (afterFrame (firstFrame a))
  let ay := decodeNat (firstFrame (afterFrame a)) + decodeNat (afterFrame (afterFrame b))
  let by' := decodeNat (firstFrame (afterFrame b)) + decodeNat (afterFrame (afterFrame a))
  let wn := decodeNat w
  !decide (wn * wn + (ax * bx + ax * bx) + (ay * by' + ay * by') <
    ax * ax + bx * bx + ay * ay + by' * by')

private def coversRaw (w a : Bits) : Bool :=
  samePointRaw a (firstFrame w) ||
    anyF (fun pt e => samePointRaw pt (firstFrame e)) a (afterFrame w)

private def parentMatchRaw (e p : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame (afterFrame p))) <
      decodeNat (firstFrame (afterFrame (afterFrame e)))) &&
    samePointRaw (firstFrame p) (firstFrame (afterFrame e))

private def entryOkRaw (w e : Bits) : Bool :=
  (samePointRaw (firstFrame (afterFrame e)) (firstFrame w) ||
      anyF parentMatchRaw e (afterFrame w)) &&
    distLeRaw (firstFrame e) (firstFrame (afterFrame e))
      (firstFrame (afterFrame (afterFrame (afterFrame e))))

private def linkRaw (_c e f : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame (afterFrame (afterFrame e)))) +
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame f)))) =
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame e)))))

private def chainOkRaw (B es : Bits) : Bool :=
  es.isEmpty ||
    (all2 linkRaw [] es (afterFrame es ++ delimit (bitEncode zeroEntry)) &&
      !decide (decodeNat B <
        decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (firstFrame es)))))))

private def checkRaw (x w : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (afterFrame x)) &&
    allF coversRaw w (firstFrame x) &&
    allF entryOkRaw w (afterFrame w) &&
    chainOkRaw (afterFrame x) (afterFrame w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GeometricSteinerTreeInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

private theorem sameIntRaw_eq {a b : Bits} {u v : ℕ × ℕ}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    sameIntRaw a b = sameInt u v := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  simp [sameIntRaw, sameInt, Option.some.inj ha1, Option.some.inj ha2,
    Option.some.inj hb1, Option.some.inj hb2]

private theorem samePointRaw_eq {a b : Bits} {u v : EncPoint}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    samePointRaw a b = samePoint u v := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  simp [samePointRaw, samePoint, sameIntRaw_eq ha1 hb1, sameIntRaw_eq ha2 hb2]

private theorem distLeRaw_eq {a b w : Bits} {u v : EncPoint} {n : ℕ}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) (hw : bitDecode w = some n) :
    distLeRaw a b w = distLe u v n := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨ha11, ha12⟩ := decode_pair_fields ha1
  obtain ⟨ha21, ha22⟩ := decode_pair_fields ha2
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  obtain ⟨hb11, hb12⟩ := decode_pair_fields hb1
  obtain ⟨hb21, hb22⟩ := decode_pair_fields hb2
  simp [distLeRaw, distLe, Option.some.inj ha11, Option.some.inj ha12, Option.some.inj ha21,
    Option.some.inj ha22, Option.some.inj hb11, Option.some.inj hb12, Option.some.inj hb21,
    Option.some.inj hb22, Option.some.inj hw]

private theorem entry_fields {b : Bits} {e : Entry} (h : bitDecode b = some e) :
    bitDecode (firstFrame b) = some e.1 ∧
    bitDecode (firstFrame (afterFrame b)) = some e.2.1 ∧
    decodeNat (firstFrame (afterFrame (afterFrame b))) = e.2.2.1 ∧
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame b)))) = e.2.2.2.1 ∧
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame b)))) = e.2.2.2.2 := by
  obtain ⟨hv, h1⟩ := decode_pair_fields h
  obtain ⟨hp, h2⟩ := decode_pair_fields h1
  obtain ⟨hd, h3⟩ := decode_pair_fields h2
  obtain ⟨hw, hs⟩ := decode_pair_fields h3
  exact ⟨hv, hp, Option.some.inj hd, Option.some.inj hw, Option.some.inj hs⟩

private theorem checkRaw_eq {x w : Bits} {i : GeometricSteinerTreeInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨r, es⟩ := c
  obtain ⟨hps, hB⟩ := decode_pair_fields hx
  obtain ⟨hr, hes⟩ := decode_pair_fields hw
  have hcov : allF coversRaw w (firstFrame x) = i.1.all (covers (r, es)) := by
    refine allF_decode hps fun b a hb => ?_
    unfold coversRaw covers
    rw [samePointRaw_eq hb hr]
    congr 1
    exact anyF_decode hes fun be e hbe => samePointRaw_eq hb (entry_fields hbe).1
  have hent : allF entryOkRaw w (afterFrame w) = es.all (entryOk (r, es)) := by
    refine allF_decode hes fun be e hbe => ?_
    obtain ⟨hev, hep, hed, hew, -⟩ := entry_fields hbe
    unfold entryOkRaw entryOk hasParent
    rw [samePointRaw_eq hep hr, distLeRaw_eq hev hep (decode_pair_fields
      (decode_pair_fields (decode_pair_fields (decode_pair_fields hbe).2).2).2).1]
    congr 2
    refine anyF_decode hes fun bp p hbp => ?_
    obtain ⟨hpv, -, hpd, -, -⟩ := entry_fields hbp
    simp [parentMatchRaw, hpd, hed, samePointRaw_eq hpv hep]
  have hch : chainOkRaw (afterFrame x) (afterFrame w) = chainOk i.2 es := by
    obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hes
    have he_es := blocks_decode_sound hbs
    cases hfor : List.mapM_eq_some_iff_forall₂.mp hmap with
    | nil =>
      simp [he_es, chainOkRaw, chainOk]
    | @cons b₀ e₀ bs' es' hb₀ hrest =>
      have hne : (afterFrame w).isEmpty = false := by
        rw [he_es, List.map_cons, List.flatten_cons]
        cases b₀ <;> rfl
      have hshift := decode_shift hes (bitDecode_bitEncode zeroEntry)
      have hall := all2_decode hes hshift (P := linkRaw) (c := [])
        (Q := fun a b => decide (a.2.2.2.1 + b.2.2.2.2 = a.2.2.2.2)) fun ba bb a b ha hb => by
          obtain ⟨-, -, -, haw, has⟩ := entry_fields ha
          obtain ⟨-, -, -, -, hbs'⟩ := entry_fields hb
          simp [linkRaw, haw, has, hbs']
      have hfirst : firstFrame (afterFrame w) = b₀ := by
        rw [he_es, List.map_cons, List.flatten_cons, firstFrame_delimit]
      have hhead := (entry_fields hb₀).2.2.2.2
      simp only [chainOkRaw, chainOk, hne, List.isEmpty_cons, Bool.false_or, hall, List.tail_cons,
        List.headD_cons, hfirst, hhead, Option.some.inj hB, List.length_cons, List.length_append,
        List.length_nil, zero_add, decide_true, Bool.true_and]
      rfl
  simp only [checkRaw, check, Option.some.inj hB, show decodeNat [] = 0 by rfl, hcov, hent, hch]

private theorem polySameInt {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => sameIntRaw (a s) (b s) := by
  have h := polyNatEq
    (polyEncodeAdd (ha.comp polyFirstFrame) (hb.comp polyAfterFrame))
    (polyEncodeAdd (hb.comp polyFirstFrame) (ha.comp polyAfterFrame))
  simpa only [sameIntRaw, Function.comp_apply, decode_encodeNat] using h

private theorem polySamePoint {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => samePointRaw (a s) (b s) :=
  combine Bool.and
    (polySameInt (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polySameInt (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyDistLe {a b w : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hw : IsPolyTime w) : IsPolyTime fun s => distLeRaw (a s) (b s) (w s) := by
  have f := polyFirstFrame
  have a' := polyAfterFrame
  have hAx := polyEncodeAdd ((ha.comp f).comp f) ((hb.comp f).comp a')
  have hBx := polyEncodeAdd ((hb.comp f).comp f) ((ha.comp f).comp a')
  have hAy := polyEncodeAdd ((ha.comp a').comp f) ((hb.comp a').comp a')
  have hBy := polyEncodeAdd ((hb.comp a').comp f) ((ha.comp a').comp a')
  have hL := polyEncodeAdd
    (polyEncodeAdd (polyEncodeAdd (polyEncodeMul hAx hAx) (polyEncodeMul hBx hBx))
      (polyEncodeMul hAy hAy))
    (polyEncodeMul hBy hBy)
  have hAxBx := polyEncodeMul hAx hBx
  have hAyBy := polyEncodeMul hAy hBy
  have hR := polyEncodeAdd
    (polyEncodeAdd (polyEncodeMul hw hw) (polyEncodeAdd hAxBx hAxBx))
    (polyEncodeAdd hAyBy hAyBy)
  have h := polyNotB (polyNatLt hR hL)
  simpa only [distLeRaw, Function.comp_apply, decode_encodeNat] using h

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hcov_body : IsPolyTime fun s => coversRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polySamePoint a (f.comp f))
      (polyAnyF (P := fun pt e => samePointRaw pt (firstFrame e))
        (polySamePoint f (a.comp f)) a (f.comp a))
  have hpm : IsPolyTime fun s => parentMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNatLt (((a.comp a).comp a).comp f) (((f.comp a).comp a).comp f))
      (polySamePoint (a.comp f) ((f.comp a).comp f))
  have hent_body : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polySamePoint ((a.comp a).comp f) (f.comp f))
        (polyAnyF hpm a (f.comp a)))
      (polyDistLe (a.comp f) ((a.comp a).comp f) ((((a.comp a).comp a).comp a).comp f))
  have hlink : IsPolyTime fun s =>
      linkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have he := a.comp f
    have hf := a.comp a
    have h := polyNatEq
      (polyEncodeAdd ((((he.comp a).comp a).comp a).comp f)
        ((((hf.comp a).comp a).comp a).comp a))
      ((((he.comp a).comp a).comp a).comp a)
    simpa only [linkRaw, Function.comp_apply, decode_encodeNat] using h
  have hB := hx.comp a
  have hes := hw.comp a
  have hchain : IsPolyTime fun s => chainOkRaw (afterFrame (x s)) (afterFrame (w s)) :=
    combine Bool.or (hes.comp polyIsEmpty)
      (combine Bool.and
        (polyAll2 hlink (polyConst []) hes
          (polyAppend (hes.comp a) (polyConst (delimit (bitEncode zeroEntry)))))
        (polyNotB (polyNatLt hB (((((hes.comp f).comp a).comp a).comp a).comp a))))
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (polyNatLt (polyConst []) hB) (polyAllF hcov_body hw (hx.comp f)))
      (polyAllF hent_body hw hes))
    hchain

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have z := polyDecodable_prod n n
  have pt := polyDecodable_prod z z
  have hi : PolyDecodable GeometricSteinerTreeInstance :=
    polyDecodable_prod (polyDecodable_list pt) n
  have hent : PolyDecodable Entry :=
    polyDecodable_prod pt (polyDecodable_prod pt (polyDecodable_prod n (polyDecodable_prod n n)))
  have hc : PolyDecodable Cert := polyDecodable_prod pt (polyDecodable_list hent)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheckRaw hx hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **GEOMETRIC STEINER TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem geometricSteinerTree_mem_NP :
    geometricSteinerTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GeometricSteinerTreeInstance) x with
  | none => simp [geometricSteinerTreeDec, hx, verify]
  | some i =>
    simp only [geometricSteinerTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hchk, hlen⟩ := short_certificate hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode c), hchk]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        exact sound (by simpa [verify, hx, hw, checkRaw_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
