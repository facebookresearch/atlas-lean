/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# GEOMETRIC STEINER TREE belongs to NP

A certificate consists of a root point and a list of records `(v, p, d, w)`, where `v` and `p` are
points of `ℤ × ℤ` (in positive/negative-part binary encoding), the vertex and its parent, `d` is a
depth and `w` is a natural number, an upper bound on the discretized Euclidean distance between `v`
and `p`.

The decoded check tests that the bound `B` is positive, every input terminal equals the root or some
record's vertex, every record's parent equals the root or the vertex of a record of strictly smaller
depth, every record satisfies `(v.1 - p.1)² + (v.2 - p.2)² ≤ w²` (over `ℕ`, without subtraction or
square roots), and the weights `w` sum to at most `B`. Soundness constructs a connected graph on the
points of the certificate that has a spanning tree of total weight at most the sum of the record
weights. Membership then follows from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

For completeness on feasible instances with `B` positive and at least two distinct terminals,
minimizing the vertex count of a feasible tree forces every Steiner point to have degree at least
`3` (by the triangle inequality for the discretized Euclidean distance), which gives a feasible tree
with at most `2 |P|` vertices. Path lengths along this tree put every vertex coordinate within `B`
of the same coordinate of a terminal. With at most one distinct terminal, a certificate with no
records suffices. A feasible instance with `B` positive whose encoding has `Y` bits thus has an
accepted certificate of at most `80 (Y + 1)²` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open GeometricTravelingSalesman (toInt point discreteDist)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev EncPoint := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Entry := EncPoint × EncPoint × ℕ × ℕ
private abbrev Cert := EncPoint × List Entry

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

/-! ### Decoded check and soundness -/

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
  decide (ax * ax + bx * bx + (ay * ay + by' * by') ≤ w * w + 2 * (ax * bx + ay * by'))

private theorem distLe_iff (a b : EncPoint) (w : ℕ) :
    distLe a b w = true ↔ discreteDist (point a) (point b) ≤ w := by
  simp only [discreteDist_le_iff, distLe, decide_eq_true_eq, point, toInt]
  zify
  constructor <;> intro h <;> linarith

private def covers (c : Cert) (a : EncPoint) : Bool :=
  samePoint a c.1 || c.2.any fun e => samePoint a e.1

private def hasParent (c : Cert) (e : Entry) : Bool :=
  samePoint e.2.1 c.1 ||
    c.2.any fun p => decide (p.2.2.1 < e.2.2.1) && samePoint p.1 e.2.1

private def check (z : GeometricSteinerTreeInstance × Cert) : Bool :=
  decide (0 < z.1.2) && z.1.1.all (covers z.2) &&
    z.2.2.all (fun e => hasParent z.2 e && distLe e.1 e.2.1 e.2.2.2) &&
    decide ((z.2.2.map fun e => e.2.2.2).sum ≤ z.1.2)

private theorem sound {i : GeometricSteinerTreeInstance} {c : Cert} (hc : check (i, c) = true) :
    WellFormed i ∧ GeometricSteinerTreeFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hB, hcov⟩, hent⟩, hsum⟩ := hc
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
      have hpe := (hent e he).1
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
      (c.2.map fun e => e.2.2.2).sum := by
    rw [← Finset.sum_coe_sort G.edgeFinset]
    have h1 : ∑ e : G.edgeFinset, edgeLength (e.val.map Subtype.val) ≤
        ∑ e : G.edgeFinset, c.2[pick e].2.2.2 := by
      refine Finset.sum_le_sum fun e _ => ?_
      conv_lhs => rw [← hpick_spec e]
      simp only [edgeLength, Sym2.lift_mk]
      have hd := (hent _ (List.getElem_mem (pick e).isLt)).2
      exact (distLe_iff _ _ _).mp hd
    have h2 : ∑ e : G.edgeFinset, c.2[pick e].2.2.2 =
        ∑ j ∈ Finset.univ.image pick, c.2[j].2.2.2 :=
      (Finset.sum_image (f := fun j : Fin c.2.length => c.2[j].2.2.2)
        fun a _ b _ hab => hpick_inj hab).symm
    have h3 : ∑ j ∈ Finset.univ.image pick, c.2[j].2.2.2 ≤
        ∑ j : Fin c.2.length, c.2[j].2.2.2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h4 : ∑ j : Fin c.2.length, c.2[j].2.2.2 = (c.2.map fun e => e.2.2.2).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ofFn_getElem_eq_map c.2 fun e => e.2.2.2
    omega
  exact hTleG.trans (hG_le.trans hsum)

/-! ### Constructing an accepted certificate for a feasible instance -/

private def encInt (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def encPt (p : ℤ × ℤ) : EncPoint := (encInt p.1, encInt p.2)

private theorem point_encPt (p : ℤ × ℤ) : point (encPt p) = p := by
  ext <;> simp only [point, encPt, encInt, toInt] <;> omega

/-- If the encoding of `a` and the binary expansion of `B` have at most `L` bits, and each
coordinate of `p` is in absolute value at most `B` plus the absolute value of the same coordinate of
`point a`, then the encoding of `encPt p` has at most `6 L + 16` bits. -/
private theorem length_encPt_le {L B : ℕ} {a : EncPoint} {p : ℤ × ℤ}
    (ha : (bitEncode a).length ≤ L) (hB : B.size ≤ L)
    (h₁ : p.1.natAbs ≤ (point a).1.natAbs + B) (h₂ : p.2.natAbs ≤ (point a).2.natAbs + B) :
    (bitEncode (encPt p)).length ≤ 6 * L + 16 := by
  have key (u : ℕ × ℕ) (z : ℤ) (hu₁ : u.1.size ≤ L) (hu₂ : u.2.size ≤ L)
      (hz : z.natAbs ≤ (toInt u).natAbs + B) : (bitEncode (encInt z)).length ≤ 2 * L + 5 := by
    rw [Nat.size_le] at hu₁ hu₂ hB
    have hz' : z.natAbs.size ≤ L + 2 := by
      rw [Nat.size_le, pow_add]
      unfold toInt at hz
      omega
    simp only [encInt, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    rcases le_total 0 z with h | h
    · rw [show z.toNat = z.natAbs by omega, show (-z).toNat = 0 by omega, Nat.size_zero]
      omega
    · rw [show z.toNat = 0 by omega, show (-z).toNat = z.natAbs by omega, Nat.size_zero]
      omega
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at ha
  have k₁ := key a.1 p.1 (by omega) (by omega) h₁
  have k₂ := key a.2 p.2 (by omega) (by omega) h₂
  rw [encPt, PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

private theorem complete {i : GeometricSteinerTreeInstance} (hw : WellFormed i)
    (hf : GeometricSteinerTreeFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ 80 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  have hY := PolyRaw.length_encode_prod i
  rw [BinaryNatEncoding.length_bitEncode] at hY
  have hlen := PolyRaw.length_le_encode_list i.1
  have hmem {a : EncPoint} (ha : a ∈ i.1) : (bitEncode a).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_mem_le ha).trans (PolyRaw.length_encode_fst_le i)
  by_cases hP2 : 2 ≤ (points i).card
  · obtain ⟨V, hPV, hVcard, T, hT, hweight⟩ := exists_reduced_tree (points i) i.2 hP2 hf
    have hV_le_len : V.card ≤ 2 * i.1.length :=
      hVcard.trans (Nat.mul_le_mul_left 2 ((List.toFinset_card_le _).trans (by simp)))
    obtain ⟨p₀, hp₀P⟩ := Finset.card_pos.mp (by omega : 0 < (points i).card)
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp₀P)
    let root : {x // x ∈ V} := ⟨point a₀, hPV hp₀P⟩
    have hpt (v : {x // x ∈ V}) :
        (bitEncode (encPt v.val)).length ≤ 6 * (bitEncode i).length + 16 := by
      have hd : discreteDist v.val (point a₀) ≤ i.2 :=
        (discreteDist_le_tree_weight hT v root).trans hweight
      have ha := natAbs_sub_le_discreteDist v.val (point a₀)
      exact length_encPt_le (B := i.2) (hmem ha₀) (by omega) (by omega) (by omega)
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
    let es := others.map mkRow
    -- The parent edges of `others` inject into `T.edgeFinset`, so their weight sum is at most `B`.
    have hsum_le : (es.map fun e => e.2.2.2).sum ≤ i.2 := by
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
      have hsum_eq : (es.map fun e => e.2.2.2).sum =
          ∑ u ∈ Finset.univ.erase root, edgeLength (s(u, par u).map Subtype.val) := by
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
    have hchk : check (i, encPt root.val, es) = true := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hw, fun a ha => ?_⟩, fun e he => ?_⟩, hsum_le⟩
      · let u : {x // x ∈ V} :=
          ⟨point a, hPV (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))⟩
        simp only [covers, Bool.or_eq_true, samePoint_iff, List.any_eq_true, point_encPt]
        by_cases hur : u = root
        · exact Or.inl (congrArg Subtype.val hur)
        · exact Or.inr ⟨mkRow u, List.mem_map_of_mem ((hothers_mem u).mpr hur),
            (point_encPt u.val).symm⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
        simp only [hasParent, Bool.or_eq_true, samePoint_iff, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, distLe_iff, mkRow, point_encPt]
        refine ⟨?_, le_rfl⟩
        by_cases hpr : par u = root
        · exact Or.inl (congrArg Subtype.val hpr)
        · refine Or.inr ⟨mkRow (par u), List.mem_map_of_mem ((hothers_mem _).mpr hpr), ?_,
            point_encPt _⟩
          have hd := hpar_dist u ((hothers_mem u).mp hu)
          simp only [mkRow]
          omega
    refine ⟨(encPt root.val, es), hchk, ?_⟩
    have hent : ∀ e ∈ es, (bitEncode e).length ≤ 27 * (bitEncode i).length + 67 := by
      intro e he
      have hwt : e.2.2.2 ≤ i.2 :=
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Entry => e.2.2.2) he)).trans hsum_le
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      have hd : (T.dist root u).size ≤ (bitEncode i).length :=
        Nat.size_le.mpr (((hdist_lt u).trans_le (by omega)).trans Nat.lt_two_pow_self)
      have hws := Nat.size_le_size hwt
      have h₁ := hpt u
      have h₂ := hpt (par u)
      simp only [mkRow, PolyRaw.encode_pair, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode] at hws ⊢
      omega
    have hes := PolyRaw.length_encode_list_le es _ hent
    have hes' : es.length ≤ (bitEncode i).length := by
      simp only [es, List.length_map, hothers_len]
      omega
    have hr := hpt root
    rw [PolyRaw.length_encode_prod]
    nlinarith
  · obtain ⟨p, hp, hpl⟩ : ∃ p, (∀ a ∈ i.1, point a = p) ∧
        (bitEncode (encPt p)).length ≤ 6 * (bitEncode i).length + 16 := by
      by_cases h : ∃ a, a ∈ i.1
      · obtain ⟨a₀, ha₀⟩ := h
        exact ⟨point a₀, fun a ha => Finset.card_le_one.mp (by omega : (points i).card ≤ 1) _
          (List.mem_toFinset.mpr (List.mem_map_of_mem ha)) _
          (List.mem_toFinset.mpr (List.mem_map_of_mem ha₀)),
          length_encPt_le (B := i.2) (hmem ha₀) (by omega) (by omega) (by omega)⟩
      · refine ⟨0, fun a ha => (h ⟨a, ha⟩).elim, ?_⟩
        rw [show (bitEncode (encPt 0)).length = 4 by decide]
        omega
    refine ⟨(encPt p, []), ?_, ?_⟩
    · simpa [check, covers, samePoint_iff, point_encPt] using ⟨hw, fun x y z t h => hp _ h⟩
    · rw [PolyRaw.length_encode_prod, PolyRaw.encode_nil, List.length_nil]
      nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check covers hasParent distLe samePoint sameInt
  fun_prop

/-- **GEOMETRIC STEINER TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem geometricSteinerTree_mem_NP :
    geometricSteinerTreeDec ∈ Cslib.Complexity.NP := by
  have n := polyCanonical_nat
  have pt := polyCanonical_prod (polyCanonical_prod n n) (polyCanonical_prod n n)
  have n' := polyDecodable_nat
  have pt' := polyDecodable_prod (polyDecodable_prod n' n') (polyDecodable_prod n' n')
  refine mem_NP_of_polyRaw (α := GeometricSteinerTreeInstance) (β := Cert)
    (P := fun i => WellFormed i ∧ GeometricSteinerTreeFeasible i)
    (polyCanonical_prod (polyCanonical_list pt) n) (polyDecodable_prod (polyDecodable_list pt') n')
    (polyCanonical_prod pt (polyCanonical_list
      (polyCanonical_prod pt (polyCanonical_prod pt (polyCanonical_prod n n)))))
    (polyDecodable_prod pt' (polyDecodable_list
      (polyDecodable_prod pt' (polyDecodable_prod pt' (polyDecodable_prod n' n')))))
    (fun x => ?_) polyCheck (fun _ _ => sound) (80 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := GeometricSteinerTreeInstance) x <;> simp [geometricSteinerTreeDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
