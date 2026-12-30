/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by vonbers (@vonbo); ported with attribution.
-/

module

public import MathlibExt.Combinatorics.Graph.MengerVertex
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.Fans

open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted

/-! # Fans and the fan version of Menger's theorem

A `k`-fan from a vertex `a` to a set `B` is a family of `k` paths out of `a`
with distinct endpoints in `B`, pairwise meeting only at `a`.

We prove the fan version of Menger's theorem for `k`-connected graphs: every
vertex sends a `k`-fan to every set of at least `k` vertices not containing it.
The proof attaches a fresh sink vertex joined to `k` chosen targets and applies
the landed local vertex Menger theorem (`menger_vertex_max_min`); the
`k`-connectivity hypothesis forces every source-sink separator to have size at
least `k`, so truncating the resulting disjoint paths yields the fan. This
complements the landed global form `whitney_global_menger`, and together with
the easy direction (`fan_card_le_separator_card`)
shows every source-set separator has size at least `k`.
-/

/-- A `k`-fan from `a` to `B`: `k` paths out of `a` with distinct endpoints in
`B`, pairwise meeting only at `a`. -/
structure Fan {V : Type*} (G : SimpleGraph V) (a : V) (B : Set V) (k : ℕ) where
  endpoint : Fin k → V
  endpoint_mem : ∀ i, endpoint i ∈ B
  endpoint_injective : Function.Injective endpoint
  path : (i : Fin k) → G.Path a (endpoint i)
  disjoint : ∀ i j, i ≠ j → ∀ v ∈ (path i).val.support,
    v ∈ (path j).val.support → v = a

/-- `C` separates `a` from `B`: `a ∉ C`, and every walk from `a` to a vertex of
`B` meets `C`. -/
def SeparatesVertexFromSet {V : Type*} (G : SimpleGraph V) (a : V) (B : Set V)
    (C : Finset V) : Prop :=
  a ∉ C ∧ ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ C

/-- Easy direction of the fan min-max relation: a `k`-fan to `B` meets every
`a-B` separator in at least `k` vertices. -/
theorem fan_card_le_separator_card {V : Type*} (G : SimpleGraph V)
    {a : V} {B : Set V} {k : ℕ} (F : Fan G a B k) (C : Finset V)
    (hC : SeparatesVertexFromSet G a B C) : k ≤ C.card := by
  classical
  obtain ⟨haC, hhit⟩ := hC
  choose f hfmem hfC using
    (fun i => hhit (F.endpoint i) (F.endpoint_mem i) (F.path i).val)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hmem : f i ∈ (F.path j).val.support := by rw [hij]; exact hfmem j
    have h := F.disjoint i j hne (f i) (hfmem i) hmem
    exact haC (h ▸ hfC i)
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := C) f
    (fun i _ => hfC i) hinj.injOn

/-- Adjacency of the sink-augmented graph on `Option V`: old edges between
`some`-vertices, and the fresh sink `none` joined exactly to `T`. -/
private def sinkAdj {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    Option V → Option V → Prop
  | some u, some v => G.Adj u v
  | some u, none => u ∈ T
  | none, some v => v ∈ T
  | none, none => False

/-- The sink-augmented graph: `G` on the `some`-vertices plus a fresh sink
`none` joined exactly to `T`. -/
private def sinkGraph {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    SimpleGraph (Option V) where
  Adj := sinkAdj G T
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by
    intro x h
    cases x <;> first | exact h | exact G.irrefl h⟩

/-- A sink-graph walk ending at the sink splits off a final sink edge: it
contains a walk from the same start to a vertex of `T` that avoids the sink,
stays inside the original support, and keeps a duplicate-free support. -/
private theorem decomp_sink_walk {V : Type*} (G : SimpleGraph V) (T : Finset V)
    {x y : Option V} (q : (sinkGraph G T).Walk x y) :
    y = none → q.support.Nodup → x ≠ none →
    ∃ (t : V) (_ : t ∈ T) (q' : (sinkGraph G T).Walk x (some t)),
      (∀ v ∈ q'.support, v ≠ none) ∧
        (∀ v ∈ q'.support, v ∈ q.support) ∧ q'.support.Nodup := by
  induction q using SimpleGraph.Walk.concatRec with
  | Hnil => exact fun hy _ hx => absurd hy hx
  | @Hconcat x y z p h _ =>
      rintro rfl hn _
      rw [SimpleGraph.Walk.support_concat, List.nodup_append] at hn
      cases y with
      | none => exact False.elim h
      | some t =>
          exact ⟨t, h, p, fun v hv => hn.2.2 v hv none List.mem_cons_self,
            fun _ hv => p.support_subset_support_concat h hv, hn.1⟩

/-- A sink-graph walk avoiding the sink projects to a `G`-walk with the
`getD`-mapped support. -/
private noncomputable def walkOfSink {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (d : V) {x y : Option V} (q : (sinkGraph G T).Walk x y) :
    (∀ v ∈ q.support, v ≠ none) →
    { p : G.Walk (Option.getD x d) (Option.getD y d) //
      p.support = q.support.map (fun z => Option.getD z d) } := by
  intro hnone
  let S := {v : Option V | v ≠ none}
  let project : (sinkGraph G T).induce S →g G :=
    ⟨fun v => v.val.getD d, by
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.mp hu
      obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hv
      exact fun h => h⟩
  refine ⟨(q.induce S hnone).map project, ?_⟩
  rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_induce]
  exact List.attachWith_map_val (f := fun z => z.getD d) hnone

/-- One leg of the fan under construction: an endpoint in `T` with a `G`-walk
from `a` whose vertices lie on the corresponding Menger path. -/
private structure FanLeg {V : Type*} (G : SimpleGraph V) (a : V) (T : Finset V)
    {n : ℕ} (paths : Fin n → (sinkGraph G T).Path (some a) none)
    {k : ℕ} (hkn : k ≤ n) (i : Fin k) where
  endpoint : V
  endpoint_mem : endpoint ∈ T
  walk : G.Walk a endpoint
  walk_nodup : walk.support.Nodup
  walk_mem : ∀ v ∈ walk.support,
    some v ∈ (paths (i.castLE hkn)).val.support

/-- Fan version of Menger's theorem for `k`-connected graphs: every vertex `a`
sends a `k`-fan to every set `B` of at least `k` vertices not containing `a`. -/
theorem exists_fan_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (a : V) (B : Finset V) (ha : a ∉ B)
    (hB : k ≤ B.card) :
    Nonempty (Fan G a (↑B) k) := by
  classical
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hB
  have haT : a ∉ T := fun hcon => ha (hTB hcon)
  have hst : (some a : Option V) ≠ none := by simp
  have hadj : ¬ (sinkGraph G T).Adj (some a) none := haT
  obtain ⟨n, paths, C, hdisj, hcut, hcard, -, -⟩ :=
    menger_vertex_max_min (G := sinkGraph G T) (some a) none hst hadj
  have hkn : k ≤ n := by
    rw [← hcard]
    by_contra! hlt
    obtain ⟨hsC, hzC, hhit⟩ :=
      (isSTVertexCut_iff_walkSeparator (sinkGraph G T) (some a) none C).mp hcut
    have hsmall := C.card_eraseNone_le.trans_lt hlt
    obtain ⟨t, htT, htC⟩ := Finset.exists_mem_notMem_of_card_lt_card (hsmall.trans_eq hTcard.symm)
    have haC : a ∉ C.eraseNone := fun h => hsC (Finset.mem_eraseNone.mp h)
    obtain ⟨q⟩ := hG.connected_induce_compl _ hsmall ⟨a, haC⟩ ⟨t, htC⟩
    let incl : G.induce (C.eraseNone : Set V)ᶜ →g sinkGraph G T :=
      ⟨fun v => some v.val, fun h => h⟩
    have hedge : (sinkGraph G T).Adj (some t) none := htT
    obtain ⟨y, hy, hyC⟩ := hhit ((q.map incl).concat hedge)
    rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_map,
      List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy
      exact v.property (Finset.mem_eraseNone.mpr hyC)
    · exact hzC hyC
  have hex : ∀ i : Fin k, Nonempty (FanLeg G a T paths hkn i) := by
    intro i
    have hnodup := (paths (i.castLE hkn)).property.support_nodup
    obtain ⟨t, ht, q', hnone, hsub, hq'nodup⟩ :=
      decomp_sink_walk G T _ rfl hnodup (by simp)
    obtain ⟨Q, hQsup⟩ := walkOfSink G T a q' hnone
    have hmap : Q.support.map some = q'.support := by
      rw [hQsup, List.map_map]
      refine (List.map_congr_left ?_).trans (List.map_id _)
      intro x hx
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.mp (hnone x hx)
      rfl
    refine ⟨⟨t, ht, Q, List.Nodup.of_map some (hmap.symm ▸ hq'nodup), ?_⟩⟩
    intro v hv
    apply hsub
    rw [← hmap]
    exact List.mem_map_of_mem hv
  let hleg (i : Fin k) := Classical.choice (hex i)
  have hleg_disj : ∀ i j : Fin k, i ≠ j → ∀ v, v ∈ (hleg i).walk.support →
      v ∈ (hleg j).walk.support → v = a := by
    intro i j hne v hvi hvj
    rcases hdisj _ _ ((Fin.castLE_injective hkn).ne hne) _
      ((hleg i).walk_mem v hvi) ((hleg j).walk_mem v hvj) with h | h
    · exact Option.some_inj.mp h
    · simp at h
  refine ⟨Fan.mk (fun i => (hleg i).endpoint)
    (fun i => Finset.mem_coe.mpr (hTB (hleg i).endpoint_mem)) ?_
    (fun i => ⟨(hleg i).walk, SimpleGraph.Walk.IsPath.mk' (hleg i).walk_nodup⟩)
    hleg_disj⟩
  · intro i j hij
    have hij' : (hleg i).endpoint = (hleg j).endpoint := hij
    by_contra hne
    have hmemJ : (hleg i).endpoint ∈ (hleg j).walk.support := by
      rw [hij']
      exact (hleg j).walk.end_mem_support
    have heq : (hleg i).endpoint = a :=
      hleg_disj i j hne _ (hleg i).walk.end_mem_support hmemJ
    have hmem := (hleg i).endpoint_mem
    rw [heq] at hmem
    exact haT hmem

/-- In a `k`-connected graph, every separator of `a` from `B` has size at least
`k` when `a ∉ B` and `B` has at least `k` vertices. -/
theorem separator_card_ge_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (a : V) (B : Finset V) (ha : a ∉ B)
    (hB : k ≤ B.card) (C : Finset V)
    (hC : SeparatesVertexFromSet G a (↑B) C) : k ≤ C.card := by
  obtain ⟨F⟩ := exists_fan_of_isVertexConnected hG a B ha hB
  exact fan_card_le_separator_card G F C hC

end MathlibExt.Combinatorics.Graph.Fans
