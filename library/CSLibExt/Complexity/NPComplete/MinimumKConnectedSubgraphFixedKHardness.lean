/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphSatDecPolyManyOneRedMinimumKConnectedSubgraph
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import MathlibExt.Combinatorics.SimpleGraph.EarDecomposition
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MINIMUM K-CONNECTED SUBGRAPH for every fixed K ≥ 2

This module proves `satDec_polyManyOneRed_minimumKConnectedSubgraphFixedK`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK

/-! ### Satellites and hubs -/

section Augment

open SimpleGraph

variable {V W U : Type}

private abbrev satellite (w : W) : V ⊕ W ⊕ U := .inr (.inl w)

private abbrev hub (u : U) : V ⊕ W ⊕ U := .inr (.inr u)

-- The graph `G` with satellites `w : W`, each joined to its vertex `π w` of `G`, and hubs
-- `u : U`, each joined to every satellite. For connectivity `k + 2` every vertex of `G` gets `k`
-- satellites, and a satellite has `k + 2` neighbours.
private def augment (U : Type) (π : W → V) (G : SimpleGraph V) : SimpleGraph (V ⊕ W ⊕ U) where
  Adj
    | .inl v, .inl v' => G.Adj v v'
    | .inl v, .inr (.inl w) => π w = v
    | .inr (.inl w), .inl v => π w = v
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (v | w | u) (v' | w' | u') h
    exacts [G.adj_symm h, h, h, h, h, h, h, h, h]⟩
  loopless := ⟨by
    rintro (v | w | u) h
    exacts [G.loopless.irrefl v h, h, h]⟩

-- The number of hubs for connectivity `K = k + 2`: none for `K = 2`, else `K - 1`.
private def hubs (k : ℕ) : ℕ := if k = 0 then 0 else k + 1

-- The graph stays connected after deleting fewer than `K` vertices.
private def Robust {X : Type} (K : ℕ) (H : SimpleGraph X) : Prop :=
  ∀ S : Finset X, S.card < K → (H.induce (S : Set X)ᶜ).Connected

private theorem Robust.exists_adj {X : Type} {K : ℕ} {H : SimpleGraph X} (hH : Robust K H)
    {S : Finset X} (hS : S.card < K) {x y : X} (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    ∃ z, z ∉ S ∧ H.Adj x z := by
  let a : ((S : Set X)ᶜ : Set X) := ⟨x, hx⟩
  let b : ((S : Set X)ᶜ : Set X) := ⟨y, hy⟩
  have : Nontrivial ((S : Set X)ᶜ : Set X) := ⟨a, b, fun h => hxy (congrArg Subtype.val h)⟩
  obtain ⟨z, hz⟩ := exists_adj_iff_not_isIsolated.mpr ((hH S hS).preconnected.not_isIsolated a)
  exact ⟨z, z.2, hz⟩

private theorem Robust.of_iso {X Y : Type} {K : ℕ} {H : SimpleGraph X} {H' : SimpleGraph Y}
    (e : H ≃g H') (hH : Robust K H) : Robust K H' := by
  intro S hS
  let T := S.map e.symm.toEquiv.toEmbedding
  have hT (x : X) : x ∈ T ↔ e x ∈ S := Finset.mem_map_equiv
  let φ : H.induce (T : Set X)ᶜ →g H'.induce (S : Set Y)ᶜ :=
    ⟨fun x => ⟨e x, fun h => x.2 ((hT x).mpr h)⟩, fun h => e.map_rel_iff.mpr h⟩
  refine (hH T (by simpa [T] using hS)).map φ ?_
  rintro ⟨y, hy⟩
  exact ⟨⟨e.symm y, fun h => hy (by simpa using (hT _).mp h)⟩, Subtype.ext (e.apply_symm_apply y)⟩

variable [Fintype W] [Fintype U]

private theorem ncard_augment [Finite V] (π : W → V) (G : SimpleGraph V) :
    (augment U π G).edgeSet.ncard =
      G.edgeSet.ncard + Fintype.card W * (Fintype.card U + 1) := by
  let f : W × Option U → Sym2 (V ⊕ W ⊕ U) := fun p =>
    s(satellite p.1, p.2.elim (.inl (π p.1)) hub)
  have hf : Function.Injective f := by
    rintro ⟨w, _ | u⟩ ⟨w', _ | u'⟩ h <;> simp_all [f]
  have hs : (augment U π G).edgeSet = Sym2.map .inl '' G.edgeSet ∪ Set.range f := by
    refine Set.Subset.antisymm (fun e => ?_) ?_
    · induction e with | _ x y
      intro h
      rcases x with v | w | u <;> rcases y with v' | w' | u'
      case inl.inl => exact .inl ⟨s(v, v'), h, rfl⟩
      case inl.inr.inl => exact .inr ⟨(w', none), (show π w' = v from h) ▸ Sym2.eq_swap⟩
      case inr.inl.inl => exact .inr ⟨(w, none), (show π w = v' from h) ▸ rfl⟩
      case inr.inl.inr.inr => exact .inr ⟨(w, some u'), rfl⟩
      case inr.inr.inr.inl => exact .inr ⟨(w', some u), Sym2.eq_swap⟩
      all_goals exact h.elim
    · rintro _ (⟨e, he, rfl⟩ | ⟨⟨w, _ | u⟩, rfl⟩)
      · induction e with | _ v v' => exact he
      · exact rfl
      · exact trivial
  have hd : Disjoint (Sym2.map Sum.inl '' G.edgeSet) (Set.range f) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨p, hp⟩
    have h : satellite p.1 ∈ Sym2.map (Sum.inl : V → V ⊕ W ⊕ U) e := hp ▸ Sym2.mem_mk_left _ _
    simp at h
  rw [hs, Set.ncard_union_eq hd,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_option]

variable [DecidableEq V] {k : ℕ} {π : W → V} {G : SimpleGraph V}
  (hπ : ∀ v, (Finset.univ.filter fun w => π w = v).card = k) (hU : Fintype.card U = hubs k)

include hπ

private theorem ne_zero_of_satellite (w : W) : k ≠ 0 := by
  rintro rfl
  exact Finset.ne_empty_of_mem (a := w) (by simp) (Finset.card_eq_zero.mp (hπ (π w)))

include hU

-- All edges at the satellites are needed, since a satellite has only `k + 2` neighbours.
private theorem eq_augment {H : SimpleGraph (V ⊕ W ⊕ U)} (hH : H ≤ augment U π G)
    (hR : Robust (k + 2) H) : H = augment U π (H.comap Sum.inl) := by
  classical
  have hs (w : W) (y : V ⊕ W ⊕ U) (hy : (augment U π G).Adj (satellite w) y) :
      H.Adj (satellite w) y := by
    let T : Finset (V ⊕ W ⊕ U) := insert (.inl (π w)) (Finset.univ.image hub)
    have hT (z) : (augment U π G).Adj (satellite w) z ↔ z ∈ T := by
      rcases z with v | w' | u <;> simp [augment, T, eq_comm]
    have hcard : T.card ≤ k + 2 := by
      have h₁ := Finset.card_insert_le (.inl (π w)) (Finset.univ.image (hub : U → V ⊕ W ⊕ U))
      have h₂ := Finset.card_image_le (s := Finset.univ) (f := (hub : U → V ⊕ W ⊕ U))
      rw [Finset.card_univ, hU, hubs, ite_eq_right (ne_zero_of_satellite hπ w)] at h₂
      exact h₁.trans (by omega)
    obtain ⟨z, hz, ha⟩ := hR.exists_adj (S := T.erase y) (x := satellite w) (y := y)
      (by have := Finset.card_erase_lt_of_mem ((hT y).mp hy); omega) (by simp [T]) (by simp) hy.ne
    have hzy : z = y := by_contra fun h => hz (Finset.mem_erase.mpr ⟨h, (hT z).mp (hH ha)⟩)
    exact hzy ▸ ha
  ext x y
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases x with v | w | u <;> rcases y with v' | w' | u'
  case refine_1.inl.inl => exact h
  case refine_2.inl.inl => exact h
  case refine_2.inl.inr.inl => exact (hs w' (.inl v) h).symm
  case refine_2.inr.inl.inl => exact hs w (.inl v') h
  case refine_2.inr.inl.inr.inr => exact hs w (hub u') h
  case refine_2.inr.inr.inr.inl => exact (hs w' (hub u) h).symm
  all_goals first | exact hH h | exact h.elim

private theorem augment_robust [Fintype V] (hG : G.IsVertexConnected 2) :
    Robust (k + 2) (augment U π G) := by
  classical
  intro S hS
  let L := (augment U π G).induce (S : Set (V ⊕ W ⊕ U))ᶜ
  change L.Connected
  by_cases h : ∀ u : U, hub u ∈ S
  · let T := Finset.univ.filter fun v => .inl v ∈ S
    have hT : T.card + hubs k ≤ S.card := by
      have hsub : T.disjSum ((∅ : Finset W).disjSum Finset.univ) ⊆ S := by
        rintro (v | w | u) hx
        · simpa [T] using hx
        · simp at hx
        · exact h u
      simpa [hU] using Finset.card_le_card hsub
    have hc := hG.connected_induce_compl T (by unfold hubs at hT; split at hT <;> omega)
    let φ : G.induce (T : Set V)ᶜ →g L :=
      ⟨fun v => ⟨.inl v.1, fun hv => v.2 (by simpa [T] using hv)⟩, fun h => h⟩
    obtain ⟨r⟩ := hc.nonempty
    have reach (v : V) (hv : .inl v ∉ S) : L.Reachable (φ r) ⟨.inl v, hv⟩ :=
      (hc.preconnected r ⟨v, by simpa [T] using hv⟩).map φ
    refine (connected_iff_exists_forall_reachable _).mpr ⟨φ r, ?_⟩
    rintro ⟨v | w | u, hx⟩
    · exact reach v hx
    · have hw : .inl (π w) ∉ S := fun hw => by
        have := Finset.card_pos.mpr ⟨π w, show π w ∈ T by simpa [T] using hw⟩
        rw [hubs, ite_eq_right (ne_zero_of_satellite hπ w)] at hT
        omega
      exact (reach _ hw).trans (show L.Adj ⟨_, hw⟩ ⟨_, hx⟩ from rfl).reachable
    · exact (hx (h u)).elim
  · push Not at h
    obtain ⟨u, hu⟩ := h
    have hk : k ≠ 0 := by
      rintro rfl
      have := Fintype.card_pos_iff.mpr ⟨u⟩
      simp [hU, hubs] at this
    have sat (w : W) (hw : satellite w ∉ S) : L.Reachable ⟨hub u, hu⟩ ⟨satellite w, hw⟩ :=
      (show L.Adj ⟨hub u, hu⟩ ⟨satellite w, hw⟩ from trivial).reachable
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨hub u, hu⟩, ?_⟩
    rintro ⟨v | w | u', hx⟩
    · by_cases hv : ∃ w, π w = v ∧ satellite w ∉ S
      · obtain ⟨w, hw, hwS⟩ := hv
        exact (sat w hwS).trans (show L.Adj ⟨_, hwS⟩ ⟨_, hx⟩ from hw).reachable
      · -- The satellites of `v` are deleted, so at most one more vertex is. Hence `v` has a
        -- neighbour that survives with one of its satellites.
        obtain ⟨y, hy, hyS, w, hw, hwS⟩ :
            ∃ y, G.Adj v y ∧ .inl y ∉ S ∧ ∃ w, π w = y ∧ satellite w ∉ S := by
          by_contra! hbad
          push Not at hv
          let A : Finset (V ⊕ W ⊕ U) := (Finset.univ.filter fun w => π w = v).map
            (Function.Embedding.inl.trans Function.Embedding.inr)
          have hA : A ⊆ S := fun z hz => by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
            exact hv w (by simpa using hw)
          have hc : (S \ A).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hA, Finset.card_map, hπ]
            omega
          let base : V ⊕ W ⊕ U → Option V := Sum.elim some (Sum.elim (some ∘ π) fun _ => none)
          have pick (y : V) (hy : G.Adj v y) : ∃ z ∈ S \ A, base z = some y := by
            by_cases hyS : .inl y ∈ S
            · exact ⟨.inl y, by simp [A, hyS], rfl⟩
            · obtain ⟨w, hw⟩ := Finset.card_pos.mp (hπ y ▸ Nat.pos_of_ne_zero hk)
              have hw' : π w = y := by simpa using hw
              exact ⟨satellite w, by simp [A, hbad y hy hyS w hw', hw', hy.ne'],
                congrArg some hw'⟩
          obtain ⟨y₁, h₁, y₂, h₂, hne⟩ := Finset.one_lt_card.mp (hG.two_le_degree v)
          obtain ⟨z₁, hz₁, e₁⟩ := pick y₁ (by simpa using h₁)
          obtain ⟨z₂, hz₂, e₂⟩ := pick y₂ (by simpa using h₂)
          rw [Finset.card_le_one.mp hc z₁ hz₁ z₂ hz₂] at e₁
          exact hne (Option.some.inj (e₁.symm.trans e₂))
        exact ((sat w hwS).trans (show L.Adj ⟨_, hwS⟩ ⟨_, hyS⟩ from hw).reachable).trans
          (show L.Adj ⟨_, hyS⟩ ⟨_, hx⟩ from hy.symm).reachable
    · exact sat w hx
    · have hW : (Finset.univ : Finset W).card = Fintype.card V * k := by
        rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (by simp)]
        simp [hπ]
      have := Nat.mul_le_mul_right k (show 3 ≤ Fintype.card V from hG.card_gt)
      obtain ⟨z, hz, hzS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ.map
        (Function.Embedding.inl.trans Function.Embedding.inr)) (by rw [Finset.card_map, hW]; omega)
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hz
      exact (sat w hzS).trans (show L.Adj ⟨_, hzS⟩ ⟨_, hx⟩ from trivial).reachable

private theorem of_augment_robust [Fintype V] (hV : 3 ≤ Fintype.card V)
    (hR : Robust (k + 2) (augment U π G)) [DecidableRel G.Adj] :
    G.Connected ∧ ∀ v, 2 ≤ G.degree v := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · -- After deleting the hubs, contract each satellite to its vertex.
    let S : Finset (V ⊕ W ⊕ U) := (∅ : Finset V).disjSum ((∅ : Finset W).disjSum Finset.univ)
    have hS : S.card < k + 2 := by
      simp only [S, Finset.card_disjSum, Finset.card_empty, Finset.card_univ, hU, hubs]
      split <;> omega
    let p : V ⊕ W ⊕ U → V := Sum.elim id (Sum.elim π fun _ => Classical.arbitrary V)
    have step {x y} (r : ((augment U π G).induce (S : Set (V ⊕ W ⊕ U))ᶜ).Reachable x y) :
        G.Reachable (p x) (p y) := by
      obtain ⟨q⟩ := r
      induction q with
      | nil => rfl
      | @cons x y _ h _ ih =>
        refine Reachable.trans ?_ ih
        obtain ⟨v | w | u, hx⟩ := x <;> obtain ⟨v' | w' | u', hy⟩ := y
        case inl.inl => exact (show G.Adj v v' from h).reachable
        case inl.inr.inl =>
          change G.Reachable v (π w')
          rw [show π w' = v from h]
        case inr.inl.inl =>
          change G.Reachable (π w) v'
          rw [show π w = v' from h]
        case inr.inl.inr.inl => exact False.elim h
        all_goals simp [S] at hx hy
    exact ⟨fun v v' => step ((hR S hS).preconnected ⟨.inl v, by simp [S]⟩ ⟨.inl v', by simp [S]⟩)⟩
  · intro v
    have key (A : Finset V) (hA : A.card ≤ 1) (hv : v ∉ A) : ∃ y, y ∉ A ∧ G.Adj v y := by
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := insert v A) (t := Finset.univ) (by
          have := Finset.card_insert_le v A
          rw [Finset.card_univ]
          omega)
      rw [Finset.mem_insert, not_or] at hy
      obtain ⟨z, hz, ha⟩ := hR.exists_adj (x := .inl v) (y := .inl y)
        (S := A.disjSum ((Finset.univ.filter fun w => π w = v).disjSum ∅))
        (by rw [Finset.card_disjSum, Finset.card_disjSum, hπ, Finset.card_empty]; omega)
        (by simpa using hv) (by simpa using hy.2) (fun h => hy.1 (Sum.inl_injective h).symm)
      rcases z with y' | w | u
      · exact ⟨y', by simpa using hz, ha⟩
      · exact (hz (by simpa using show π w = v from ha)).elim
      · exact ha.elim
    obtain ⟨y₁, -, h₁⟩ := key ∅ (by simp) (by simp)
    obtain ⟨y₂, h₂', h₂⟩ := key {y₁} (by simp) (by simpa using h₁.ne)
    exact Finset.one_lt_card.mpr ⟨y₁, by simpa using h₁, y₂, by simpa using h₂,
      fun h => h₂' (by simp [h])⟩

omit hπ hU [Fintype W] [Fintype U] [DecidableEq V] in
-- A connected graph with these degrees and at most `|V|` edges is a cycle.
private theorem vertexConnected_two [Fintype V] (hc : G.Connected) [DecidableRel G.Adj]
    (hd : ∀ v, 2 ≤ G.degree v) (he : G.edgeSet.ncard ≤ Fintype.card V) :
    G.IsVertexConnected 2 := by
  classical
  have h₂ : ∀ v, G.degree v = 2 := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    have h : ∑ _v : V, 2 = ∑ v, G.degree v :=
      le_antisymm (Finset.sum_le_sum fun v _ => hd v) (by rw [hs, hcard]; simp; omega)
    exact fun v => ((Finset.sum_eq_sum_iff_of_le fun v _ => hd v).mp h v (Finset.mem_univ v)).symm
  have hcyc : G.IsCycles := fun v _ => (G.ncard_neighborSet v).trans (h₂ v)
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨c, hc', hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk a) (v := a) rfl
    (Set.nonempty_of_ncard_ne_zero (by rw [G.ncard_neighborSet, h₂]; decide))
  have hmem (v : V) : v ∈ c.toSubgraph.verts :=
    hv ▸ ConnectedComponent.eq.mpr (hc.preconnected v a)
  have htop : c.toSubgraph = ⊤ := Subgraph.ext (Set.eq_univ_of_forall hmem) (by
    ext v w
    exact hc'.adj_toSubgraph_iff_of_isCycles hcyc (hmem v) w)
  exact (isVertexConnected_two_iff_hasOpenEarDecomposition G).mpr (htop ▸ .cycle c hc')

private theorem augment_iff [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (∃ H ≤ augment U π G, H.edgeSet.ncard ≤
        Fintype.card V + Fintype.card W * (Fintype.card U + 1) ∧ Robust (k + 2) H) ↔
      ∃ H ≤ G, H.edgeSet.ncard ≤ Fintype.card V ∧ Robust 2 H := by
  classical
  constructor
  · rintro ⟨H, hH, he, hR⟩
    have h := eq_augment hπ hU hH hR
    rw [h] at he hR
    rw [ncard_augment] at he
    obtain ⟨hc, hd⟩ := of_augment_robust hπ hU hV hR
    exact ⟨H.comap Sum.inl, fun v v' ha => hH (show H.Adj (.inl v) (.inl v') from ha), by omega,
      (vertexConnected_two hc hd (by omega)).2⟩
  · rintro ⟨H, hH, he, hR⟩
    refine ⟨augment U π H, ?_, by rw [ncard_augment]; omega, augment_robust hπ hU ⟨hV, hR⟩⟩
    rintro (v | w | u) (v' | w' | u') h
    exacts [hH h, h, h, h, h, h, h, h, h]

end Augment

private theorem feasible_of_iso {X Y : Type} {G : SimpleGraph X} {G' : SimpleGraph Y} (e : G ≃g G')
    {B K : ℕ} (h : ∃ H ≤ G, H.edgeSet.ncard ≤ B ∧ Robust K H) :
    ∃ H ≤ G', H.edgeSet.ncard ≤ B ∧ Robust K H := by
  obtain ⟨H, hH, hB, hR⟩ := h
  refine ⟨H.map e.toEquiv.toEmbedding, ?_, ?_, hR.of_iso (SimpleGraph.Iso.map e.toEquiv H)⟩
  · rw [SimpleGraph.map_le_iff_le_comap]
    exact fun x y h => e.map_rel_iff.mpr (hH h)
  · rw [SimpleGraph.edgeSet_map]
    exact (Set.ncard_image_of_injective _ (Function.Embedding.injective _)).trans_le hB

/-! ### The instance -/

open MinimumKConnectedSubgraph
open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible)

-- Satellite `s` is the vertex `N + s`, joined to the vertex `s / k`. Hub `u` is the vertex
-- `N + (N * k + u)`.
private def links (k N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N * k)).flatMap fun s =>
    (s / k, N + s) :: (List.range (hubs k)).map fun u => (N + s, N + (N * k + u))

private def build (k n : ℕ) (es : List (ℕ × ℕ)) : MinimumKConnectedSubgraphFixedKInstance :=
  (n + 1 + ((n + 1) * k + hubs k), links k (n + 1) ++ (spokes n ++ es),
    n + 1 + (n + 1) * k * (hubs k + 1))

private theorem mem_links {k N x y : ℕ} : (x, y) ∈ links k N ↔ ∃ s < N * k,
    (x = s / k ∧ y = N + s) ∨ ∃ u < hubs k, x = N + s ∧ y = N + (N * k + u) := by
  simp only [links, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.mem_map, eq_comm]

-- The numeric shape of a satellite edge: first the edges to `G`, then those to the hubs.
private theorem links_cases {k N a b : ℕ} (h : (a, b) ∈ links k N) :
    (a = (b - N) / k ∧ a < N ∧ N ≤ b ∧ b < N + N * k) ∨
      (N ≤ a ∧ a < N + N * k ∧ N + N * k ≤ b ∧ b < N + (N * k + hubs k)) := by
  obtain ⟨s, hs, ⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩⟩ := mem_links.mp h
  · have := Nat.div_lt_of_lt_mul (Nat.mul_comm N k ▸ hs)
    rw [Nat.add_sub_cancel_left]
    omega
  · omega

private theorem links_nodup (k N : ℕ) : (links k N).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun s hs => ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_range.map fun u u' h => by simpa using h⟩
    grind
  · intro s hs s' hs' hne
    refine List.disjoint_left.mpr ?_
    grind

private theorem links_length (k N : ℕ) : (links k N).length = N * k * (hubs k + 1) := by
  simp [links, List.length_flatMap]

private theorem cone_range {n a b : ℕ} {es : List (ℕ × ℕ)} (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : (a, b) ∈ spokes n ++ es) : a < n + 1 ∧ b < n + 1 := by
  rcases List.mem_append.mp h with h | h
  · simp only [spokes, List.mem_map, List.mem_range, Prod.mk.injEq] at h
    omega
  · have := he _ h
    omega

private theorem build_wellFormed {k n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (withK (k + 2) (build k n es)) ↔ WellFormed (cone n es) := by
  have hl := links_length k (n + 1)
  have hr (a b : ℕ) (h : (a, b) ∈ spokes n ++ es) := cone_range he h
  have hs (a b : ℕ) (h : (a, b) ∈ links k (n + 1)) := links_cases h
  have hk := Nat.le_mul_of_pos_left k (show 0 < n + 1 by omega)
  simp only [WellFormed, withK, build, show n ≠ 1 by omega, ite_false]
  generalize spokes n ++ es = E at hr ⊢
  rw [List.nodup_append, List.length_append, hl]
  simp only [List.mem_append, not_or]
  constructor
  · rintro ⟨⟨⟨-, hd, -⟩, hm⟩, -, -, -, hb⟩
    refine ⟨⟨hd, fun e h => ?_⟩, by omega, by omega, by omega, by omega⟩
    have h' := (hm e (.inr h)).2.2
    exact ⟨(hr _ _ h).1, (hr _ _ h).2, h'.1, h'.2.2⟩
  · rintro ⟨⟨hd, hm⟩, -, -, -, hb⟩
    refine ⟨⟨⟨links_nodup _ _, hd, ?_⟩, ?_⟩, by omega, by omega, by omega, by omega⟩
    · rintro ⟨a, b⟩ h _ h' rfl
      have := hs _ _ h
      have := hr _ _ h'
      omega
    · rintro ⟨a, b⟩ (h | h)
      · have := hs _ _ h
        exact ⟨by omega, by omega, by omega, fun h' => by have := hs _ _ h'; omega,
          fun h' => by have := hr _ _ h'; omega⟩
      · have := hr _ _ h
        exact ⟨by omega, by omega, (hm _ h).2.2.1, fun h' => by have := hs _ _ h'; omega,
          (hm _ h).2.2.2⟩

-- The numbering of the vertices, satellites and hubs.
private def place {N m r : ℕ} : Fin N ⊕ Fin m ⊕ Fin r ≃ Fin (N + (m + r)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private theorem place_val {N m r : ℕ} (x : Fin N ⊕ Fin m ⊕ Fin r) :
    (place x).val = match x with
      | .inl v => v.val
      | .inr (.inl s) => N + s
      | .inr (.inr u) => N + (m + u) := by
  rcases x with v | s | u <;> rfl

private theorem mem_build {k n : ℕ} {es : List (ℕ × ℕ)} (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (x y : Fin (n + 1) ⊕ Fin ((n + 1) * k) ⊕ Fin (hubs k)) :
    ((place x).val, (place y).val) ∈ links k (n + 1) ++ (spokes n ++ es) ↔
      match x, y with
      | .inl v, .inl v' => (v.val, v'.val) ∈ spokes n ++ es
      | .inl v, .inr (.inl s) => Fin.divNat s = v
      | .inr (.inl _), .inr (.inr _) => True
      | _, _ => False := by
  have key {a b : ℕ} (h : (a, b) ∈ links k (n + 1) ++ (spokes n ++ es)) :=
    (List.mem_append.mp h).imp links_cases (cone_range he)
  rcases x with v | s | u <;> rcases y with v' | s' | u' <;>
    simp only [place_val, iff_true, iff_false]
  case inl.inl =>
    refine ⟨fun h => (List.mem_append.mp h).resolve_left fun h => ?_, List.mem_append_right _⟩
    have := links_cases h
    omega
  case inl.inr.inl =>
    refine ⟨fun h => Fin.ext ?_, ?_⟩
    · have := key h
      rw [Nat.add_sub_cancel_left] at this
      change s'.val / k = v
      omega
    · rintro rfl
      exact List.mem_append_left _ (mem_links.mpr ⟨s', s'.isLt, .inl ⟨rfl, rfl⟩⟩)
  case inr.inl.inr.inr =>
    exact List.mem_append_left _
      (mem_links.mpr ⟨s, s.isLt, .inr ⟨u', u'.isLt, rfl, rfl⟩⟩)
  all_goals
    intro h
    have := key h
    omega

private theorem build_adj {k n : ℕ} {es : List (ℕ × ℕ)} (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (x y : Fin (n + 1) ⊕ Fin ((n + 1) * k) ⊕ Fin (hubs k)) :
    (Graph (withK (k + 2) (build k n es))).Adj (place x) (place y) ↔
      (augment (Fin (hubs k)) Fin.divNat (Graph (cone n es))).Adj x y := by
  change (place x ≠ place y ∧ (_ ∈ links k (n + 1) ++ (spokes n ++ es) ∨
    _ ∈ links k (n + 1) ++ (spokes n ++ es))) ↔ _
  rw [place.injective.ne_iff, mem_build he x y, mem_build he y x]
  rcases x with v | s | u <;> rcases y with v' | s' | u'
  · exact and_congr Sum.inl_injective.ne_iff Iff.rfl
  all_goals simp [augment]

private theorem build_feasible {k n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MinimumKConnectedSubgraphFeasible (withK (k + 2) (build k n es)) ↔
      HamiltonianPathUndirectedFeasible (n, es) := by
  let e : augment (Fin (hubs k)) Fin.divNat (Graph (cone n es)) ≃g
      Graph (withK (k + 2) (build k n es)) := ⟨place, fun {x y} => build_adj he x y⟩
  have hπ (v : Fin (n + 1)) :
      (Finset.univ.filter fun w : Fin ((n + 1) * k) => w.divNat = v).card = k := by
    have h (p : Fin (n + 1) × Fin k) : (finProdFinEquiv p).divNat = p.1 :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)
    rw [Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [h]
  have h := augment_iff (G := Graph (cone n es)) hπ (Fintype.card_fin (hubs k)) (by simp; omega)
  simp only [Fintype.card_fin] at h
  refine Iff.trans ⟨feasible_of_iso e.symm, feasible_of_iso e⟩ (h.trans ?_)
  rw [← show _ ↔ HamiltonianPathUndirectedFeasible (n, es) from ⟨cone_backward hn, cone_forward hn⟩]
  simp only [MinimumKConnectedSubgraphFeasible, cone, show n ≠ 1 by omega, ite_false]
  rfl

private theorem build_correct {k n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (HamiltonianPathUndirected.WellFormed (n, es) ∧ HamiltonianPathUndirectedFeasible (n, es)) ↔
      WellFormed (withK (k + 2) (build k n es)) ∧
        MinimumKConnectedSubgraphFeasible (withK (k + 2) (build k n es)) := by
  rw [build_wellFormed hn he, build_feasible hn he, cone_edge_conditions (by omega)]
  refine ⟨fun ⟨hw, hf⟩ => ⟨⟨hw, .inr fun h => ?_⟩, hf⟩, fun ⟨hw, hf⟩ => ⟨hw.1, hf⟩⟩
  have := path_endpoints_bound hn hf
  simp only [h, List.length_nil] at this
  omega

/-! ### The reduction -/

open MetaMathlibExt.BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Input := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance

private def trivialYes (i : Input) : Bool := decide (i.1 = 1) && decide (i.2.length = 0)

-- Every vertex of a path on at least two vertices is an end of an edge, so there are at most
-- `2 * i.2.length` vertices. This keeps the output short although `i.1` is written in binary.
private def plausible (i : Input) : Bool :=
  decide (1 < i.1) && (decide (i.1 < 2 * i.2.length + 1) &&
    i.2.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1))

private def reduce (k : ℕ) (i : Input) : MinimumKConnectedSubgraphFixedKInstance :=
  if trivialYes i then build k 2 [(0, 1)]
  else if plausible i then build k (min i.1 (2 * i.2.length)) i.2 else (0, [], 0)

section Polynomial

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => min (f a) (g a) :=
  (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt) hf hg).congr fun a => by
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem polyAll {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).all (p a) := by
  have hl := PolyRaw.comp (PolyRaw.listFlatMap (f := fun a d => if p a d then [] else [true]) hh
    (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [true]))) PolyRaw.length
  refine (PolyRaw.comp (PolyRaw.pair hl (PolyRaw.const 0)) PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, List.all_eq_true]
  refine forall₂_congr fun d _ => ?_
  cases p a d <;> simp

end Polynomial

private theorem polyBuild (k : ℕ) :
    PolyRaw fun i : Input => build k (min i.1 (2 * i.2.length)) i.2 := by
  let m := fun i : Input => min i.1 (2 * i.2.length)
  have hm : PolyRaw m := polyMin PolyRaw.fst (PolyRaw.natMul (PolyRaw.const 2)
    (PolyRaw.comp PolyRaw.snd PolyRaw.length))
  have bound (i : Input) : m i ≤ 2 * (bitEncode i).length := by
    have h₁ := PolyRaw.length_le_encode_list i.2
    have h₂ : (bitEncode i.2).length ≤ (bitEncode i).length := by
      rw [PolyRaw.encode_prod i, List.length_append]
      omega
    have h₃ : m i ≤ 2 * i.2.length := min_le_right _ _
    omega
  have hN : PolyRaw fun i => m i + 1 := PolyRaw.comp hm PolyRaw.succ
  have hNk : PolyRaw fun i => (m i + 1) * k := PolyRaw.natMul hN (PolyRaw.const k)
  have hspokes : PolyRaw fun i => spokes (m i) :=
    PolyRaw.listMap (f := fun i v => (v, m i))
      (PolyRaw.range hm (2 * Polynomial.X) fun i => by simpa using bound i)
      (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst hm))
  have hlinks : PolyRaw fun i => links k (m i + 1) := by
    have up {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) :
        PolyRaw fun q : α × ℕ => f q.1 := PolyRaw.comp PolyRaw.fst hf
    have hs : PolyRaw fun q : Input × ℕ => m q.1 + 1 + q.2 := PolyRaw.natAdd (up hN) PolyRaw.snd
    refine PolyRaw.listFlatMap (f := fun i s => (s / k, m i + 1 + s) ::
      (List.range (hubs k)).map fun u => (m i + 1 + s, m i + 1 + ((m i + 1) * k + u)))
      (PolyRaw.range hNk ((2 * Polynomial.X + 1) * Polynomial.C k) fun i => ?_)
      (PolyRaw.cons (PolyRaw.pair (PolyRaw.natDiv PolyRaw.snd (PolyRaw.const k)) hs)
        (PolyRaw.listMap (h := fun _ => List.range (hubs k)) (PolyRaw.const _)
          (PolyRaw.pair (up hs)
            (PolyRaw.natAdd (up (up hN)) (PolyRaw.natAdd (up (up hNk)) PolyRaw.snd)))))
    have := bound i
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    exact Nat.mul_le_mul_right k (by omega)
  exact PolyRaw.pair (PolyRaw.natAdd hN (PolyRaw.natAdd hNk (PolyRaw.const _)))
    (PolyRaw.pair (PolyRaw.append hlinks (PolyRaw.append hspokes PolyRaw.snd))
      (PolyRaw.natAdd hN (PolyRaw.natMul hNk (PolyRaw.const _))))

private theorem polyReduce (k : ℕ) : PolyRaw (reduce k) := by
  have hn : PolyRaw fun i : Input => i.1 := PolyRaw.fst
  have hl : PolyRaw fun i : Input => i.2.length := PolyRaw.comp PolyRaw.snd PolyRaw.length
  have lt {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => decide (f a < g a) := PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt
  have hyes : PolyRaw trivialYes := PolyRaw.boolOp and
    (PolyRaw.comp (PolyRaw.pair hn (PolyRaw.const 1)) PolyRaw.natEq)
    (PolyRaw.comp (PolyRaw.pair hl (PolyRaw.const 0)) PolyRaw.natEq)
  have hn' : PolyRaw fun q : Input × (ℕ × ℕ) => q.1.1 := PolyRaw.comp PolyRaw.fst hn
  have hok : PolyRaw plausible := PolyRaw.boolOp and (lt (PolyRaw.const 1) hn)
    (PolyRaw.boolOp and
      (lt hn (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hl) (PolyRaw.const 1)))
      (polyAll PolyRaw.snd (PolyRaw.boolOp and
        (lt (PolyRaw.comp PolyRaw.snd PolyRaw.fst) hn')
        (lt (PolyRaw.comp PolyRaw.snd PolyRaw.snd) hn'))))
  exact PolyRaw.ite hyes (PolyRaw.const _) (PolyRaw.ite hok (polyBuild k) (PolyRaw.const _))

private theorem reduce_correct (k : ℕ) (i : Input) :
    (HamiltonianPathUndirected.WellFormed i ∧ HamiltonianPathUndirectedFeasible i) ↔
      WellFormed (withK (k + 2) (reduce k i)) ∧
        MinimumKConnectedSubgraphFeasible (withK (k + 2) (reduce k i)) := by
  obtain ⟨n, es⟩ := i
  unfold reduce
  split_ifs with h₁ h₂
  · obtain ⟨rfl, rfl⟩ : n = 1 ∧ es = [] := by simpa [trivialYes] using h₁
    rw [← build_correct (by decide) (by simp)]
    refine iff_of_true ⟨by simp [HamiltonianPathUndirected.WellFormed], [0], by simp, rfl,
      fun v => by simp [Subsingleton.elim v 0], by simp⟩
      ⟨by simp [HamiltonianPathUndirected.WellFormed], [0, 1], by simp, rfl, ?_, ?_⟩
    · intro v
      fin_cases v <;> simp
    · intro j hj
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨by simp, .inl (by simp)⟩
  · obtain ⟨hn, hl, he⟩ : 1 < n ∧ n < 2 * es.length + 1 ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
      simpa [plausible] using h₂
    rw [show min n (2 * es.length) = n by omega]
    exact build_correct hn he
  · refine iff_of_false (fun ⟨⟨hn, _, he⟩, hf⟩ => ?_) (fun h => ?_)
    · by_cases h : n = 1
      · have hes : es = [] := List.eq_nil_iff_forall_not_mem.mpr fun e h' => by
          have := he e h'
          simp only at this
          omega
        exact h₁ (by simp [trivialYes, h, hes])
      · have hn' : 1 < n := by
          simp only at hn
          omega
        have hl := path_endpoints_bound hn' hf
        refine h₂ ?_
        simpa [plausible, hn', show n < 2 * es.length + 1 by omega] using
          fun a b h => ⟨(he _ h).1, (he _ h).2.1⟩
    · simp [WellFormed, withK] at h

/-- **SAT reduces to MINIMUM K-CONNECTED SUBGRAPH for every fixed `K ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT31], comment (Chung and
Graham, 1977). -/
public theorem satDec_polyManyOneRed_minimumKConnectedSubgraphFixedK (K : ℕ) (hK : 2 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (minimumKConnectedSubgraphFixedKDec K) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  refine HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨fun x => bitEncode ((bitDecode x).elim (0, [], 0) (reduce k)), ?_, fun x => ?_⟩
  · exact IsPolyTime.comp (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) (polyReduce k) _) polyEncode
  · rw [minimumKConnectedSubgraphFixedKDec, bitDecode_bitEncode,
      HamiltonianPathUndirected.hamiltonianPathUndirectedDec]
    cases bitDecode (α := Input) x with
    | none => simp [WellFormed, withK]
    | some i => exact decide_eq_decide.mpr (reduce_correct k i)

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
