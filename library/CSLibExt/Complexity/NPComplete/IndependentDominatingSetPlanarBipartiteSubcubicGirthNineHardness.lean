/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetPlanarBipartiteSubcubicGirthNineDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineHardness
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

/-!
# SAT reduces to INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of girth at least 9

This module proves `satDec_polyManyOneRed_independentDominatingSetPlanarBipartiteSubcubicGirthNine`.

The reduction starts from the instances of DOMINATING SET on the same class of graphs that
`CSLibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineHardness` builds. Every
edge becomes a path with three inner vertices, and the bound grows by one for every edge. This
construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete
namespace IndependentDominatingSetPlanarBipartiteSubcubicGirthNine

open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open IndependentDominatingSet (IndependentDominatingSetInstance IndependentDominatingSetFeasible)
open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

/-! ### Subdividing every edge by three vertices -/

section Subdivision

variable {V E : Type*} {G : SimpleGraph V} {a b : E → V}

-- The edges of `G` are the pairs `{a e, b e}`, without repetition.
private structure Ends (G : SimpleGraph V) (a b : E → V) : Prop where
  adj_iff : ∀ {u v}, G.Adj u v ↔ ∃ e, s(a e, b e) = s(u, v)
  inj : Function.Injective fun e => s(a e, b e)

private theorem Ends.adj (h : Ends G a b) (e : E) : G.Adj (a e) (b e) := h.adj_iff.2 ⟨e, rfl⟩

-- The path that replaces the edge `e`, with three new vertices between the ends of `e`.
private def stop (a b : E → V) (e : E) : Fin 5 → V ⊕ E × Fin 3 :=
  ![.inl (a e), .inr (e, 0), .inr (e, 1), .inr (e, 2), .inl (b e)]

-- Every edge is replaced by its path.
private def subdivision (a b : E → V) : SimpleGraph (V ⊕ E × Fin 3) :=
  .fromRel fun x y => ∃ e, ∃ k : Fin 4, x = stop a b e k.castSucc ∧ y = stop a b e k.succ

private theorem not_adj_old {v w : V} : ¬ (subdivision a b).Adj (.inl v) (.inl w) := by
  simp [subdivision, stop, Fin.exists_fin_succ]

private theorem adj_old_new {v : V} {e : E} {s : Fin 3} :
    (subdivision a b).Adj (.inl v) (.inr (e, s)) ↔ v = a e ∧ s = 0 ∨ v = b e ∧ s = 2 := by
  simp [subdivision, stop, Fin.exists_fin_succ, and_comm]

private theorem adj_new_new {e f : E} {s t : Fin 3} :
    (subdivision a b).Adj (.inr (e, s)) (.inr (f, t)) ↔
      e = f ∧ (s.val + 1 = t ∨ t.val + 1 = s) := by
  fin_cases s <;> fin_cases t <;> simp [subdivision, stop, Fin.exists_fin_succ, eq_comm]

-- The neighbours of a new vertex are the two vertices next to it on its path.
private theorem eq_stop_of_adj {e : E} {s : Fin 3} {y : V ⊕ E × Fin 3}
    (h : (subdivision a b).Adj (.inr (e, s)) y) :
    y = stop a b e s.castSucc.castSucc ∨ y = stop a b e s.succ.succ := by
  obtain ⟨-, ⟨f, k, h, rfl⟩ | ⟨f, k, rfl, h⟩⟩ := h <;> fin_cases s <;> fin_cases k <;>
    simp_all [stop]

private theorem isBipartite_subdivision (a b : E → V) : (subdivision a b).IsBipartite := by
  refine (SimpleGraph.Coloring.mk (Sum.elim (fun _ => true) fun p => p.2 = 1) ?_).colorable
  rintro _ _ ⟨-, ⟨e, k, rfl, rfl⟩ | ⟨e, k, rfl, rfl⟩⟩ <;> fin_cases k <;> simp [stop]

-- An old vertex has at most one neighbour on the path of an edge.
private theorem Ends.eq_of_adj (h : Ends G a b) {v : V} {e : E} {s t : Fin 3}
    (hs : (subdivision a b).Adj (.inl v) (.inr (e, s)))
    (ht : (subdivision a b).Adj (.inl v) (.inr (e, t))) : s = t := by
  have := (h.adj e).ne
  rcases adj_old_new.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases adj_old_new.1 ht with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> simp_all

private theorem degree_subdivision_le (h : Ends G a b) [∀ v, Fintype (G.neighborSet v)]
    (hG : ∀ v, G.degree v ≤ 3) (x : V ⊕ E × Fin 3)
    [Fintype ((subdivision a b).neighborSet x)] : (subdivision a b).degree x ≤ 3 := by
  classical
  rcases x with v | ⟨e, s⟩
  · -- A new neighbour of an old vertex is determined by its edge.
    refine (Finset.card_le_card_of_injOn (t := G.incidenceFinset v)
      (Sum.elim (fun w => s(w, w)) fun p => s(a p.1, b p.1)) ?_ ?_).trans
        ((G.card_incidenceFinset_eq_degree v).trans_le (hG v))
    · rintro (w | ⟨e, s⟩) hw <;> rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
      · exact (not_adj_old hw).elim
      · rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset]
        exact ⟨h.adj e, by rcases adj_old_new.1 hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp⟩
    · rintro (w | ⟨e, s⟩) hw (w' | ⟨f, t⟩) hw' hww' <;>
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw hw'
      · exact (not_adj_old hw).elim
      · exact (not_adj_old hw).elim
      · exact (not_adj_old hw').elim
      · obtain rfl := h.inj hww'
        rw [h.eq_of_adj hw hw']
  · refine (Finset.card_le_card (t := {stop a b e s.castSucc.castSucc, stop a b e s.succ.succ})
      fun y hy => ?_).trans (Finset.card_le_two.trans (by decide))
    simpa using eq_stop_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)

-- Two different pairs have at least three elements together.
private theorem two_lt_card_pairs [DecidableEq V] {p q r s : V} (hpq : p ≠ q) (hrs : r ≠ s)
    (h : s(p, q) ≠ s(r, s)) : 2 < ({p, q, r, s} : Finset V).card := by
  rw [Finset.two_lt_card]
  by_cases hr : r = p ∨ r = q
  · exact ⟨p, by simp, q, by simp, s, by simp, hpq, by grind, by grind⟩
  · exact ⟨p, by simp, q, by simp, r, by simp, hpq, by grind, by grind⟩

private theorem nine_le_egirth_subdivision (h : Ends G a b) : 9 ≤ (subdivision a b).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro x c hc
  let C := c.support.tail.toFinset
  have hC : ∀ {y}, y ∈ C ↔ y ∈ c.toSubgraph.verts := fun {y} => by
    rw [List.mem_toFinset, c.mem_verts_toSubgraph, c.mem_support_iff]
    exact ⟨.inr, fun hy => hy.elim (fun hy => hy ▸ c.end_mem_tail_support hc.not_nil) id⟩
  -- Every vertex of the cycle has two neighbours on it.
  have hT : ∀ y ∈ C, ∃ z ∈ C, ∃ z' ∈ C, z ≠ z' ∧
      (subdivision a b).Adj y z ∧ (subdivision a b).Adj y z' := fun y hy => by
    obtain ⟨z, z', hne, hz⟩ := Set.ncard_eq_two.1
      (hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.1 (hC.1 hy)))
    have h₁ : c.toSubgraph.Adj y z := hz.ge (.inl rfl)
    have h₂ : c.toSubgraph.Adj y z' := hz.ge (.inr rfl)
    exact ⟨z, hC.2 h₁.snd_mem, z', hC.2 h₂.snd_mem, hne, h₁.adj_sub, h₂.adj_sub⟩
  -- With a new vertex, the whole path of its edge lies on the cycle.
  have hstep : ∀ e s, .inr (e, s) ∈ C →
      stop a b e s.castSucc.castSucc ∈ C ∧ stop a b e s.succ.succ ∈ C := by
    intro e s hs
    obtain ⟨y, hy, z, hz, hyz, hsy, hsz⟩ := hT _ hs
    rcases eq_stop_of_adj hsy with rfl | rfl <;> rcases eq_stop_of_adj hsz with rfl | rfl
    exacts [absurd rfl hyz, ⟨hy, hz⟩, ⟨hz, hy⟩, absurd rfl hyz]
  have hpath : ∀ e s, .inr (e, s) ∈ C →
      (∀ t, .inr (e, t) ∈ C) ∧ .inl (a e) ∈ C ∧ .inl (b e) ∈ C := by
    intro e s hs
    have h₀ := hstep e 0
    have h₁ := hstep e 1
    have h₂ := hstep e 2
    simp only [Fin.forall_fin_succ]
    fin_cases s <;> simp_all [stop]
  obtain ⟨v, hv⟩ : ∃ v, .inl v ∈ C := by
    have hx := hC.2 c.start_mem_verts_toSubgraph
    rcases x with v | ⟨e, s⟩
    exacts [⟨v, hx⟩, ⟨a e, (hpath e s hx).2.1⟩]
  obtain ⟨y | ⟨e, s⟩, hy, z | ⟨f, t⟩, hz, hyz, hvy, hvz⟩ := hT _ hv
  · exact (not_adj_old hvy).elim
  · exact (not_adj_old hvy).elim
  · exact (not_adj_old hvz).elim
  have hef : e ≠ f := by
    rintro rfl
    exact hyz (by rw [h.eq_of_adj hvy hvz])
  obtain ⟨hs, hae, hbe⟩ := hpath e s hy
  obtain ⟨ht, haf, hbf⟩ := hpath f t hz
  -- The paths of two different edges have at least three old and six new vertices together.
  have hsub : ({a e, b e, a f, b f} : Finset V).disjSum (({e, f} : Finset E) ×ˢ Finset.univ) ⊆
      C := by
    rintro (u | ⟨g, r⟩) hu
    · simp only [Finset.inl_mem_disjSum, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton] at hu
      rcases hu.1 with rfl | rfl
      exacts [hs r, ht r]
  have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have := two_lt_card_pairs (h.adj e).ne (h.adj f).ne (h.inj.ne hef)
  rw [Finset.card_disjSum, Finset.card_product, Finset.card_pair hef, Finset.card_univ,
    Fintype.card_fin, List.length_tail, c.length_support] at hle
  exact_mod_cast (by omega : 9 ≤ c.length)

private theorem isPlanar_subdivision [Finite V] (h : Ends G a b) (hG : G.IsPlanar) :
    (subdivision a b).IsPlanar := by
  rcases hG with hV | ⟨f, hf, -, hcross⟩
  · exact .inl fun ⟨x⟩ => hV (x.elim (⟨·⟩) fun p => ⟨a p.1⟩)
  -- `L e t` is the point at time `t` on the segment of the edge `e`.
  let L (e : E) : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (f (a e)) (f (b e))
  have hL : ∀ e, Function.Injective (L e) := fun e =>
    AffineMap.lineMap_injective ℝ (hf.ne (h.adj e).ne)
  -- The segments of two different edges meet only at their ends.
  have hold : ∀ {e e' t u}, e ≠ e' → t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
      L e t = L e' u → t = 0 ∨ t = 1 := by
    intro e e' t u hne ht hu htu
    have hmem : ∀ e, ∀ t ∈ Set.Icc (0 : ℝ) 1, L e t ∈ SimpleGraph.Segment (f (a e)) (f (b e)) :=
      fun e t ht => by
        rw [segment_eq_segment, segment_eq_image_lineMap]
        exact Set.mem_image_of_mem _ ht
    refine (hcross (h.adj e) (h.adj e') (fun hset => hne (h.inj (Sym2.eq_iff.2
      (Set.pair_eq_pair_iff.1 hset)))) ⟨hmem e t ht, htu ▸ hmem e' u hu⟩).1.imp ?_ ?_ <;> intro ht
    · exact hL e (ht.trans (AffineMap.lineMap_apply_zero _ _).symm)
    · exact hL e (ht.trans (AffineMap.lineMap_apply_one _ _).symm)
  -- Draw the new vertices of `e` at three times at which its segment meets no old vertex.
  have key : ∀ e, ∃ τ : Fin 3 ↪o ℝ, ∀ s, τ s ∈ Set.Ioo 0 1 ∧ L e (τ s) ∉ Set.range f := fun e => by
    obtain ⟨t, ht, hc⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff
      ((Set.finite_range f).preimage (hL e).injOn)).exists_subset_card_eq 3
    exact ⟨t.orderEmbOfFin hc, fun s => ht (t.orderEmbOfFin_mem hc s)⟩
  choose τ hτ using key
  let g : V ⊕ E × Fin 3 → ℝ × ℝ := Sum.elim f fun p => L p.1 (τ p.1 p.2)
  have hg : Function.Injective g := by
    rintro (v | ⟨e, s⟩) (w | ⟨e', t⟩) hvw
    · exact congrArg _ (hf hvw)
    · exact absurd ⟨v, hvw⟩ (hτ e' t).2
    · exact absurd ⟨w, hvw.symm⟩ (hτ e s).2
    · rcases eq_or_ne e e' with rfl | he
      · exact congrArg (fun s => Sum.inr (e, s)) ((τ e).injective (hL e hvw))
      · have h₁ := (hτ e s).1
        rcases hold he (Set.Ioo_subset_Icc_self h₁) (Set.Ioo_subset_Icc_self (hτ e' t).1) hvw with
          h₀ | h₀
        exacts [absurd h₀ h₁.1.ne', absurd h₀ h₁.2.ne]
  -- `T e k` is the time of the vertex `k` of the path of `e`.
  let T (e : E) : Fin 5 → ℝ := ![0, τ e 0, τ e 1, τ e 2, 1]
  have hT : ∀ e, Monotone (T e) := fun e => by
    refine Fin.monotone_iff_le_succ.2 fun k => ?_
    fin_cases k
    exacts [(hτ e 0).1.1.le, (τ e).monotone (by decide), (τ e).monotone (by decide),
      (hτ e 2).1.2.le]
  have hgT : ∀ e k, g (stop a b e k) = L e (T e k) := fun e k => by
    fin_cases k
    exacts [(AffineMap.lineMap_apply_zero _ _).symm, rfl, rfl, rfl,
      (AffineMap.lineMap_apply_one _ _).symm]
  -- Two different new edges meet only at a common end.
  have hmeet : ∀ {e e'} {k l : Fin 4} {t u}, t ∈ Set.Icc (T e k.castSucc) (T e k.succ) →
      u ∈ Set.Icc (T e' l.castSucc) (T e' l.succ) → L e t = L e' u → (e, k) ≠ (e', l) →
      L e t = g (stop a b e k.castSucc) ∨ L e t = g (stop a b e k.succ) := by
    intro e e' k l t u ht hu htu hne
    have hI : ∀ e k, T e k ∈ Set.Icc (0 : ℝ) 1 := fun e k =>
      ⟨hT e (Fin.zero_le k), hT e (Fin.le_last k)⟩
    rw [hgT, hgT]
    refine Or.imp (congrArg _) (congrArg _) ?_
    rcases eq_or_ne e e' with rfl | he
    · obtain rfl := hL e htu
      rcases lt_trichotomy k l with hkl | rfl | hkl
      · exact .inr (ht.2.antisymm ((hT e (Fin.succ_le_castSucc_iff.2 hkl)).trans hu.1))
      · exact absurd rfl hne
      · exact .inl ((hu.2.trans (hT e (Fin.succ_le_castSucc_iff.2 hkl))).antisymm ht.1)
    · rcases hold he ⟨(hI e _).1.trans ht.1, ht.2.trans (hI e _).2⟩
        ⟨(hI e' _).1.trans hu.1, hu.2.trans (hI e' _).2⟩ htu with rfl | rfl
      · exact .inl ((hI e _).1.antisymm ht.1)
      · exact .inr (ht.2.antisymm (hI e _).2)
  have hedge : ∀ {v w p}, (subdivision a b).Adj v w → p ∈ SimpleGraph.Segment (g v) (g w) →
      ∃ e, ∃ k : Fin 4, ({v, w} : Set _) = {stop a b e k.castSucc, stop a b e k.succ} ∧
        ∃ t ∈ Set.Icc (T e k.castSucc) (T e k.succ), L e t = p := by
    rintro v w p ⟨-, ⟨e, k, rfl, rfl⟩ | ⟨e, k, rfl, rfl⟩⟩ hp <;>
      rw [segment_eq_segment, hgT, hgT] at hp
    · rw [← image_segment, segment_eq_Icc (hT e k.castSucc_le_succ)] at hp
      exact ⟨e, k, rfl, hp⟩
    · rw [segment_symm, ← image_segment, segment_eq_Icc (hT e k.castSucc_le_succ)] at hp
      exact ⟨e, k, Set.pair_comm _ _, hp⟩
  refine .inr ⟨g, hg, fun v w hvw => hg.ne hvw.ne, fun v w x y hvw hxy hne p ⟨hp, hp'⟩ => ?_⟩
  obtain ⟨e, k, hvw, t, ht, rfl⟩ := hedge hvw hp
  obtain ⟨e', l, hxy, u, hu, hut⟩ := hedge hxy hp'
  have hne' : (e, k) ≠ (e', l) := by
    rintro ⟨⟩
    exact hne (hvw.trans hxy.symm)
  rw [← Set.image_pair g v w, ← Set.image_pair g x y, hvw, hxy, Set.image_pair, Set.image_pair]
  exact ⟨hmeet ht hu hut.symm hne', hut ▸ hmeet hu ht hut hne'.symm⟩

-- The new graph has an independent dominating set of at most `K + |E|` vertices exactly when `G`
-- has a dominating set of at most `K` vertices.
private theorem feasible_subdivision_iff [Fintype E] (h : Ends G a b) (K : ℕ) :
    (∃ T : Finset (V ⊕ E × Fin 3), T.card ≤ K + Fintype.card E ∧
      (∀ x, x ∈ T ∨ ∃ y ∈ T, (subdivision a b).Adj y x) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (subdivision a b).Adj x y) ↔
    ∃ S : Finset V, S.card ≤ K ∧ ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  classical
  constructor
  · rintro ⟨T, hcard, hdom, -⟩
    have hnew : ∀ e s, .inr (e, s) ∈ T ∨ stop a b e s.castSucc.castSucc ∈ T ∨
        stop a b e s.succ.succ ∈ T := fun e s => by
      rcases hdom (.inr (e, s)) with h | ⟨y, hy, hadj⟩
      · exact .inl h
      · rcases eq_stop_of_adj hadj.symm with rfl | rfl
        exacts [.inr (.inl hy), .inr (.inr hy)]
    -- Every edge `e` has a chosen new vertex `(e, p e)`.
    have hp : ∀ e, ∃ s, .inr (e, s) ∈ T := fun e => by
      rcases hnew e 1 with h | h | h
      exacts [⟨1, h⟩, ⟨0, h⟩, ⟨2, h⟩]
    choose p hp using hp
    let P : Finset (E × Fin 3) := Finset.univ.image fun e => (e, p e)
    have hP : P ⊆ T.toRight := fun q hq => by
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_toRight.2 (hp e)
    have hPc : P.card = Fintype.card E :=
      (Finset.card_image_of_injective _ fun e f h => congrArg Prod.fst h).trans Finset.card_univ
    -- Every other chosen new vertex pays for the end `a e` of its edge.
    refine ⟨T.toLeft ∪ (T.toRight \ P).image fun q => a q.1, ?_, fun v => ?_⟩
    · have h₁ := Finset.card_union_le T.toLeft ((T.toRight \ P).image fun q => a q.1)
      have h₂ := Finset.card_image_le (s := T.toRight \ P) (f := fun q => a q.1)
      have h₃ := Finset.card_sdiff_of_subset hP
      have h₄ := Finset.card_le_card hP
      have h₅ := T.card_toLeft_add_card_toRight
      omega
    set S := T.toLeft ∪ (T.toRight \ P).image fun q => a q.1
    have hold : ∀ u, .inl u ∈ T → u ∈ S := fun u hu =>
      Finset.mem_union_left _ (Finset.mem_toLeft.2 hu)
    have hextra : ∀ e s, .inr (e, s) ∈ T → a e ∉ S → s = p e := fun e s hs ha => by
      by_contra hne
      refine ha (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, s), Finset.mem_sdiff.2
        ⟨Finset.mem_toRight.2 hs, fun hq => hne ?_⟩, rfl⟩))
      obtain ⟨f, -, hf⟩ := Finset.mem_image.1 hq
      cases hf
      rfl
    rcases hdom (.inl v) with hv | ⟨u | ⟨e, s⟩, hy, hyv⟩
    · exact .inl (hold v hv)
    · exact (not_adj_old hyv).elim
    have hyv := adj_old_new.1 hyv.symm
    have he : a e ∈ S ∨ b e ∈ S := by
      by_contra! hne
      have h₀ : .inr (e, 0) ∈ T ∨ .inl (a e) ∈ T ∨ .inr (e, 1) ∈ T := hnew e 0
      have h₂ : .inr (e, 2) ∈ T ∨ .inr (e, 1) ∈ T ∨ .inl (b e) ∈ T := hnew e 2
      grind
    rcases hyv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact he.imp_right fun hb => ⟨_, hb, (h.adj e).symm⟩
    · exact he.symm.imp_right fun ha => ⟨_, ha, h.adj e⟩
  · rintro ⟨S, hcard, hdom⟩
    -- If exactly one end of `e` is in `S`, choose the new vertex next to the other end; otherwise
    -- choose the middle vertex.
    let p (e : E) : Fin 3 :=
      if a e ∈ S then if b e ∈ S then 1 else 2 else if b e ∈ S then 0 else 1
    have hp : ∀ {e s}, .inr (e, s) ∈ S.disjSum (Finset.univ.image fun e => (e, p e)) ↔ p e = s := by
      simp
    refine ⟨S.disjSum (Finset.univ.image fun e => (e, p e)), ?_, ?_, ?_⟩
    · rw [Finset.card_disjSum]
      exact Nat.add_le_add hcard (Finset.card_image_le.trans Finset.card_univ.le)
    · rintro (v | ⟨e, s⟩)
      · by_cases hv : v ∈ S
        · exact .inl (Finset.inl_mem_disjSum.2 hv)
        obtain ⟨u, hu, huv⟩ := (hdom v).resolve_left hv
        obtain ⟨e, he⟩ := h.adj_iff.1 huv
        refine .inr ⟨_, hp.2 (rfl : p e = _), (adj_old_new.2 ?_).symm⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inr ⟨rfl, by simp [p, hu, hv]⟩, .inl ⟨rfl, by simp [p, hu, hv]⟩]
      · have : a e ∈ S ∧ s = 0 ∨ b e ∈ S ∧ s = 2 ∨ p e = s ∨
            (p e).val + 1 = s ∨ s.val + 1 = p e := by
          by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;> fin_cases s <;> simp [p, ha, hb]
        rcases this with ⟨ha, hs⟩ | ⟨hb, hs⟩ | hs | hs
        · exact .inr ⟨_, Finset.inl_mem_disjSum.2 ha, adj_old_new.2 (.inl ⟨rfl, hs⟩)⟩
        · exact .inr ⟨_, Finset.inl_mem_disjSum.2 hb, adj_old_new.2 (.inr ⟨rfl, hs⟩)⟩
        · exact .inl (hp.2 hs)
        · exact .inr ⟨_, hp.2 rfl, adj_new_new.2 ⟨rfl, hs⟩⟩
    · have hS : ∀ v ∈ S, ∀ e, ¬ (subdivision a b).Adj (.inl v) (.inr (e, p e)) := by
        intro v hv e hadj
        rcases adj_old_new.1 hadj with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          simp only [p, hv, ↓reduceIte] at he <;> split_ifs at he <;> simp at he
      rintro (v | ⟨e, s⟩) hx (w | ⟨f, t⟩) hy hne hadj
      · exact not_adj_old hadj
      · obtain rfl := hp.1 hy
        exact hS v (Finset.inl_mem_disjSum.1 hx) f hadj
      · obtain rfl := hp.1 hx
        exact hS w (Finset.inl_mem_disjSum.1 hy) e hadj.symm
      · obtain rfl := hp.1 hx
        obtain rfl := hp.1 hy
        obtain ⟨rfl, -⟩ := adj_new_new.1 hadj
        exact hne rfl

end Subdivision

/-! ### The new instance -/

-- Every edge becomes a path with three new vertices, and the bound grows by the number of edges.
-- The new vertices on the `j`-th edge get the numbers `n + 3 j`, `n + 3 j + 1` and `n + 3 j + 2`.
private def subdivide (i : DominatingSetInstance) : IndependentDominatingSetInstance :=
  (i.1 + i.2.1.length * 3, i.2.1.zipIdx.flatMap fun e =>
    [(e.1.1, i.1 + 3 * e.2), (i.1 + 3 * e.2, i.1 + 3 * e.2 + 1),
      (i.1 + 3 * e.2 + 1, i.1 + 3 * e.2 + 2), (i.1 + 3 * e.2 + 2, e.1.2)],
    i.2.2 + i.2.1.length)

variable {i : DominatingSetInstance}

-- The ends of the `j`-th edge.
private def left (h : DominatingSet.WellFormed i) (j : Fin i.2.1.length) : Fin i.1 :=
  ⟨(i.2.1.get j).1, (h.2 _ (i.2.1.get_mem j)).1⟩

private def right (h : DominatingSet.WellFormed i) (j : Fin i.2.1.length) : Fin i.1 :=
  ⟨(i.2.1.get j).2, (h.2 _ (i.2.1.get_mem j)).2.1⟩

private theorem ends (h : DominatingSet.WellFormed i) : Ends (Graph i) (left h) (right h) where
  adj_iff {u v} := by
    have hne : ∀ j, left h j ≠ right h j := fun j hj =>
      (h.2 _ (i.2.1.get_mem j)).2.2.1 (congrArg Fin.val hj)
    have hget : ∀ j (u v : Fin i.1), i.2.1.get j = (u.val, v.val) ↔
        left h j = u ∧ right h j = v := by
      simp [left, right, Prod.ext_iff, Fin.ext_iff]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_iff_get,
      hget, ← exists_or, Sym2.eq_iff]
    refine and_iff_right_of_imp ?_
    rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hne j, (hne j).symm]
  inj j k hjk := by
    rcases Sym2.eq_iff.1 hjk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h.1.get_inj_iff.1 (Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂))
    · have he : ((i.2.1.get j).2, (i.2.1.get j).1) = i.2.1.get k :=
        Prod.ext (congrArg Fin.val h₂) (congrArg Fin.val h₁)
      exact absurd (he ▸ i.2.1.get_mem k) (h.2 _ (i.2.1.get_mem j)).2.2.2

-- The number of a vertex of the new graph.
private def number (i : DominatingSetInstance) :
    Fin i.1 ⊕ Fin i.2.1.length × Fin 3 ≃ Fin (subdivide i).1 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private theorem number_old (v : Fin i.1) : (number i (.inl v) : ℕ) = v := rfl

private theorem number_new (j : Fin i.2.1.length) (s : Fin 3) :
    (number i (.inr (j, s)) : ℕ) = i.1 + 3 * j + s := by
  change i.1 + (s + 3 * j : ℕ) = _
  omega

-- The `k`-th edge of the path that replaces the `j`-th edge, for `p = (j, k)`.
private def part (h : DominatingSet.WellFormed i) (p : Fin i.2.1.length × Fin 4) : ℕ × ℕ :=
  (number i (stop (left h) (right h) p.1 p.2.castSucc),
    number i (stop (left h) (right h) p.1 p.2.succ))

private theorem subdivide_edges (h : DominatingSet.WellFormed i) :
    (subdivide i).2.1 = (List.product (List.finRange _) (List.finRange 4)).map (part h) := by
  have : i.2.1.zipIdx = (List.finRange i.2.1.length).map fun j => (i.2.1.get j, j.val) := by
    apply List.ext_getElem <;> simp
  rw [subdivide, this, List.flatMap_map, List.product, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun j => ?_)
  simp [List.finRange_succ, part, stop, number_old, number_new, left, right]

private theorem wellFormed_edges (h : DominatingSet.WellFormed i) :
    DominatingSet.WellFormed (subdivide i) := by
  rw [DominatingSet.WellFormed, subdivide_edges h]
  refine ⟨((List.nodup_finRange _).product (List.nodup_finRange _)).map ?_, fun e he => ?_⟩
  · rintro ⟨j, k⟩ ⟨l, m⟩ hjl
    simp only [part, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at hjl
    fin_cases k <;> fin_cases m <;> simp_all [stop]
  · obtain ⟨⟨j, k⟩, -, rfl⟩ := List.mem_map.1 he
    refine ⟨Fin.isLt _, Fin.isLt _, fun hne => ?_, fun hr => ?_⟩
    · simp only [part, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at hne
      fin_cases k <;> simp [stop] at hne
    · obtain ⟨⟨l, m⟩, -, hr⟩ := List.mem_map.1 hr
      simp only [part, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at hr
      fin_cases k <;> fin_cases m <;> simp_all [stop]

private def iso (h : DominatingSet.WellFormed i) :
    subdivision (left h) (right h) ≃g Graph (subdivide i) where
  toEquiv := number i
  map_rel_iff' {x y} := by
    have key : ∀ x y, ((number i x : ℕ), (number i y : ℕ)) ∈ (subdivide i).2.1 ↔ ∃ j, ∃ k : Fin 4,
        x = stop (left h) (right h) j k.castSucc ∧ y = stop (left h) (right h) j k.succ := by
      simp [subdivide_edges h, part, Fin.val_inj, eq_comm]
    exact and_congr (number i).injective.ne_iff (or_congr (key x y) (key y x))

private theorem wellFormed_subdivide
    (h : DominatingSetPlanarBipartiteSubcubicGirthNine.WellFormed i) :
    WellFormed (subdivide i) := by
  obtain ⟨h, hK, hKn, hp, -, hd, -⟩ := h
  refine ⟨wellFormed_edges h, ?_, ?_, ?_, ?_, fun v => ?_, ?_⟩
  · exact Nat.add_pos_left hK _
  · dsimp only [subdivide]
    omega
  · exact FiveColor.planar_of_injective_hom (isPlanar_subdivision (ends h) hp) (iso h).symm.toHom
      (iso h).symm.injective
  · exact (isBipartite_subdivision _ _).of_hom (iso h).symm.toHom
  · classical
    obtain ⟨x, rfl⟩ := (iso h).surjective v
    rw [(iso h).degree_eq]
    exact degree_subdivision_le (ends h) hd x
  · exact (nine_le_egirth_subdivision (ends h)).trans_eq (iso h).egirth_eq

private theorem feasible_subdivide_iff (h : DominatingSet.WellFormed i) :
    IndependentDominatingSetFeasible (subdivide i) ↔ DominatingSetFeasible i := by
  rw [DominatingSetFeasible, ← feasible_subdivision_iff (ends h), Fintype.card_fin]
  refine ((iso h).toEquiv.finsetCongr.exists_congr fun T => ?_).symm
  have hs := (iso h).surjective
  have hT : ∀ x, iso h x ∈ (iso h).toEquiv.finsetCongr T ↔ x ∈ T := fun x => Finset.mem_map' _
  refine and_congr (iff_of_eq (congrArg (· ≤ _) (Finset.card_map _).symm)) (and_congr ?_ ?_)
  · exact (hs.forall.trans (forall_congr' fun x => or_congr (hT x) (hs.exists.trans
      (exists_congr fun y => and_congr (hT y) (iso h).map_adj_iff)))).symm
  · exact (hs.forall.trans (forall_congr' fun x => imp_congr (hT x) (hs.forall.trans
      (forall_congr' fun y => imp_congr (hT y) (imp_congr (iso h).injective.ne_iff
        (not_congr (iso h).map_adj_iff)))))).symm

/-! ### The reduction -/

private theorem raw_subdivide : PolyRaw subdivide := by
  unfold subdivide
  fun_prop

/-- **SAT reduces to INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of girth at
least 9.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Zverovich and Zverovich (1995); ISGCI (gc_1226); Garey and
Johnson (1979), [GT2]. -/
public theorem satDec_polyManyOneRed_independentDominatingSetPlanarBipartiteSubcubicGirthNine
    :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetPlanarBipartiteSubcubicGirthNineDec := by
  obtain ⟨F, hF, hFe⟩ := raw_subdivide
  refine (DominatingSetPlanarBipartiteSubcubicGirthNine.Internal.satDec_polyManyOneRed_of_agree
    (L := fun x => independentDominatingSetPlanarBipartiteSubcubicGirthNineDec (F x))
    fun i hi => ?_).trans ⟨F, hF, fun _ => rfl⟩
  simp [independentDominatingSetPlanarBipartiteSubcubicGirthNineDec, hFe, bitDecode_bitEncode,
    wellFormed_subdivide hi, feasible_subdivide_iff hi.1]

end IndependentDominatingSetPlanarBipartiteSubcubicGirthNine
end MetaMathlibExt.Complexity.NPComplete
