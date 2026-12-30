/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Layout

/-!
# Excluding claws, diamonds, and four-cliques

Edges incident at a common vertex belong to at most two components, one per
layer. A triangle lies in just one component: a wire has no edge between ports
and its private vertices have at most one neighbor among the ports.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open GraphColoring (Graph)
open SimpleGraph

variable {n m : ℕ} {e : Input}

private def Here (n m : ℕ) (e : Input) (b : Box) (x y : ℕ) : Prop :=
  b ∈ boxes n m ∧ ∃ i j, b.kind.Next i j ∧ x = label n m e b i ∧ y = label n m e b j

variable {a b c : Box} {x y z t : ℕ}

private theorem Here.symm (h : Here n m e b x y) : Here n m e b y x := by
  obtain ⟨hb, i, j, h, rfl, rfl⟩ := h
  exact ⟨hb, j, i, Or.symm h, rfl, rfl⟩

private theorem locate {u v : Fin (graph n m e).1} (h : (Graph (graph n m e)).Adj u v) :
    ∃ b, Here n m e b u.val v.val := by
  rcases h.2 with huv | hvu
  · obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp huv
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h
    exact ⟨b, hb, p.1, p.2, Or.inl hp, congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
  · obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp hvu
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h
    exact ⟨b, hb, p.2, p.1, Or.inr hp, congrArg Prod.snd heq.symm, congrArg Prod.fst heq.symm⟩

private theorem Here.adj {u v : Fin (graph n m e).1} (h : Here n m e b u.val v.val)
    (hne : u ≠ v) : (Graph (graph n m e)).Adj u v := by
  obtain ⟨hb, i, j, h, hi, hj⟩ := h
  refine ⟨hne, ?_⟩
  dsimp only
  rw [hi, hj]
  rcases h with h | h
  · exact Or.inl (List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨(i, j), h, rfl⟩⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨(j, i), h, rfl⟩⟩)

private theorem same (he : Bounded n m e) (h : Here n m e a x y) (g : Here n m e b x z)
    (hw : a.kind.wire = b.kind.wire) : a = b := by
  obtain ⟨ha, i, j, p, hi, -⟩ := h
  obtain ⟨hb, u, v, q, hu, -⟩ := g
  have f := collision he ha hb (a.kind.bounds p).1 (b.kind.bounds q).1 (hi.symm.trans hu)
  exact (f.resolve_right fun r => r.1 hw).1

private theorem with_center (he : Bounded n m e) (h : Here n m e b x y)
    {i : ℕ} (hi : x = label n m e b i) (lt : i < 40) :
    ∃ j, b.kind.Next i j ∧ y = label n m e b j := by
  obtain ⟨hb, u, j, p, hu, hj⟩ := h
  obtain rfl := label_inj he hb lt (b.kind.bounds p).1 (hi.symm.trans hu)
  exact ⟨j, p, hj⟩

private theorem crowd (he : Bounded n m e) (h : Here n m e a x y) (g : Here n m e b x z)
    (l : Here n m e c x t) (hne : y ≠ z) (hno : ¬ Here n m e a y z)
    (hw : a.kind.wire = b.kind.wire) : a = b ∧ a = c := by
  obtain rfl := same he h g hw
  refine ⟨rfl, ?_⟩
  obtain ⟨ha, i, j, p, hi, rfl⟩ := h
  obtain ⟨k, q, rfl⟩ := with_center he g hi (a.kind.bounds p).1
  obtain ⟨hc, u, v, r, hu, -⟩ := l
  rcases collision he ha hc (a.kind.bounds p).1 (c.kind.bounds r).1 (hi.symm.trans hu) with
    h | h
  · exact h.1
  · exact (hno ⟨ha, j, k, a.kind.dense p q h.2.1 (fun h => hne (congrArg _ h)), rfl, rfl⟩).elim

private theorem no_claw (he : Bounded n m e) :
    ¬ (starGraph (0 : Fin 4)).IsIndContained (Graph (graph n m e)) := by
  rintro ⟨f⟩
  have north (i : Fin 4) (hi : 0 ≠ i) :=
    locate (n := n) (m := m) (e := e) (f.map_adj_iff.mpr (starGraph_adj.mpr ⟨hi, .inl rfl⟩))
  obtain ⟨a, h⟩ := north 1 (by decide)
  obtain ⟨b, g⟩ := north 2 (by decide)
  obtain ⟨c, l⟩ := north 3 (by decide)
  have ne {i j : Fin 4} (hij : i ≠ j) : (f i).val ≠ (f j).val :=
    fun h => f.injective.ne hij (Fin.ext h)
  have no {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (d : Box) :
      ¬ Here n m e d (f i).val (f j).val := by
    intro hh
    exact (starGraph_adj.mp (f.map_adj_iff.mp (hh.adj (f.injective.ne hij)))).2.elim hi hj
  have ab : a = b ∧ a = c := by
    by_cases hab : a.kind.wire = b.kind.wire
    · exact crowd he h g l (ne (by decide)) (no (by decide) (by decide) (by decide) a) hab
    by_cases hac : a.kind.wire = c.kind.wire
    · exact (crowd he h l g (ne (by decide)) (no (by decide) (by decide) (by decide) a) hac).symm
    have hbc : b.kind.wire = c.kind.wire :=
      (show ∀ p q r : Bool, p ≠ q → p ≠ r → q = r by decide) _ _ _ hab hac
    obtain ⟨p, q⟩ := crowd he g l h (ne (by decide)) (no (by decide) (by decide) (by decide) b) hbc
    exact ⟨q.symm, q.symm.trans p⟩
  obtain ⟨rfl, rfl⟩ := ab
  obtain ⟨ha, i, j, p, hi, hj⟩ := h
  obtain ⟨k, q, hk⟩ := with_center he g hi (a.kind.bounds p).1
  obtain ⟨u, r, hu⟩ := with_center he l hi (a.kind.bounds p).1
  have lt (s t : Fin 4) (hst : s ≠ t) (v w : ℕ) (hv : (f s).val = label n m e a v)
      (hw : (f t).val = label n m e a w) : v ≠ w := by
    rintro rfl
    exact ne hst (hv.trans hw.symm)
  rcases a.kind.claw p q r (lt 1 2 (by decide) j k hj hk) (lt 1 3 (by decide) j u hj hu)
      (lt 2 3 (by decide) k u hk hu) with pq | pr | qr
  · exact no (i := 1) (j := 2) (by decide) (by decide) (by decide) a ⟨ha, j, k, pq, hj, hk⟩
  · exact no (i := 1) (j := 3) (by decide) (by decide) (by decide) a ⟨ha, j, u, pr, hj, hu⟩
  · exact no (i := 2) (j := 3) (by decide) (by decide) (by decide) a ⟨ha, k, u, qr, hk, hu⟩

private theorem triangle (he : Bounded n m e) (h : Here n m e a x y) (g : Here n m e a x z)
    (l : Here n m e b y z) (hne : y ≠ z) : a = b := by
  obtain ⟨ha, i, j, p, hi, rfl⟩ := h
  obtain ⟨k, q, rfl⟩ := with_center he g hi (a.kind.bounds p).1
  obtain ⟨hb, u, v, r, hu, hv⟩ := l
  rcases collision he ha hb (a.kind.bounds p).2.1 (b.kind.bounds r).1 hu with hab | hp
  · exact hab.1
  rcases collision he ha hb (a.kind.bounds q).2.1 (b.kind.bounds r).2.1 hv with hab | hq
  · exact hab.1
  by_cases hw : a.kind.wire = true
  · have h₁ := hp.2.1
    have h₂ := hq.2.1
    rw [wire_ports hw] at h₁ h₂
    exact (hne (congrArg _ (a.kind.separated hw p q h₁ h₂))).elim
  · have hw' : b.kind.wire = true := by grind
    have h₁ := hp.2.2
    have h₂ := hq.2.2
    rw [wire_ports hw'] at h₁ h₂
    have := (b.kind.bounds r).2.2 hw'
    omega

private theorem monochrome (he : Bounded n m e) (h : Here n m e a x y)
    (g : Here n m e b x z) (l : Here n m e c y z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a = b ∧ a = c := by
  by_cases hab : a.kind.wire = b.kind.wire
  · obtain rfl := same he h g hab
    exact ⟨rfl, triangle he h g l hyz⟩
  by_cases hac : a.kind.wire = c.kind.wire
  · obtain rfl := same he h.symm l hac
    exact ⟨triangle he h.symm l g hxz, rfl⟩
  have hbc : b.kind.wire = c.kind.wire :=
      (show ∀ p q r : Bool, p ≠ q → p ≠ r → q = r by decide) _ _ _ hab hac
  obtain rfl := same he g.symm l.symm hbc
  have p := triangle he g.symm l.symm h hxy
  exact ⟨p.symm, p.symm⟩

private theorem unique_common (he : Bounded n m e) {x y z t : Fin (graph n m e).1}
    (hxy : (Graph (graph n m e)).Adj x y)
    (hxz : (Graph (graph n m e)).Adj x z) (hxt : (Graph (graph n m e)).Adj x t)
    (hyz : (Graph (graph n m e)).Adj y z) (hyt : (Graph (graph n m e)).Adj y t) :
    z = t := by
  obtain ⟨a, h⟩ := locate hxy
  obtain ⟨b, g⟩ := locate hxz
  obtain ⟨c, l⟩ := locate hyz
  obtain ⟨d, u⟩ := locate hxt
  obtain ⟨f, v⟩ := locate hyt
  have ne {s r : Fin (graph n m e).1} (hsr : s ≠ r) : s.val ≠ r.val :=
    fun eq => hsr (Fin.ext eq)
  obtain ⟨rfl, rfl⟩ := monochrome he h g l (ne hxy.ne) (ne hxz.ne) (ne hyz.ne)
  obtain ⟨rfl, rfl⟩ := monochrome he h u v (ne hxy.ne) (ne hxt.ne) (ne hyt.ne)
  obtain ⟨ha, i, j, p, hi, hj⟩ := h
  obtain ⟨k, q, hk⟩ := with_center he g hi (a.kind.bounds p).1
  obtain ⟨r, w, hr⟩ := with_center he u hi (a.kind.bounds p).1
  obtain ⟨k', q', hk'⟩ := with_center he l hj (a.kind.bounds p).2.1
  obtain ⟨r', w', hr'⟩ := with_center he v hj (a.kind.bounds p).2.1
  obtain rfl := label_inj he ha (a.kind.bounds q).2.1 (a.kind.bounds q').2.1 (hk.symm.trans hk')
  obtain rfl := label_inj he ha (a.kind.bounds w).2.1 (a.kind.bounds w').2.1 (hr.symm.trans hr')
  obtain rfl := a.kind.unique p q w q' w'
  exact Fin.ext (hk.trans hr.symm)

/-- For bounded input, the output is a well-formed graph coloring instance with three colors, no
four-clique, and no induced claw or diamond. -/
public theorem wellFormed (he : Bounded n m e) : WellFormed (graph n m e) := by
  refine ⟨graph_good he, rfl, ?_, no_claw he, ?_⟩
  · by_contra h
    obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp h
    apply f.injective.ne (show (0 : Fin 4) ≠ 1 by decide)
    apply unique_common he (x := f.toHom 2) (y := f.toHom 3)
    all_goals apply f.toHom.map_adj; decide
  · rintro ⟨f⟩
    apply f.injective.ne (show (0 : Fin 4) ≠ 1 by decide)
    apply unique_common he (x := f 2) (y := f 3)
    all_goals
      apply f.map_adj_iff.mpr
      simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      decide

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
