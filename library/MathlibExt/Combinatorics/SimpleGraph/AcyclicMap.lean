/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclicity under injective relabelling

An injective map of vertex types sends an acyclic simple graph to an acyclic image graph.
Mathlib's `SimpleGraph.IsAcyclic.of_map` is the converse.
-/

namespace SimpleGraph

/-- **Acyclicity is preserved by injective relabelling.** Let $G$ be an acyclic simple graph on
$V$ and let $f : V \hookrightarrow V'$ be injective. Then the image graph $f(G)$ on $V'$, whose
edges are the pairs $\{f(a), f(b)\}$ for the edges $\{a, b\}$ of $G$, is acyclic.

Mathlib's `SimpleGraph.IsAcyclic.of_map` proves the converse.

Source: derived here. -/
public theorem IsAcyclic.map {V V' : Type*} {G : SimpleGraph V} (hac : G.IsAcyclic) (f : V ↪ V') :
    (SimpleGraph.map f G).IsAcyclic := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hbot : SimpleGraph.map f G = ⊥ := by
      ext x y; rw [SimpleGraph.map_adj]; simp only [bot_adj, iff_false]
      rintro ⟨a, _, _, _, _⟩; exact isEmptyElim a
    rw [hbot]; exact isAcyclic_bot
  obtain ⟨g, hg⟩ : ∃ g : V' → V, ∀ a, g (f a) = a :=
    ⟨Function.invFun f, Function.leftInverse_invFun f.injective⟩
  set gHom : (SimpleGraph.map f G) →g G :=
    ⟨g, by intro x y hxy; rw [SimpleGraph.map_adj] at hxy
           obtain ⟨a, b, hab, rfl, rfl⟩ := hxy; rw [hg, hg]; exact hab⟩ with hgHom
  have hgHom_apply : ∀ w, gHom w = g w := fun _ => rfl
  intro u c hc
  have hlen : 0 < c.length := by have := hc.three_le_length; omega
  have hsupp_mem : ∀ w ∈ c.support, ∃ a, f a = w := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hw
    obtain ⟨i, hi, hil⟩ := hw
    rcases Nat.lt_or_ge i c.length with hlt | hge
    · have hadj := c.adj_getVert_succ hlt
      rw [SimpleGraph.map_adj] at hadj; obtain ⟨a, b, hab, h1, h2⟩ := hadj
      exact ⟨a, h1.trans hi⟩
    · have hieq : i = c.length := le_antisymm hil hge
      have hadj := c.adj_getVert_succ (i := c.length - 1) (by omega)
      rw [SimpleGraph.map_adj] at hadj; obtain ⟨a, b, hab, h1, h2⟩ := hadj
      refine ⟨b, ?_⟩; rw [h2, ← hi, hieq]; congr 1; omega
  have hginj : ∀ x ∈ c.support, ∀ y ∈ c.support, g x = g y → x = y := by
    intro x hx y hy hxy
    obtain ⟨ax, rfl⟩ := hsupp_mem x hx
    obtain ⟨ay, rfl⟩ := hsupp_mem y hy
    rw [hg, hg] at hxy; rw [hxy]
  refine hac (c.map gHom) ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_map]
    refine List.Nodup.map_on ?_ hc.edges_nodup
    intro e1 he1 e2 he2 heq
    induction e1 with
    | _ p q =>
      induction e2 with
      | _ r s =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hp := c.fst_mem_support_of_mem_edges he1
        have hq := c.snd_mem_support_of_mem_edges he1
        have hr := c.fst_mem_support_of_mem_edges he2
        have hs := c.snd_mem_support_of_mem_edges he2
        rw [Sym2.eq_iff]
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hginj p hp r hr h1, hginj q hq s hs h2⟩
        · exact Or.inr ⟨hginj p hp s hs h1, hginj q hq r hr h2⟩
  · intro hnil
    have hl := SimpleGraph.Walk.length_map gHom c
    rw [hnil] at hl; simp only [SimpleGraph.Walk.length_nil] at hl; omega
  · rw [SimpleGraph.Walk.support_map]
    have htail : (List.map (⇑gHom) c.support).tail = List.map (⇑gHom) c.support.tail := by
      cases c.support <;> simp
    rw [htail]
    refine List.Nodup.map_on ?_ hc.support_nodup
    intro x hx y hy
    simp only [hgHom_apply]
    exact fun h => hginj x (List.mem_of_mem_tail hx) y (List.mem_of_mem_tail hy) h

end SimpleGraph
