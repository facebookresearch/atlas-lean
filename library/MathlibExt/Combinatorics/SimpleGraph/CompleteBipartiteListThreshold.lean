/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Asymmetric list sizes at the complete bipartite boundary

When the list size on the left equals the number of right vertices, a right coloring can block a
left list only by using distinct colors and exhausting that list. If no right coloring extends,
all choices are injective, and different right choices block different left vertices. Conversely,
disjoint right lists and one left list per transversal give an obstruction.
-/

namespace SimpleGraph

open Finset Function

/-- **List colorability with prescribed list sizes.** A graph is list colorable for the vertex
sizes $b(v)$ when every assignment of lists of at least those sizes admits a proper coloring
from the lists.

Source: N. Alon, S. Cambie and R. J. Kang, *Asymmetric list sizes in bipartite graphs*,
[§1, p. 2, before Problem 3](https://arxiv.org/pdf/2004.07457v2#page=2), for sizes constant on
each side of a bipartite graph. Here the size may depend on the vertex; larger lists are allowed
since they can be thinned to the prescribed size. -/
@[expose] public def IsListColorableWith {V : Type*} (G : SimpleGraph V) (b : V → ℕ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (L : V → Finset C), (∀ v, b v ≤ (L v).card) →
    ∃ c : G.Coloring C, ∀ v, c v ∈ L v

private lemma extend_right {A B C : Type*} [Fintype B] [DecidableEq C] (L : A ⊕ B → Finset C)
    (f : B → C) (hf : ∀ j, f j ∈ L (.inr j)) (ok : ∀ i, ¬L (.inl i) ⊆ univ.image f) :
    ∃ c : (completeBipartiteGraph A B).Coloring C, ∀ v, c v ∈ L v := by
  classical
  choose l hl hmiss using fun i => Finset.not_subset.mp (ok i)
  have neq (i) (j) : l i ≠ f j := fun h => hmiss i (h ▸ mem_image_of_mem _ (mem_univ j))
  let c := Coloring.mk (G := completeBipartiteGraph A B) (Sum.elim l f) (by
    intro x y h; cases x <;> cases y <;> simp_all [completeBipartiteGraph_adj, ne_comm])
  exact ⟨c, fun v => by cases v with | inl i => exact hl i | inr j => exact hf j⟩

private lemma below_product {A B C : Type*} [Fintype A] [Fintype B]
    (L : A ⊕ B → Finset C) (hL : ∀ i, Fintype.card B ≤ (L (.inl i)).card)
    (small : Fintype.card A < ∏ j, (L (.inr j)).card) :
    ∃ c : (completeBipartiteGraph A B).Coloring C, ∀ v, c v ∈ L v := by
  classical
  let F := (j : B) → ↥(L (.inr j))
  let pick (f : F) (j : B) := (f j).val
  let used (f : F) := univ.image (pick f)
  by_contra no
  have blocked (f : F) : ∃ i : A, L (.inl i) ⊆ used f := by
    by_contra! h; exact no (extend_right L (pick f) (fun j => (f j).property) h)
  choose block hblock using blocked
  have size (f : F) : (used f).card ≤ Fintype.card B := (card_image_le).trans_eq card_univ
  have eq (f : F) : L (.inl (block f)) = used f :=
    eq_of_subset_of_card_le (hblock f) ((size f).trans (hL _))
  have distinct (f : F) : Injective (pick f) := by
    rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, card_univ]
    exact (size f).antisymm ((hL _).trans (card_le_card (hblock f)))
  have inj : Injective block := by
    intro f g hfg; funext j; apply Subtype.ext
    have same : used f = used g := by rw [← eq, ← eq, hfg]
    have mem : pick g j ∈ used f := same ▸ mem_image_of_mem _ (mem_univ j)
    obtain ⟨k, _, hk⟩ := mem_image.mp mem
    by_cases h : k = j
    · subst k; exact hk
    let u : F := Function.update f j (g j)
    have clash : pick u k = pick u j := by simpa [pick, u, h] using hk
    exact (h (distinct u clash)).elim
  have count := Fintype.card_le_of_injective block inj
  simp only [F, Fintype.card_pi, Fintype.card_coe] at count
  exact small.not_ge count

private lemma obstruction {n k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) (hn : ∏ i, d i ≤ n) :
    ¬(completeBipartiteGraph (Fin n) (Fin k)).IsListColorableWith (Sum.elim (fun _ => k) d) := by
  classical
  let F := (i : Fin k) → Fin (d i)
  let : Nonempty F := ⟨fun i => ⟨0, hd i⟩⟩
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := F) (β := Fin n) (by simpa [F] using hn)
  let T := Σ i, Fin (d i)
  let R (i : Fin k) : Finset T := univ.map ⟨Sigma.mk i, sigma_mk_injective⟩
  let A (j : Fin n) : Finset T := univ.image fun i => Sigma.mk i (invFun e j i)
  let L : Fin n ⊕ Fin k → Finset T := Sum.elim A R
  have hl : ∀ v, Sum.elim (fun _ : Fin n => k) d v ≤ (L v).card := by
    rintro (j | i)
    · change k ≤ (A j).card
      dsimp only [A]
      rw [card_image_of_injective _ (fun i i' h => congrArg Sigma.fst h), card_univ,
        Fintype.card_fin]
    · simp [L, R]
  intro chooseLists
  obtain ⟨c, hc⟩ := chooseLists T L hl
  have right (i : Fin k) : ∃ x : Fin (d i), Sigma.mk i x = c (.inr i) := by
    simpa [L, R] using hc (.inr i)
  choose f hf using right
  have left := hc (.inl (e f))
  change c (.inl (e f)) ∈ A (e f) at left
  obtain ⟨i, _, hi⟩ := mem_image.mp left
  rw [leftInverse_invFun e.injective f] at hi
  exact (c.valid (v := .inl (e f)) (w := .inr i) (by simp)) (hi.symm.trans (hf i))

/-- **Product threshold for asymmetric lists on a complete bipartite graph.**
Every assignment of finite lists to $K_{n,k}$, with at least $k$ colors at each left vertex and at
least $d_i>0$ at right vertex $i$, admits a proper coloring if and only if $n<\prod_i d_i$.
At or above the threshold, there exists a bad assignment even with lists of exactly the prescribed
sizes.

Source: N. Alon, S. Cambie and R. J. Kang, *Asymmetric list sizes in bipartite graphs*,
[Proposition 5 and the following sharpness remark, p. 3](https://arxiv.org/pdf/2004.07457v2#page=3),
for equal right list sizes $d_i=\delta$ with $k,\delta\ge2$. The vertex-dependent product form
is the corresponding extension of the transversal argument. -/
public theorem completeBipartite_listColorableWith_iff {n k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) :
    (completeBipartiteGraph (Fin n) (Fin k)).IsListColorableWith (Sum.elim (fun _ => k) d) ↔
      n < ∏ i, d i := by
  constructor
  · intro h; exact lt_of_not_ge fun hn => obstruction d hd hn h
  · intro hn C _ L hL
    apply below_product L (fun i => by simpa using hL (.inl i))
    exact (Fintype.card_fin n).trans_lt (hn.trans_le (prod_le_prod fun i _ => hL (.inr i)))

/-- **Sharp boundary for asymmetric bipartite choosability.**
Every assignment of finite lists to $K_{n,k}$, with at least $k$ colors at each left vertex and at
least $\delta\ge1$ at each right vertex, admits a proper coloring if and only if $n<\delta^k$.
At or above the threshold, there exists a bad assignment even with lists of exactly the prescribed
sizes.

Source: N. Alon, S. Cambie and R. J. Kang, *Asymmetric list sizes in bipartite graphs*,
[Proposition 5 and the sharpness remark, p. 3](https://arxiv.org/pdf/2004.07457v2#page=3),
for $k,\delta\ge2$; the same formula holds here for positive $\delta$. -/
public theorem completeBipartite_asymmetricListColorable_iff {n k δ : ℕ} (hδ : 0 < δ) :
    (completeBipartiteGraph (Fin n) (Fin k)).IsListColorableWith
      (Sum.elim (fun _ => k) (fun _ => δ)) ↔ n < δ ^ k := by
  simpa using completeBipartite_listColorableWith_iff (n := n) (k := k) (fun _ => δ) (fun _ => hδ)

/-- **Fewer right vertices than left list entries.** If the right side of a complete bipartite
graph has fewer than $k$ vertices, left lists of size at least $k$ and nonempty right lists
always permit a proper list coloring, regardless of the size of the left side.

Source: N. Alon, S. Cambie and R. J. Kang, *Asymmetric list sizes in bipartite graphs*,
[§7, first paragraph, p. 13](https://arxiv.org/pdf/2004.07457v2#page=13), for left list size
strictly greater than the left maximum degree. -/
public theorem completeBipartite_listColorableWith_of_lt {n b k : ℕ} (hb : b < k)
    (d : Fin b → ℕ) (hd : ∀ j, 0 < d j) :
    (completeBipartiteGraph (Fin n) (Fin b)).IsListColorableWith (Sum.elim (fun _ => k) d) := by
  intro C _ L hL
  classical
  have hR (j : Fin b) : (L (.inr j)).Nonempty := card_pos.mp ((hd j).trans_le (hL (.inr j)))
  let f (j) := (hR j).choose
  refine extend_right L f (fun j => (hR j).choose_spec) fun i h => ?_
  have sz : (univ.image f).card ≤ b := card_image_le.trans (by simp)
  exact hb.not_ge ((hL (.inl i)).trans ((card_le_card h).trans sz))

end SimpleGraph
