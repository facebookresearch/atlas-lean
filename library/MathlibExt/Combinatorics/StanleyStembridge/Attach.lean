/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Replacement
public import MathlibExt.Combinatorics.StanleyStembridge.GraphPolynomial

/-!
# Bicolored replacement inside an ambient graph

The ambient graph contains the cliques on each of the two classes. A bicolored edge denotes
a comparison, so a *missing* edge joins its endpoints in the coloring graph. Deletion of a
comparison therefore adds one graph edge.
-/

namespace StanleyStembridge.Bicolored

open SimpleGraph

variable {V : Type*} {m n : ℕ}

/-- Add missing cross edges of a bicolored comparison graph to the fixed ambient graph `B`. -/
@[expose] public def attach (B : SimpleGraph V) (r : Fin m ↪ V) (c : Fin n ↪ V)
    (H : Finset (Fin m × Fin n)) : SimpleGraph V := B ⊔ fromRel fun x y =>
      ∃ a b, (a, b) ∉ H ∧ x = r a ∧ y = c b

private theorem attach_erase (B : SimpleGraph V) (r : Fin m ↪ V) (c : Fin n ↪ V)
    (H : Finset (Fin m × Fin n)) (p : Fin m × Fin n) :
    attach B r c (H.erase p) = attach B r c H ⊔ edge (r p.1) (c p.2) := by
  obtain ⟨a,b⟩ := p
  have he (x y : V) : (∃ i j, (i,j) ∉ H.erase (a,b) ∧ x = r i ∧ y = c j) ↔
      (x = r a ∧ y = c b) ∨ ∃ i j, (i,j) ∉ H ∧ x = r i ∧ y = c j := by
    constructor
    · rintro ⟨i,j,hn,hr,hc⟩
      by_cases hp : (i,j) = (a,b)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
        exact .inl ⟨hr,hc⟩
      · exact .inr ⟨i,j, fun h => hn (Finset.mem_erase.mpr ⟨hp,h⟩), hr,hc⟩
    · rintro (⟨hr,hc⟩ | ⟨i,j,hn,hr,hc⟩)
      · exact ⟨a,b,by simp,hr,hc⟩
      · exact ⟨i,j, fun h => hn (Finset.mem_of_mem_erase h),hr,hc⟩
  ext x y
  simp only [attach, sup_adj, fromRel_adj, he, edge_adj]
  generalize (∃ i j, (i,j) ∉ H ∧ x = r i ∧ y = c j) = P
  generalize (∃ i j, (i,j) ∉ H ∧ y = r i ∧ x = c j) = Q
  tauto

private theorem attach_modular [Fintype V] (B : SimpleGraph V) (r : Fin m ↪ V) (c : Fin n ↪ V)
    (hr : ∀ a b, a ≠ b → B.Adj (r a) (r b)) (hc : ∀ a b, a ≠ b → B.Adj (c a) (c b))
    (hd : ∀ a b, r a ≠ c b) (K : Type*) [Fintype K] :
    IsModular (fun H => poly K ℚ (attach B r c H)) := by
  intro H a ha b hb hab hs
  simp only [attach_erase]
  let G := attach B r c H
  let w (k : V → K) : MvPolynomial K ℚ := ∏ v, MvPolynomial.X (k v)
  obtain h | h := hs
  · have hn : a.2 ≠ b.2 := fun he => hab (Prod.ext h he)
    rw [h, edge_comm (r b.1) (c a.2), edge_comm (r b.1) (c b.2)]
    exact G.properColoringWeightSum_modular (.inl (hc _ _ hn)) (hd _ _).symm (hd _ _).symm w
  · have hn : a.1 ≠ b.1 := fun he => hab (Prod.ext he h)
    rw [h]
    exact G.properColoringWeightSum_modular (.inl (hr _ _ hn)) (hd _ _) (hd _ _) w

/-- A vertex permutation extending `a` and `b` on the two classes and preserving the ambient
graph transports every attached graph to the one with relabeled cross comparisons. -/
public theorem attach_relabel_adj {B : SimpleGraph V} {r : Fin m ↪ V} {c : Fin n ↪ V}
    {H : Finset (Fin m × Fin n)} (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n))
    (g : Equiv.Perm V) (hr : ∀ i, g (r i) = r (a i)) (hc : ∀ j, g (c j) = c (b j))
    (hg : ∀ x y, B.Adj x y ↔ B.Adj (g x) (g y)) {x y : V} :
    (attach B r c H).Adj x y ↔ (attach B r c (relabel a b H)).Adj (g x) (g y) := by
  have hm (i j) : (a i, b j) ∈ relabel a b H ↔ (i,j) ∈ H :=
    Finset.mem_map' (a.prodCongr b).toEmbedding (a := (i,j)) (s := H)
  have he (u v : V) : (∃ i j, (i,j) ∉ H ∧ u = r i ∧ v = c j) ↔
      ∃ i j, (i,j) ∉ relabel a b H ∧ g u = r i ∧ g v = c j := by
    constructor
    · rintro ⟨i,j,hn,rfl,rfl⟩
      exact ⟨a i, b j, mt (hm i j).mp hn, hr i, hc j⟩
    · rintro ⟨i,j,hn,hu,hv⟩
      refine ⟨a.symm i, b.symm j, fun h => hn (by simpa using (hm _ _).mpr h), ?_, ?_⟩
      · apply g.injective; simpa [hr] using hu
      · apply g.injective; simpa [hc] using hv
  simp only [attach, sup_adj, fromRel_adj, ← hg, ← he, ne_eq, g.injective.eq_iff]

/-- For `m ≤ n`, the polynomial of the attached graph is the matching-probability average over
complete-row attachments when the two classes are disjoint cliques and all separate relabelings
extend to automorphisms of the ambient graph. -/
public theorem attach_replacement [Fintype V] (K : Type*) [Fintype K] (h : m ≤ n)
    (B : SimpleGraph V) (r : Fin m ↪ V) (c : Fin n ↪ V) (H : Finset (Fin m × Fin n))
    (hr : ∀ a b, a ≠ b → B.Adj (r a) (r b)) (hc : ∀ a b, a ≠ b → B.Adj (c a) (c b))
    (hd : ∀ a b, r a ≠ c b)
    (hs : ∀ (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)), ∃ g : Equiv.Perm V,
      (∀ i, g (r i) = r (a i)) ∧ (∀ j, g (c j) = c (b j)) ∧
      (∀ x y, B.Adj x y ↔ B.Adj (g x) (g y))) :
    poly K ℚ (attach B r c H) = ∑ k : Fin (m + 1), matchingProbability H k •
      poly K ℚ (attach B r c (firstRows k ×ˢ Finset.univ)) := by
  apply convex_replacement h _ (attach_modular B r c hr hc hd K) _ H
  intro a b G
  obtain ⟨g, h₁, h₂, h₃⟩ := hs a b
  exact (poly_eq_of_relabel K ℚ g (fun _ _ => attach_relabel_adj (H := G) a b g h₁ h₂ h₃)).symm

end StanleyStembridge.Bicolored
