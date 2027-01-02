/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Bicolored
import Mathlib.Logic.Equiv.Fintype

/-!
# Relabeling bicolored graphs

The matching probabilities are unchanged by independent permutations of the two vertex
classes. Two partial matchings are related by such permutations exactly when they have the
same size.
-/

namespace StanleyStembridge.Bicolored

variable {m n : ℕ}

/-- Relabel the two vertex classes by permutations `r` and `s`. -/
@[expose] public def relabel (r : Equiv.Perm (Fin m)) (s : Equiv.Perm (Fin n))
    (G : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) := G.map (r.prodCongr s).toEmbedding

private theorem filter_equiv_card {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i ↔ q (e i)) : (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_equiv e (fun i => by simpa using h i)

private theorem hits_relabel (r : Equiv.Perm (Fin m)) (s : Equiv.Perm (Fin n))
    (G : Finset (Fin m × Fin n)) (M : Fin m ↪ Fin n) :
    hits (relabel r s G) (r.embeddingCongr s M) = hits G M := by
  apply Eq.symm
  apply filter_equiv_card r
  intro i
  change (i, M i) ∈ G ↔ (_, _) ∈ G.map (r.prodCongr s).toEmbedding
  have he : (r.embeddingCongr s M) (r i) = s (M i) := by simp [Equiv.embeddingCongr]
  rw [he]
  exact (Finset.mem_map' (r.prodCongr s).toEmbedding).symm

/-- The uniform maximum-matching hit probabilities are invariant under separate relabelings
of the two vertex classes. -/
public theorem matchingProbability_relabel (r : Equiv.Perm (Fin m)) (s : Equiv.Perm (Fin n))
    (G : Finset (Fin m × Fin n)) (k : ℕ) : matchingProbability (relabel r s G) k =
      matchingProbability G k := by
  unfold matchingProbability
  congr 2
  exact (filter_equiv_card (r.embeddingCongr s) _ _ fun M => by rw [hits_relabel]).symm

/-- Same-size partial matchings of a fixed complete bipartite graph differ only by separate
permutations of the two vertex classes. -/
public theorem exists_relabel_of_matching_card_eq {G H : Finset (Fin m × Fin n)}
    (hG₁ : Set.InjOn Prod.fst (G : Set (Fin m × Fin n)))
    (hG₂ : Set.InjOn Prod.snd (G : Set (Fin m × Fin n)))
    (hH₁ : Set.InjOn Prod.fst (H : Set (Fin m × Fin n)))
    (hH₂ : Set.InjOn Prod.snd (H : Set (Fin m × Fin n)))
    (hcard : G.card = H.card) : ∃ r s, relabel r s G = H := by
  let e := G.equivOfCardEq hcard
  have hinj {α : Type} (S : Finset (Fin m × Fin n)) (f : Fin m × Fin n → α)
      (hf : Set.InjOn f (S : Set _)) : Function.Injective (fun x : S => f x.val) :=
    fun x y h => Subtype.ext (hf x.property y.property h)
  obtain ⟨r, hr⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj G Prod.fst hG₁)
    ((hinj H Prod.fst hH₁).comp e.injective)
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj G Prod.snd hG₂)
    ((hinj H Prod.snd hH₂).comp e.injective)
  refine ⟨r, s, Finset.eq_of_subset_of_card_le ?_ (by simp [relabel, hcard])⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
  let x : G := ⟨q, hq⟩
  have he : (r.prodCongr s) q = (e x).val := Prod.ext (hr x) (hs x)
  exact he ▸ (e x).property

end StanleyStembridge.Bicolored
