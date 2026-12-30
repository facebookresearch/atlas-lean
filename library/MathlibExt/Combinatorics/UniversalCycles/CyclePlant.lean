/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Plant

/-!
# A finite-host absorber for a specified terminal leftover
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem relabel {V W : Type*} [DecidableEq V] [DecidableEq W] (H : Finset (Finset V))
    (e : V ↪ W) (k : ℕ) (hc : 2 * k ∣ H.card) (hd : ∀ v, k ∣ (H.filter (v ∈ ·)).card) :
    let K := H.image (Finset.image e)
    2 * k ∣ K.card ∧ ∀ v, k ∣ (K.filter (v ∈ ·)).card := by
  classical
  constructor
  · simpa only [Finset.card_image_of_injective _ (Finset.image_injective e.injective)] using hc
  · intro v
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]
    by_cases h : ∃ x, e x = v
    · obtain ⟨x, rfl⟩ := h
      have iff' (s : Finset V) : e x ∈ s.image e ↔ x ∈ s := by
        constructor
        · intro hv
          obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hv
          exact e.injective he ▸ hy
        · exact Finset.mem_image_of_mem _
      simpa only [iff'] using hd x
    · have he : (H.filter fun s ↦ v ∈ s.image e) = ∅ := Finset.filter_eq_empty_iff.mpr
        fun s _ hv ↦ by obtain ⟨x, _, he⟩ := Finset.mem_image.mp hv; exact h ⟨x, he⟩
      rw [he, Finset.card_empty]; exact Nat.dvd_zero _

/-- **Planting an exclusive double-cycle absorber.** Let $H$ be a family of $k$-sets on
$m$ root positions, $k\ge2$, with $2k\mid |H|$ and every degree divisible by $k$. There
is a constant $h$ such that for any injection of the $m$ roots into a nonempty finite host,
the following holds. Take a pool $U$ disjoint from the roots, of size at least $h+bh$, in
which every family $S$ of at most $h$ sets of size $k-1$ has at least $|U|-b|S|$ common
host extensions. Then there is an auxiliary family of at most $h$ host edges, supported on
roots and pool, each meeting the pool. Both this family and its union with the image of $H$
have exact tight double-cycle decompositions.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted absorbers; tight-cycle specialization)][glockKuhnLoOsthus2023]. -/
public theorem plant_single_cycle_absorber {m k : ℕ} (hk : 2 ≤ k) (H : Finset (Finset (Fin m)))
    (hH : ∀ e ∈ H, e.card = k) (hc : 2 * k ∣ H.card) (hd : ∀ v, k ∣ (H.filter (v ∈ ·)).card) :
    ∃ h : ℕ, ∀ n b : ℕ, 0 < n → ∀ (g : Fin m ↪ Fin n) (G : Finset (Finset (Fin n)))
      (U : Finset (Fin n)), Disjoint U (Finset.univ.image g) → h + b * h ≤ U.card →
      (∀ S : Finset (Finset (Fin n)), S.card ≤ h → (∀ s ∈ S, s.card = k - 1) →
        U.card - b * S.card ≤ (U.filter fun x ↦ ∀ s ∈ S, x ∉ s ∧ insert x s ∈ G).card) →
      ∃ A ⊆ G, A.card ≤ h ∧ (∀ e ∈ A, e ⊆ U ∪ Finset.univ.image g ∧ ∃ v ∈ e, v ∈ U) ∧
        HasCyclePartition k A ∧ HasCyclePartition k (A ∪ H.image (Finset.image g)) := by
  classical
  let inc := (Function.Embedding.inl : Fin m ↪ Fin m ⊕ ℕ)
  let R := Finset.univ.image inc
  let K := H.image (Finset.image inc)
  obtain ⟨h₀, h₁⟩ := relabel H inc k hc hd
  have uniform (e : Finset (Fin m ⊕ ℕ)) (he : e ∈ K) : e.card = k := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.card_image_of_injective _ inc.injective).trans (hH s hs)
  obtain ⟨T, _, fresh, p, pH⟩ := divisible_cycle_absorber hk K uniform h₀ h₁ R
  obtain ⟨h, hsize, plant⟩ := plant_finite_template k R T (cycle_partition_uniform hk p)
    (fun e he hsub ↦ by obtain ⟨v, hv, hn⟩ := fresh e he; exact hn (hsub hv))
  let idx : Fin m ≃ ↥R := Equiv.ofBijective
    (fun x : Fin m ↦ (⟨inc x, Finset.mem_image_of_mem inc (Finset.mem_univ x)⟩ : ↥R))
    ⟨fun _ _ hh ↦ inc.injective (congrArg Subtype.val hh), fun x ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨h, ?_⟩
  intro n b hn g G U _ hroom hg
  let label := idx.symm.toEmbedding.trans g
  obtain ⟨w, agree, inj, into, carry⟩ := plant n b hn label G U hroom hg
  have eq (x : Fin m) : w (inc x) = g x := (agree (idx x)).trans
    (congrArg g (idx.symm_apply_apply x))
  have sub (e : Finset (Fin m ⊕ ℕ)) (he : e ∈ T) : e ⊆ R ∪ T.biUnion id := fun v hv ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hv⟩)
  have subR (e : Finset (Fin m ⊕ ℕ)) (he : e ∈ K) : e ⊆ R := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    exact Finset.image_mono inc (Finset.subset_univ _)
  have root_image : K.image (Finset.image w) = H.image (Finset.image g) := by
    dsimp only [K]; rw [Finset.image_image]
    apply Finset.image_congr
    intro s _
    change (s.image inc).image w = _
    rw [Finset.image_image]; exact Finset.image_congr (fun x _ ↦ eq x)
  refine ⟨T.image (Finset.image w), carry, Finset.card_image_le.trans hsize, ?_,
    cycle_partition_on_support hk _ _ _ inj sub p, ?_⟩
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    have pool {v} (hv : v ∈ s) (hn : v ∉ R) : w v ∈ U :=
      into v (Finset.mem_biUnion.mpr ⟨s, hs, hv⟩) hn
    constructor
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      by_cases hr : v ∈ R
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_union_right _ ((eq x).symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ x))
      · exact Finset.mem_union_left _ (pool hv hr)
    · obtain ⟨v, hv, hnot⟩ := fresh s hs
      exact ⟨w v, Finset.mem_image_of_mem w hv, pool hv hnot⟩
  · have h := cycle_partition_on_support hk (T ∪ K) _ _ inj (fun e he ↦
      (Finset.mem_union.mp he).elim (sub e) (fun h ↦ (subR e h).trans Finset.subset_union_left)) pH
    rwa [Finset.image_union, root_image] at h

end MathlibExt.Combinatorics.UniversalCycles
