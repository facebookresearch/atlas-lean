/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CycleTerminal
import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import MathlibExt.Combinatorics.UniversalCycles.Vortex

/-!
# Reserving a terminal absorber before packing
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem pullback {k m n : ℕ} (g : Fin m ↪ Fin n) (H : Finset (Finset (Fin n)))
    (hs : H ⊆ (Finset.univ.image g).powersetCard k) (hc : 2 * k ∣ H.card)
    (hd : ∀ x, k ∣ (H.filter (x ∈ ·)).card) :
    ∃ F : Finset (Finset (Fin m)), (∀ e ∈ F, e.card = k) ∧ 2 * k ∣ F.card ∧
      (∀ x, k ∣ (F.filter (x ∈ ·)).card) ∧ F.image (Finset.image g) = H := by
  classical
  let F := ((Finset.univ : Finset (Fin m)).powersetCard k).filter fun s ↦ s.image g ∈ H
  have restore : F.image (Finset.image g) = H := by
    ext e
    constructor
    · intro he
      obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp h).2
    · intro he
      obtain ⟨hs', hcard⟩ := Finset.mem_powersetCard.mp (hs he)
      let s := Finset.univ.filter fun x ↦ g x ∈ e
      have hgs : s.image g = e := by
        ext x
        constructor
        · intro h
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hv).2
        · intro hx
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hs' hx)
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩)
      have hsize : s.card = k := (Finset.card_image_of_injective s g.injective).symm.trans
        ((congrArg Finset.card hgs).trans hcard)
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hsize⟩, hgs ▸ he⟩, hgs⟩
  have hsize : F.card = H.card := (Finset.card_image_of_injective F
    (Finset.image_injective g.injective)).symm.trans (congrArg Finset.card restore)
  refine ⟨F, fun e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2,
    hsize ▸ hc, fun x ↦ ?_, restore⟩
  have h := hd (g x)
  rw [← restore, Finset.filter_image, Finset.card_image_of_injective _
    (Finset.image_injective g.injective)] at h
  have iff' (s : Finset (Fin m)) : g x ∈ s.image g ↔ x ∈ s := by
    constructor
    · intro h
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
      exact g.injective hxy ▸ hy
    · exact Finset.mem_image_of_mem _
  simpa only [iff'] using h

/-- **Terminal absorption after bounded-codegree deletion.** Fix $k\ge2$, a terminal size
$m$, and a bound $C$ on the deleted degree of every $(k-1)$-set. There are constants $a,N$
with the following property. Let $B$ be the deleted family on $n>0$ vertices and
$G$ the remaining $k$-sets. For any $m$ terminal vertices $D$ and disjoint pool $U$ of at
least $N$ vertices, there is a family $A\subseteq G$ of at most $a$ edges. Its edges are
supported on $U\cup D$ and each meets $U$. The remaining deletion $B\cup A$ has maximum
$(k-1)$-degree at most $C+a$. The family $A$ partitions into tight double cycles, as does
$A\cup H$ for every family $H$ of $k$-subsets of $D$ with $2k\mid |H|$ and all vertex
degrees divisible by $k$. The choice of $A$ precedes and is independent of $H$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: terminal absorbers; bounded-deletion specialization)][glockKuhnLoOsthus2023]. -/
public theorem terminal_absorber_after_deletion (k m C : ℕ) (hk : 2 ≤ k) :
    ∃ a N : ℕ, ∀ n : ℕ, 0 < n → ∀ (B : Finset (Finset (Fin n))) (D U : Finset (Fin n)),
      D.card = m → Disjoint U D → N ≤ U.card →
      (∀ s : Finset (Fin n), s.card = k - 1 → (B.filter (s ⊆ ·)).card ≤ C) →
      ∃ A ⊆ Finset.univ.powersetCard k \ B, A.card ≤ a ∧
        (∀ e ∈ A, e ⊆ U ∪ D ∧ ∃ x ∈ e, x ∈ U) ∧
        (∀ s : Finset (Fin n), s.card = k - 1 → ((B ∪ A).filter (s ⊆ ·)).card ≤ C + a) ∧
        HasCyclePartition k A ∧ ∀ H ⊆ D.powersetCard k, 2 * k ∣ H.card →
          (∀ x, k ∣ (H.filter (x ∈ ·)).card) → HasCyclePartition k (A ∪ H) := by
  classical
  obtain ⟨h, _, plant⟩ := plant_terminal_cycle_absorber k m hk
  let b := k - 1 + C
  refine ⟨h * h, h * (h + b * h), ?_⟩
  intro n hn B D U hD dis hroom hdeg
  let E : Fin m ≃ ↥D := Fintype.equivOfCardEq (by simpa using hD.symm)
  let g := E.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
  have im : Finset.univ.image g = D := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (E i).property, fun hx ↦
      ⟨E.symm ⟨x, hx⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩⟩
  let G := (Finset.univ : Finset (Fin n)).powersetCard k \ B
  have good (T : Finset (Finset (Fin n))) (hs : ∀ s ∈ T, s.card = k - 1) :
      U.card - b * T.card ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card := by
    apply common_neighbors_in_subset
    rw [Nat.mul_comm]
    apply (common_neighbors_after_deletion B T hs (fun s ht ↦ hdeg s (hs s ht))).trans
    apply Finset.card_le_card
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ht ↦ ?_⟩
    obtain ⟨hn, he⟩ := (Finset.mem_filter.mp hx).2 s ht
    refine ⟨hn, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, he⟩⟩
    rw [Finset.card_insert_of_notMem hn, hs s ht]; omega
  obtain ⟨A, hA, ha, fresh, hp, hall⟩ := plant n b hn g G U (im ▸ dis) hroom (fun T _ ↦ good T)
  refine ⟨A, hA, ha, im ▸ fresh, ?_, hp, ?_⟩
  · intro s hs
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hdeg s hs)
      ((Finset.card_filter_le ..).trans ha))
  · intro H hs hc hd
    obtain ⟨F, hu, hf, hv, eq⟩ := pullback g H (im ▸ hs) hc hd
    exact eq ▸ hall F hu hf hv

end MathlibExt.Combinatorics.UniversalCycles
