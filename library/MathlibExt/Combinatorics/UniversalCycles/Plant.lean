/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Rooted
public import MathlibExt.Combinatorics.UniversalCycles.CycleAbsorber

/-!
# Root-preserving placement of finite absorber templates
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Planting a finite rooted template.** Let $F$ be a finite family of $k$-sets and let
$R$ be a finite set of roots in a nonempty alphabet. Suppose each edge uses at least one
nonroot. There is a constant $h$ depending only on the template and the roots such that the
following holds. Prescribe any injective labeling of $R$ on an $n$-element host, $n>0$.
Let $U$ be a pool of size at least $h+bh$ and suppose each family $T$ of at most $h$ sets
of size $k-1$ has at least $|U|-b|T|$ common extending vertices in $U$ for host edges.
Then the prescribed labeling extends injectively on the roots and the template support,
using pool vertices for all supported nonroots and mapping all edges into the host.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embedding; finite-support formulation)][glockKuhnLoOsthus2023]. -/
public theorem plant_finite_template {V : Type*} [Nonempty V] [DecidableEq V] (k : ℕ)
    (R : Finset V) (F : Finset (Finset V)) (hu : ∀ e ∈ F, e.card = k)
    (hroot : ∀ e ∈ F, ¬e ⊆ R) : ∃ h : ℕ, F.card ≤ h ∧ ∀ n b : ℕ, 0 < n →
    ∀ (g : ↥R ↪ Fin n) (G : Finset (Finset (Fin n))) (U : Finset (Fin n)), h + b * h ≤ U.card →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = k - 1) →
        U.card - b * T.card ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card) →
      ∃ f : V → Fin n, (∀ x : ↥R, f x = g x) ∧ Set.InjOn f ↑(R ∪ F.biUnion id) ∧
        (∀ v ∈ F.biUnion id, v ∉ R → f v ∈ U) ∧ F.image (Finset.image f) ⊆ G := by
  classical
  let S := insert (Classical.arbitrary V) (R ∪ F.biUnion id)
  have rs : R ⊆ S := fun t ht ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
  have fs {e : Finset V} (he : e ∈ F) : e ⊆ S := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hx⟩))
  let inc (x : V) : ↥S := if h : x ∈ S then ⟨x, h⟩ else ⟨_, Finset.mem_insert_self _ _⟩
  have cv (x : V) (hx : x ∈ S) : (inc x).val = x := by simp [inc, hx]
  have inj : Set.InjOn inc S := fun x hx y hy he ↦ (cv x hx).symm.trans
    ((congrArg Subtype.val he).trans (cv y hy))
  let F' := F.image (Finset.image inc)
  let R' := R.image inc
  have hR (x : V) (hx : x ∈ S) : inc x ∈ R' ↔ x ∈ R := ⟨fun h ↦ by
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    exact inj (rs hz) hx he ▸ hz, Finset.mem_image_of_mem _⟩
  let h := max S.card F.card
  refine ⟨h, le_max_right .., ?_⟩
  intro n b hn g G U hroom hg
  let f (x : ↥S) := if hr : x.val ∈ R then g ⟨x.val, hr⟩ else (⟨0, hn⟩ : Fin n)
  have tag (x : ↥R) : f (inc x) = g x := by simp [f, cv x (rs x.property), x.property]
  have fi : Set.InjOn f R' := by
    intro a ha b hb he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg inc (congrArg Subtype.val (g.injective ((tag ⟨x, hx⟩).symm.trans
      (he.trans (tag ⟨y, hy⟩)))))
  obtain ⟨w, wr, into, host⟩ := exists_rooted_embedding F' G U R' f fi (fun e he hs ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact (hroot a ha fun x hx ↦ (hR x (fs ha hx)).mp (hs (Finset.mem_image_of_mem _ hx))).elim)
    (fun e he ↦ by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
                   exact (Finset.card_image_of_injOn (inj.mono (fs ha))).trans (hu a ha))
    (h := h) (b := b) (fun x ↦ (Finset.card_filter_le ..).trans
      (Finset.card_image_le.trans (le_max_right ..)))
    (by rw [Fintype.card_coe]; exact (Nat.add_le_add_right (le_max_left ..) _).trans hroom) hg
  refine ⟨w ∘ inc, fun x ↦ (wr _ (Finset.mem_image_of_mem _ x.property)).trans (tag x), ?_, ?_, ?_⟩
  · intro x hx y hy he
    exact inj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) (w.injective he)
  · intro x hx hr
    exact into _ fun h ↦ hr ((hR _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))).mp h)
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    simpa only [Finset.image_image] using host _ (Finset.mem_image_of_mem _ hs)

private theorem support_mem {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (f : Fin (2 * k) ↪ V) (a : Fin (2 * k)) : ∃ e ∈ cycleCopy f, f a ∈ e := by
  have hh := (tight_double_cycle_parameters k hk).2.2.1 a
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by rw [hh]; omega)
  obtain ⟨hF, ha⟩ := Finset.mem_filter.mp hs
  exact ⟨s.image f, Finset.mem_image_of_mem _ hF, Finset.mem_image_of_mem _ ha⟩

/-- **Transport of a cycle partition on its support.** For $k\ge2$, a map injective on a
vertex set containing every edge of a partitioned family sends its tight double-cycle
partition to a partition of the image. No assumption is needed on the map off that set.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight
cycles)][glockJoosKuhnOsthus2020]. -/
public theorem cycle_partition_on_support {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    (hk : 2 ≤ k) (A : Finset (Finset V)) (D : Finset V) (g : V → W) (hg : Set.InjOn g D)
    (hD : ∀ e ∈ A, e ⊆ D) (hP : HasCyclePartition k A) :
    HasCyclePartition k (A.image (Finset.image g)) := by
  classical
  obtain ⟨C, hC, rfl⟩ := hP
  have sub (f : ↥C) {s : Finset V} (hs : s ∈ cycleCopy f.val) : s ⊆ D :=
    hD _ (Finset.mem_biUnion.mpr ⟨f.val, f.property, hs⟩)
  have inside (f : ↥C) (a : Fin (2 * k)) : f.val a ∈ D := by
    obtain ⟨e, he, ha⟩ := support_mem hk f.val a
    exact sub f he ha
  let push (f : ↥C) : Fin (2 * k) ↪ W := ⟨fun i ↦ g (f.val i),
    fun i j he ↦ f.val.injective (hg (inside f i) (inside f j) he)⟩
  have he (f : ↥C) : cycleCopy (push f) = (cycleCopy f.val).image (Finset.image g) := by
    dsimp only [cycleCopy]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro e _
    change e.image (g ∘ f.val) = (e.image f.val).image g
    exact Finset.image_image.symm
  refine ⟨Finset.univ.image push, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (cycleCopy (push i)) (cycleCopy (push j))
    rw [he, he]
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hba, eq⟩ := Finset.mem_image.mp ht
    have h₁ := Finset.image_injOn_powerset_of_injOn hg (Finset.mem_powerset.mpr (sub j hba))
      (Finset.mem_powerset.mpr (sub i hab)) eq
    exact Finset.disjoint_left.mp (hC i.property j.property
      (fun h ↦ hne (congrArg push (Subtype.ext h)))) hab (h₁ ▸ hba)
  · ext s
    simp only [Finset.image_biUnion, Finset.biUnion_image, Finset.mem_biUnion, Finset.mem_univ,
      true_and, he, Finset.mem_image]
    exact ⟨fun ⟨i, a, ha, h⟩ ↦ ⟨i, i.property, a, ha, h⟩,
      fun ⟨i, hi, a, ha, h⟩ ↦ ⟨⟨i, hi⟩, a, ha, h⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
