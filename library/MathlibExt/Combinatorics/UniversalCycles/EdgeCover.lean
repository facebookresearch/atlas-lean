/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Fill
public import MathlibExt.Combinatorics.UniversalCycles.Packing
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Simultaneous edge extensions with controlled codegree load
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Lower-order degrees from a codegree bound.** In a family of $k$-sets on $n$ letters
with maximum $(k-1)$-degree at most $C$, each set $S$ of at most $k-1$ letters has degree
at most $n^{k-1-|S|}C$. Here $k>0$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: degree control)][glockKuhnLoOsthus2023]. -/
public theorem degree_bound_from_codegree {n k C : ℕ} (hk : 0 < k) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = k) (hd : ∀ A : Finset (Fin n), A.card = k - 1 →
      (L.filter (A ⊆ ·)).card ≤ C) (S : Finset (Fin n)) (hs : S.card ≤ k - 1) :
    (L.filter (S ⊆ ·)).card ≤ n ^ (k - 1 - S.card) * C := by
  classical
  let T := (Finset.univ.powersetCard (k - 1)).filter (S ⊆ ·)
  have sub : L.filter (S ⊆ ·) ⊆ T.biUnion (fun A ↦ L.filter (A ⊆ ·)) := by
    intro e he
    obtain ⟨hem, hse⟩ := Finset.mem_filter.mp he
    obtain ⟨A, hsa, hae, hc⟩ := Finset.exists_subsuperset_card_eq hse hs (by rw [hL e hem]; omega)
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hsa⟩,
      Finset.mem_filter.mpr ⟨hem, hae⟩⟩
  have hsum : (∑ A ∈ T, (L.filter (A ⊆ ·)).card) ≤ T.card * C := by
    simpa using Finset.sum_le_sum (fun A (ha : A ∈ T) ↦ hd A
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ha).1).2)
  have hcard : T.card = (n - S.card).choose (k - 1 - S.card) := by
    simpa [T] using Finset.card_filter_powersetCard_subset S Finset.univ (k - 1)
      (Finset.subset_univ _) hs
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (hsum.trans
    (Nat.mul_le_mul_right _ (hcard ▸ (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))))

/-- **Simultaneous cycle extensions with prescribed root orders.** Fix $k\ge2$, a
nonempty alphabet of size $n$, and a finite root family $L$. Fix one edge of the standard
tight cycle of length $2k$ and, for each root, a bijection of that template edge onto it.
Suppose $B\ge k$, $q>0$, and each set $s$ of at most $k-1$ vertices lies in at most
$2Bq^{k-1-|s|}/(2k)$ roots. Suppose any family of at most $k$ sets of size $k-1$ has more
than $(2k)^2+k2^{k-1}(2kq+2Bk)$ extending vertices in a pool $U$ for a reserve $G$.
There are edge-disjoint cycle extensions agreeing pointwise with all prescribed bijections.
They use pool vertices off the root positions, and all nonroot edges belong to $G$. The
union has degree at most $2Bq^{k-1-|s|}$ through every $s$ of size at most $k-1$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embeddings; ordered load-controlled specialization)][glockKuhnLoOsthus2023]. -/
public theorem prescribed_cycle_extensions {n k B q : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hB : k ≤ B) (hq : 0 < q) (L G : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (e₀ : Finset (Fin (2 * k))) (h₀ : e₀ ∈ tightDoubleCycle k)
    (bij : (l : ↥L) → ↥e₀ ≃ ↥l.val) (hinit : ∀ s : Finset (Fin n), s.card ≤ k - 1 →
      (2 * k) * (L.filter (s ⊆ ·)).card ≤ 2 * B * q ^ (k - 1 - s.card))
    (hroom : ∀ T : Finset (Finset (Fin n)), T.card ≤ k → (∀ s ∈ T, s.card = k - 1) →
      (2 * k) * (2 * k) + k * 2 ^ (k - 1) * (2 * k * q + 2 * B * k) <
        (U.filter fun x ↦ ∀ s ∈ T, insert x s ∈ G).card) :
    ∃ f : ↥L → (Fin (2 * k) ↪ Fin n), (∀ l (j : ↥e₀), f l j = (bij l j).val) ∧
      (∀ l t, t ∉ e₀ → f l t ∈ U) ∧ (∀ l, ∀ e ∈ cycleCopy (f l), e ≠ l.val → e ∈ G) ∧
      (∀ i j, i ≠ j → Disjoint (cycleCopy (f i)) (cycleCopy (f j))) ∧
      ∀ s : Finset (Fin n), s.card ≤ k - 1 →
        ((Finset.univ.biUnion fun l ↦ cycleCopy (f l)).filter (s ⊆ ·)).card ≤
          2 * B * q ^ (k - 1 - s.card) := by
  classical
  let F := tightDoubleCycle k
  obtain ⟨hc, hsize, hdegree, _⟩ := tight_double_cycle_parameters k hk
  let P := ↥L × Fin (2 * k)
  let I := ↥L × ↥F
  let X (i : I) : Finset P := i.2.val.image (Prod.mk i.1)
  let N (t : P) : Finset P := Finset.univ.image (Prod.mk t.1)
  let D := Finset.univ.filter fun t : P ↦ t.2 ∈ e₀
  let w (t : P) := if h : t.2 ∈ e₀ then (bij t.1 ⟨t.2, h⟩).val else (⟨0, hn⟩ : Fin n)
  have hm (i : I) (a : P) : a ∈ X i ↔ a.1 = i.1 ∧ a.2 ∈ i.2.val := by
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      have h₁ : i.1 = a.1 := congrArg Prod.fst he
      have h₂ : j = a.2 := congrArg Prod.snd he
      exact ⟨h₁.symm, h₂ ▸ hj⟩
    · rintro ⟨h₁, h₂⟩
      exact Finset.mem_image.mpr ⟨a.2, h₂, Prod.ext h₁.symm rfl⟩
  have hN (t a : P) : a ∈ N t ↔ a.1 = t.1 := by
    constructor
    · intro h
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
      exact (congrArg Prod.fst he).symm
    · intro h
      exact Finset.mem_image.mpr ⟨a.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩
  have hX : Function.Injective X := by
    rintro ⟨a, e⟩ ⟨b, z⟩ he
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hsize _ e.property]; omega : 0 < e.val.card)
    have hmem : (a, t) ∈ X (a, e) := (hm _ _).mpr ⟨rfl, ht⟩
    have hab : a = b := ((hm _ _).mp (he ▸ hmem)).1
    subst b
    exact Prod.ext rfl (Subtype.ext ((Finset.image_injective (f := Prod.mk a)
      (fun _ _ h ↦ congrArg Prod.snd h)) he))
  have cX (i : I) : (X i).card = k := by
    dsimp only [X]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), hsize _ i.2.property]
  have deg (y : P) : (Finset.univ.filter fun i ↦ y ∈ X i).card ≤ k := by
    apply le_trans _ (hdegree y.2).le
    apply Finset.card_le_card_of_injOn (fun i : I ↦ i.2.val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨i.2.property, ((hm i y).mp (Finset.mem_filter.mp hi).2).2⟩
    · intro i hi j hj he
      exact Prod.ext (((hm i y).mp (Finset.mem_filter.mp hi).2).1.symm.trans
        ((hm j y).mp (Finset.mem_filter.mp hj).2).1) (Subtype.ext he)
  have loc (t : P) : Set.InjOn w ↑(N t ∩ D) := by
    rintro ⟨a, i⟩ ha ⟨b, j⟩ hb he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
    obtain ⟨h3, h4⟩ := Finset.mem_inter.mp hb
    have hab : a = b := ((hN _ _).mp h1).trans ((hN _ _).mp h3).symm
    subst b
    have hi : i ∈ e₀ := (Finset.mem_filter.mp h2).2
    have hj : j ∈ e₀ := (Finset.mem_filter.mp h4).2
    exact Prod.ext rfl (by simpa [w, hi, hj] using he)
  have has (i : I) (hi : X i ⊆ D) : i.2.val = e₀ := by
    apply Finset.eq_of_subset_of_card_le _ ((hsize _ h₀).trans (hsize _ i.2.property).symm).le
    intro t ht
    exact (Finset.mem_filter.mp (hi ((hm _ (i.1, t)).mpr ⟨rfl, ht⟩))).2
  let root (l : ↥L) : I := (l, ⟨e₀, h₀⟩)
  have fixed (l : ↥L) : X (root l) ⊆ D := fun t ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hm _ _).mp ht).2⟩
  have value (l : ↥L) : (X (root l)).image w = l.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a, t⟩, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨he, hmem⟩ := (hm _ _).mp ht
      change a = l at he
      subst a
      change t ∈ e₀ at hmem
      exact (show w (l, t) = (bij l ⟨t, hmem⟩).val by simp [w, hmem]) ▸ (bij l ⟨t, hmem⟩).property
    · intro hx
      let z := (bij l).symm ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨(l, z.val), (hm _ _).mpr ⟨rfl, z.property⟩,
        by simp [w, z, (z.property)]⟩
  have rootEq (i : I) (hi : X i ⊆ D) : i = root i.1 := Prod.ext rfl (Subtype.ext (has i hi))
  have uniq (i j : I) (hi : X i ⊆ D) (hj : X j ⊆ D) (he : (X i).image w = (X j).image w) :
      i = j := by
    have he1 := congrArg (fun t ↦ (X t).image w) (rootEq i hi)
    have he2 := congrArg (fun t ↦ (X t).image w) (rootEq j hj)
    have hh : i.1.val = j.1.val :=
      (value i.1).symm.trans (he1.symm.trans (he.trans (he2.trans (value j.1))))
    exact (rootEq i hi).trans ((congrArg root (Subtype.ext hh)).trans (rootEq j hj).symm)
  have sub (i : I) : (X i ∩ D).image w ⊆ i.1.val := by
    intro x hx
    obtain ⟨⟨l, t⟩, ht, rfl⟩ := Finset.mem_image.mp hx
    have hl : l = i.1 := ((hm _ _).mp (Finset.mem_inter.mp ht).1).1
    have hem : t ∈ e₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2
    simp [w, hem, hl]
  have loads (s : Finset (Fin n)) (hs : s.card ≤ k - 1) :
      (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image w).card ≤ 2 * B * q ^ (k - 1 - s.card) := by
    let S := Finset.univ.filter fun l : ↥L ↦ s ⊆ l.val
    have hS : S.card ≤ (L.filter (s ⊆ ·)).card := Finset.card_le_card_of_injOn Subtype.val
      (fun l hl ↦ Finset.mem_filter.mpr ⟨l.property, (Finset.mem_filter.mp hl).2⟩)
      Subtype.val_injective.injOn
    have hsub : (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image w) ⊆ S ×ˢ Finset.univ :=
      fun i hi ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.trans (sub i)⟩, Finset.mem_univ _⟩
    apply (Finset.card_le_card hsub).trans
    rw [Finset.card_product, Finset.card_univ, Fintype.card_coe,
      show F.card = 2 * k from hc, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hS).trans (hinit s hs)
  let r := k - 1
  have hkr : r + 1 = k := by dsimp [r]; omega
  obtain ⟨g, hg, hu, hG, hloc, hinj, hbound⟩ := simultaneous_reserve_completion
    (r := r) (d := 2 * k) X N hX (fun i ↦ (cX i).trans hkr.symm)
    (fun t ↦ (deg t).trans_eq hkr.symm) (fun i t ht v hv ↦ (hN t v).mpr
      (((hm i v).mp hv).1.trans ((hm i t).mp ht).1.symm))
    (fun t v h ↦ (hN v t).mpr ((hN t v).mp h).symm)
    (fun t ↦ Finset.card_image_le.trans (by simp)) (hkr.symm ▸ hB) hq U G
    (fun T ht hc ↦ by simpa only [hkr] using hroom T (ht.trans_eq hkr) hc) D w loc uniq loads
  let f (l : ↥L) : Fin (2 * k) ↪ Fin n := ⟨fun t ↦ g (l, t), fun a b h ↦ congrArg Prod.snd
    (hloc (l, a) ((hN (l, a) (l, a)).mpr rfl) ((hN (l, a) (l, b)).mpr rfl) h)⟩
  have win (i : I) : (X i).image g = i.2.val.image (f i.1) := by
    change ((i.2.val.image (Prod.mk i.1)).image g) = i.2.val.image (fun t ↦ g (i.1, t))
    rw [Finset.image_image]; rfl
  have valRoot (l : ↥L) : e₀.image (f l) = l.val := (win (root l)).symm.trans
    ((Finset.image_congr (fun v hv ↦ hg v (fixed l hv))).trans (value l))
  let used := Finset.univ.biUnion fun l ↦ cycleCopy (f l)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro l j
    change g (l, j.val) = _
    rw [hg (l, j.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)]
    simp only [w, j.property, ↓reduceDIte]
  · intro l t ht
    exact hu (l, t) (fun h ↦ ht (Finset.mem_filter.mp h).2)
  · intro l e he hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp he
    let i : I := (l, ⟨A, hA⟩)
    rw [← win i]
    exact hG i fun h ↦ hne ((congrArg (Finset.image (f l)) (has i h)).trans (valRoot l))
  · intro i j hne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨a, ha, h1⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, h2⟩ := Finset.mem_image.mp hj
    have h := hinj ((win (i, ⟨a, ha⟩)).trans (h1.trans (h2.symm.trans (win (j, ⟨b, hb⟩)).symm)))
    exact hne (congrArg Prod.fst h)
  · intro s hs
    have heq : used = Finset.univ.image (fun i : I ↦ (X i).image g) := by
      ext e
      simp only [used, cycleCopy, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, win]
      exact ⟨fun ⟨l, a, ha, h⟩ ↦ ⟨(l, ⟨a, ha⟩), h⟩, fun ⟨i, h⟩ ↦ ⟨i.1, i.2.val, i.2.property, h⟩⟩
    change (used.filter (s ⊆ ·)).card ≤ _
    rw [heq, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    exact hbound s hs

end MathlibExt.Combinatorics.UniversalCycles
