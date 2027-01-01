/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import MathlibExt.Probability.Distributions.Hypergeometric
import Mathlib.Tactic

/-!
# Merging bottom-rank sketches and estimating intersection density

Sources: M. Thorup, arXiv:1303.5479v2, §2, p. 2 (not read; unverified),
for the bottom-rank sketch, the recovery of the union sketch from the two sketches, and the
Jaccard estimator that counts the sampled union keys present in both sketches.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, and §3.6, Problem 3.6, pp. 75–76. Vadhan discusses static hash tables and asks
how to estimate a stream frequency moment. Derived here: the division by the actual sample size,
the zero value for an empty merged sketch, and the exact law, mean and variance of the estimator
under a uniformly random ranking.
-/

open Finset Equiv ProbabilityTheory

namespace Cslib.Algorithms.BottomRankUnionSketches

variable {X : Type*} [LinearOrder X]

/-- **Retain the keys with fewer than $k$ predecessors.**
For a finite input set and a permutation of reference ranks, keep its $k$ least-ranked
keys, or all of them if fewer are present. Capacity zero always returns the empty set.

Sources: M. Thorup, arXiv:1303.5479v2, §2, p. 2 (not read; unverified),
for the bottom-rank sketch.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, motivates hashing keys. -/
@[expose] public def bottom (σ : Perm X) (k : ℕ) (S : Finset X) :=
  S.filter fun x ↦ (S.filter fun y ↦ σ y < σ x).card < k

private theorem size (σ : Perm X) (k : ℕ) (S : Finset X) : (bottom σ k S).card = min k S.card := by
  let f (x : X) := (S.filter fun y ↦ σ y < σ x).card
  have mono {x y} (hx : x ∈ S) (h : σ x < σ y) : f x < f y := by
    apply card_lt_card; apply (ssubset_iff_of_subset _).mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, by simp⟩
    intro a ha; exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans h⟩
  have inj : Set.InjOn f S := by
    intro x hx y hy he; apply σ.injective; apply le_antisymm <;> apply le_of_not_gt <;> intro h
    · exact (mono hy h).ne he.symm
    · exact (mono hx h).ne he
  have bound x (hx : x ∈ S) : f x < S.card := by
    apply card_lt_card; exact (ssubset_iff_of_subset (filter_subset ..)).mpr ⟨x, hx, by simp⟩
  have onto : S.image f = range S.card := eq_of_subset_of_card_le
    (by intro i hi; obtain ⟨x, hx, rfl⟩ := mem_image.mp hi; exact mem_range.mpr (bound x hx))
    (by rw [card_image_of_injOn inj, card_range])
  rw [← card_range (min k S.card)]; apply card_bij (fun x _ ↦ f x)
  · intro x hx; exact mem_range.mpr (lt_min (mem_filter.mp hx).2 (bound x (mem_filter.mp hx).1))
  · exact fun _ hx _ hy ↦ inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  · intro i hi; have hh := lt_min_iff.mp (mem_range.mp hi)
    obtain ⟨x, hx, he⟩ := mem_image.mp (onto ▸ mem_range.mpr hh.2 : i ∈ S.image f)
    exact ⟨x, mem_filter.mpr ⟨hx, show f x < k from he.trans_lt hh.1⟩, he⟩

private theorem local_mem (σ : Perm X) (k : ℕ) {S U : Finset X} (sub : S ⊆ U) {x : X}
    (hx : x ∈ bottom σ k U) (hs : x ∈ S) : x ∈ bottom σ k S := by
  exact mem_filter.mpr
    ⟨hs, (card_le_card (filter_subset_filter _ sub)).trans_lt (mem_filter.mp hx).2⟩

/-- **Merge and intersection flags need only the two stored sketches.**
With one shared ranking, resketching the union of the two capacity-$k$ sketches recovers
the full union sketch. For each retained union key, belonging to both stored sketches is
equivalent to belonging to both original sets, even when either local sketch is full.

Sources: M. Thorup, arXiv:1303.5479v2, §2, p. 2 (not read; unverified),
for recovering the union sketch
from the two sketches and for flagging its keys present in both sketches.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, asks about a frequency-moment summary. -/
public theorem merge (σ : Perm X) (k : ℕ) (A B : Finset X) :
    let S := bottom σ k A
    let T := bottom σ k B
    let R := bottom σ k (A ∪ B)
    bottom σ k (S ∪ T) = R ∧ R.card = min k (A ∪ B).card ∧ R ∩ (S ∩ T) = R ∩ (A ∩ B) := by
  intro S T R
  have sub : S ∪ T ⊆ A ∪ B := union_subset_union (filter_subset ..) (filter_subset ..)
  have hs {x} (hx : x ∈ R) : x ∈ S ↔ x ∈ A :=
    ⟨fun h ↦ (mem_filter.mp h).1, local_mem _ _ subset_union_left hx⟩
  have ht {x} (hx : x ∈ R) : x ∈ T ↔ x ∈ B :=
    ⟨fun h ↦ (mem_filter.mp h).1, local_mem _ _ subset_union_right hx⟩
  have contains {x} (hx : x ∈ R) : x ∈ S ∪ T := by
    simpa only [mem_union, hs hx, ht hx] using (mem_filter.mp hx).1
  refine ⟨(eq_of_subset_of_card_le (fun x hx ↦ local_mem _ _ sub hx (contains hx)) ?_).symm,
    size .., ?_⟩
  · rw [size, size]; gcongr
  · ext x; by_cases hx : x ∈ R <;> simp [hx, hs, ht]

variable [Fintype X]

omit [Fintype X] in
private theorem transit {U S T : Finset X} (hs : S ⊆ U) (ht : T ⊆ U) (hc : S.card = T.card) :
    ∃ e : Perm X, U.map e.toEmbedding = U ∧ S.map e.toEmbedding = T := by
  let s := S.subtype (· ∈ U); let t := T.subtype (· ∈ U)
  have hS : S.filter (· ∈ U) = S := filter_true_of_mem (fun _ h ↦ hs h)
  have hT : T.filter (· ∈ U) = T := filter_true_of_mem (fun _ h ↦ ht h)
  obtain ⟨p, hp⟩ := Perm.exists_map_finset_eq s t (by simpa [s, t, card_subtype, hS, hT] using hc)
  let e := Perm.ofSubtype p; refine ⟨e,?_,?_⟩
  · apply eq_of_subset_of_card_le _ (by simp); intro x hx; obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    change e y ∈ U; rw [show e y = _ from Perm.ofSubtype_apply_of_mem p hy]; exact (p ⟨y, hy⟩).2
  · apply eq_of_subset_of_card_le _ (by simp [hc]); intro x hx; obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have hmem : (⟨y, hs hy⟩ : U) ∈ s := mem_subtype.mpr hy
    have H : p ⟨y, hs hy⟩ ∈ t := hp ▸ mem_map.mpr ⟨_, hmem, rfl⟩
    exact (Perm.ofSubtype_apply_of_mem p (hs hy)) ▸ mem_subtype.mp H

omit [Fintype X] in
private theorem natural (σ e : Perm X) (k : ℕ) (U : Finset X) :
    (bottom σ k U).map e.toEmbedding = bottom (σ * e⁻¹) k (U.map e.toEmbedding) := by
  unfold bottom; rw [filter_map]; apply congrArg (map e.toEmbedding)
  apply filter_congr; intro x _; simp [filter_map, Perm.mul_apply]

private theorem fibers (k : ℕ) (U : Finset X) {S T : Finset X}
    (hs : S ∈ U.powersetCard (min k U.card))
    (ht : T ∈ U.powersetCard (min k U.card)) :
    (univ.filter fun σ : Perm X ↦ bottom σ k U = S).card =
      (univ.filter fun σ : Perm X ↦ bottom σ k U = T).card := by
  obtain ⟨e, hu, he⟩ := transit (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1
    ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp ht).2.symm)
  have hh (σ : Perm X) : bottom σ k U = S ↔ bottom (σ * e⁻¹) k U = T := by
    have hn := natural σ e k U; rw [hu] at hn
    rw [← he, ← hn]; exact (Finset.map_injective e.toEmbedding).eq_iff.symm
  exact (Fintype.card_subtype _).symm.trans ((Fintype.card_congr ((Equiv.mulRight e⁻¹).subtypeEquiv
    (p := fun σ ↦ bottom σ k U = S) (q := fun σ ↦ bottom σ k U = T) hh)).trans
    (Fintype.card_subtype _))

/-- **Uniform sampling without replacement from a shared full ranking.**
For a finite universe, a capacity $k$, and an input set $U$, the sketch is uniform on
all subsets of size $s=\min(k,|U|)$. For any subcollection $D$ of that layer the probability
of landing in $D$ is $|D|/\binom{|U|}s$, including the singleton layer of empty samples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, discusses hashing. This result uses symmetry of uniform permutations of the
whole universe, not a pairwise independent hash assumption. -/
public theorem uniform (k : ℕ) (U : Finset X) (D : Finset (Finset X))
    (sub : D ⊆ U.powersetCard (min k U.card)) :
    ((univ.filter fun σ : Perm X ↦ bottom σ k U ∈ D).card : ℝ) / Fintype.card (Perm X) =
      D.card / ((U.card.choose (min k U.card)) : ℝ) := by
  let L := U.powersetCard (min k U.card)
  have mem (σ : Perm X) : bottom σ k U ∈ L := mem_powersetCard.mpr ⟨filter_subset .., size ..⟩
  let c := (univ.filter fun σ : Perm X ↦ bottom σ k U = bottom 1 k U).card
  have eqn (V : Finset (Finset X)) (hv : V ⊆ L) :
      (univ.filter fun σ : Perm X ↦ bottom σ k U ∈ V).card = V.card * c := by
    rw [← sum_card_fiberwise_eq_card_filter]
    calc _ = ∑ _v ∈ V, c := Finset.sum_congr rfl fun v hh ↦ fibers k U (hv hh) (mem 1)
         _ = _ := by simp
  have H := eqn L Subset.rfl
  have den : Fintype.card (Perm X) = U.card.choose (min k U.card) * c := by
    simpa [mem, L, card_powersetCard] using H
  have pos : 0 < (U.card.choose (min k U.card) : ℝ) := by
    exact_mod_cast Nat.choose_pos (min_le_right ..)
  rw [eqn D sub, Nat.cast_mul, div_eq_div_iff (by positivity) pos.ne', den, Nat.cast_mul]; ring

/-- **Count marked keys on the merged sketch.**
Sketch each finite input, resketch their union, and count the retained keys appearing in
both local sketches. No membership query to the original inputs is needed after sketching.

Sources: M. Thorup, arXiv:1303.5479v2, §2, p. 2 (not read; unverified),
for counting the retained union
keys present in both sketches.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, motivates extracting statistics from summaries. -/
@[expose] public def hits (σ : Perm X) (k : ℕ) (A B : Finset X) :=
  let S := bottom σ k A; let T := bottom σ k B
  (bottom σ k (S ∪ T) ∩ (S ∩ T)).card

/-- **Compute the estimate using only the two transmitted sketches.**
For finite stored sets $S,T$, form their capacity-$k$ merged sketch and divide its flagged
count by its own size. Return zero for an empty merged sketch, including an empty union;
this chooses zero (not one) as the empty/empty convention.

Sources: M. Thorup, arXiv:1303.5479v2, §2, p. 2 (not read; unverified),
for the Jaccard estimator from
the two sketches.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, motivates stream estimation. The division by the merged sketch's own
size and the zero value for an empty merged sketch are chosen here. -/
@[expose] public def estimate (σ : Perm X) (k : ℕ) (S T : Finset X) : ℚ :=
  let R := bottom σ k (S ∪ T)
  ((R ∩ (S ∩ T)).card : ℚ) / R.card

omit [Fintype X] in
/-- **The transmitted estimate uses the actual sample size.**
For original finite sets $A,B$, applying the estimator to their two local sketches gives
the number of flagged keys divided by $\min(k,|A∪B|)$, with division by zero set to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, motivates hashing. Equality of the computed ratio and the without-replacement
statistic uses the merge law proved here. -/
public theorem estimate_eq (σ : Perm X) (k : ℕ) (A B : Finset X) :
    estimate σ k (bottom σ k A) (bottom σ k B) = (hits σ k A B : ℚ) / min k (A ∪ B).card := by
  simp only [estimate, hits, (merge σ k A B).1, size]

omit [Fintype X] in
private theorem flagged (σ : Perm X) (k : ℕ) (A B : Finset X) :
    hits σ k A B = (bottom σ k (A ∪ B) ∩ (A ∩ B)).card := by
  dsimp only [hits]; rw [(merge σ k A B).1, (merge σ k A B).2.2]

omit [Fintype X] in
private theorem ways {U D : Finset X} (hD : D ⊆ U) {s j : ℕ} (hj : j ≤ s) :
    ((U.powersetCard s).filter fun S ↦ (S ∩ D).card = j).card =
      D.card.choose j * (U.card - D.card).choose (s - j) := by
  rw [← card_sdiff_of_subset hD, ← card_powersetCard j D, ← card_powersetCard (s - j) (U \ D),
    ← card_product]
  have parts {Z : Finset X × Finset X} (hh : Z ∈ D.powersetCard j ×ˢ (U \ D).powersetCard (s - j)) :
      Z.1 ⊆ D ∧ Z.2 ⊆ U \ D ∧ Z.1.card = j ∧ Z.2.card = s - j := by
    simpa [mem_powersetCard, and_assoc, and_left_comm, and_comm] using hh
  apply card_bij' (fun S _ ↦ (S ∩ D, S \ D)) (fun Z _ ↦ Z.1 ∪ Z.2)
  · intro S hh; obtain ⟨hs, hj'⟩ := mem_filter.mp hh; obtain ⟨hu, hc⟩ := mem_powersetCard.mp hs
    have h := card_sdiff_add_card_inter S D; rw [hj', hc] at h
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hj'⟩,
      mem_powersetCard.mpr ⟨(fun _ h ↦ mem_sdiff.mpr ⟨hu (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩),
        by change (S \ D).card = _; omega⟩⟩
  · intro Z hh; obtain ⟨h₁, h₂, c₁, c₂⟩ := parts hh
    have sep : Disjoint Z.1 Z.2 := disjoint_left.mpr fun a ha hb ↦ (mem_sdiff.mp (h₂ hb)).2 (h₁ ha)
    have eqn : (Z.1 ∪ Z.2) ∩ D = Z.1 := by ext; grind
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by grind, by
      rw [card_union_of_disjoint sep, c₁, c₂]; omega⟩,
      (congrArg Finset.card eqn).trans c₁⟩
  · intro S _; rw [union_comm, sdiff_union_inter]
  · intro Z hh; obtain ⟨h₁, h₂, _, _⟩ := parts hh; apply Prod.ext <;> ext <;> grind

/-- **Hypergeometric law of the intersection count.**
Let $N=|A∪B|$, $K=|A∩B|$ and $s=\min(k,N)$. Under a uniform ranking, exactly $j$
marked keys are retained with probability $\binom Kj\binom{N-K}{s-j}/\binom Ns$ for $j≤s$,
and probability zero for $j>s$. This includes zero capacity and the empty union.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, concerns a different statistic. Here the two marked/unmarked
choices partition the uniformly sampled union subsets. -/
public theorem count_law (k : ℕ) (A B : Finset X) (j : ℕ) :
    ((univ.filter fun σ : Perm X ↦ hits σ k A B = j).card : ℝ) / Fintype.card (Perm X) =
      hypergeometricReal (A ∪ B).card (A ∩ B).card (min k (A ∪ B).card) j := by
  let U := A ∪ B; let D := A ∩ B; let s := min k U.card
  have sub : D ⊆ U := inter_subset_left.trans subset_union_left
  let L := (U.powersetCard s).filter fun S ↦ (S ∩ D).card = j
  have iff' (σ : Perm X) : bottom σ k U ∈ L ↔ hits σ k A B = j := by
    simp [L, mem_powersetCard, s, size, show bottom σ k U ⊆ U from filter_subset .., flagged, U, D]
  have hu := uniform k U L (filter_subset ..); simp_rw [iff'] at hu
  rw [hu]; by_cases hj : j ≤ s
  · rw [hypergeometricReal_of_le hj, show L.card = _ from ways sub hj, Nat.cast_mul]
  · have he : L = ∅ := filter_eq_empty_iff.mpr fun S hs hh ↦ hj
      (hh ▸ (card_le_card inter_subset_left).trans (mem_powersetCard.mp hs).2.le)
    rw [hypergeometricReal_of_lt (lt_of_not_ge hj), he]; simp

private theorem integrate (k : ℕ) (A B : Finset X) (g : ℕ → ℝ) :
    (∑ σ : Perm X, g (hits σ k A B)) / Fintype.card (Perm X) =
      ∑ j ∈ range (min k (A ∪ B).card + 1),
        g j * hypergeometricReal (A ∪ B).card (A ∩ B).card (min k (A ∪ B).card) j := by
  let f (σ : Perm X) := hits σ k A B
  have bound (σ : Perm X) : f σ ∈ range (min k (A ∪ B).card + 1) := by
    dsimp only [f]; rw [mem_range, Nat.lt_succ_iff, ← size σ k (A ∪ B), flagged]
    exact card_le_card inter_subset_left
  rw [← sum_fiberwise_of_maps_to (g := f) (fun σ _ ↦ bound σ) (fun σ ↦ g (f σ)), sum_div]
  apply Finset.sum_congr rfl; intro j _
  rw [← count_law, ← mul_div_assoc]; congr 1
  calc _ = ∑ _σ ∈ univ.filter (fun σ ↦ f σ = j), g j :=
           Finset.sum_congr rfl fun σ h ↦ congrArg g (mem_filter.mp h).2
       _ = _ := by simp [f, mul_comm]

omit [Fintype X] in
/-- **Full sketches and empty conventions.**
When capacity covers the whole union, the flag count equals the exact intersection size
for every ranking, including singleton or empty unions. At zero capacity the count is zero;
no positive-sample unbiasedness claim is made for zero capacity on a nonempty union.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, motivates streaming statistics. The boundary conventions here
concern exact bottom-rank sampling. -/
public theorem full (A B : Finset X) (σ : Perm X) (k : ℕ) (h : (A ∪ B).card ≤ k) :
    hits σ k A B = (A ∩ B).card ∧ hits σ 0 A B = 0 := by
  have he : bottom σ k (A ∪ B) = A ∪ B :=
    eq_of_subset_of_card_le (filter_subset ..) (by rw [size, min_eq_right h])
  have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  constructor
  · rw [flagged, he, inter_eq_right.mpr sub]
  · simp [flagged, bottom]

/-- **Unbiased Jaccard estimator and its finite-population variance.**
On a nonempty union of $N$ keys with $K$ common keys and positive sketch size $s=\min(k,N)$,
the flagged fraction has mean $K/N$ and variance $K(N-K)(N-s)/(sN^2(N-1))$ for $s<N$.
A full sample has variance zero, including a singleton (no division by $N-1$ is needed).

Sources: M. Thorup, arXiv:1303.5479v2, §2, p. 2 (not read; unverified),
for the Jaccard estimator.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, asks for frequency-moment estimation. The exact mean and variance
under a uniformly random ranking are derived here from the without-replacement law. -/
public theorem accuracy (A B : Finset X) (k : ℕ) (hU : (A ∪ B).Nonempty) (hk : 0 < k) :
    let N := (A ∪ B).card
    let K := (A ∩ B).card
    let s := min k N
    let est (σ : Perm X) := (hits σ k A B : ℝ) / s
    (∑ σ, est σ) / Fintype.card (Perm X) = K / (N : ℝ) ∧
    (∑ σ, (est σ - K / (N : ℝ)) ^ 2) / Fintype.card (Perm X) = if s = N then 0 else
      K * (N - K : ℝ) * (N - s : ℝ) / (s * N ^ 2 * (N - 1) : ℝ) := by
  intro N K s est
  have hN : 0 < N := card_pos.mpr hU
  have hK : K ≤ N := card_le_card (inter_subset_left.trans subset_union_left)
  have hs : s ≤ N := min_le_right ..
  have pos : 0 < s := lt_min hk hN
  refine ⟨?_,?_⟩
  · change ((∑ σ, (hits σ k A B : ℝ) / s) / _) = _
    rw [← sum_div, div_right_comm, integrate k A B (fun j ↦ (j : ℝ)),
      sum_mul_hypergeometricReal hN hK hs]
    change ((s : ℝ) * K / N) / s = K / (N : ℝ); field_simp
  · by_cases he : s = N
    · have hn : N ≤ k := he ▸ min_le_left ..
      simp [est, he, (full A B _ k hn).1, K]
    · have hN' : 1 < N := by omega
      have hvar := sum_sq_sub_mean_mul_hypergeometricReal hN' hK hs
      have eqn (j : ℕ) : ((j : ℝ) / s - K / N) ^ 2 = ((j : ℝ) - s * K / N) ^ 2 / s ^ 2 := by
        field_simp
      rw [ite_eq_right he]; change ((∑ σ, (((hits σ k A B : ℝ) / s - K / N) ^ 2)) / _) = _
      rw [integrate k A B (fun j ↦ ((j : ℝ) / s - K / N) ^ 2)]
      simp_rw [eqn, div_mul_eq_mul_div, ← sum_div]
      change (∑ j ∈ range (s + 1), ((j : ℝ) - s * K / N) ^ 2 *
        hypergeometricReal N K s j) / (s : ℝ) ^ 2 = _
      rw [hvar]; field_simp

end Cslib.Algorithms.BottomRankUnionSketches
