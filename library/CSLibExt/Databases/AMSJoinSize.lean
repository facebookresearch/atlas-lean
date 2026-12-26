/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.BagRelationalAlgebra
public import Mathlib.Data.Finsupp.Weight
public import MathlibExt.Probability.Streaming.AMSSketch

/-!
# Join sizes and shared-sign sketches

A bag join on its only shared attribute has size equal to the dot product of the key
histograms. When joining a bag with a copy whose non-key attributes have been renamed apart,
this is the second frequency moment of its keys. Using the same measurable, fair (mean-zero `±1`),
pairwise-independent signs in both sketches, the expected product of the sketches is the join size.

## References

* N. Alon, P. B. Gibbons, Y. Matias, and M. Szegedy, *Tracking Join and Self-Join Sizes in
  Limited Storage*, J. Comput. System Sci. 64 (2002), §4.3, Lemma 4.4(1).
* N. Alon, Y. Matias, and M. Szegedy, *The Space Complexity of Approximating the Frequency
  Moments*, J. Comput. System Sci. 58 (1999), the expectation calculation in the proof of
  Theorem 2.2.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Databases.BagRelation

variable {A D : Type*} {S T : Finset A} {a : A}

/-- **Size under bag semantics.** The number of rows of a finite bag relation counting
multiplicities, rather than the number of distinct tuples. -/
noncomputable abbrev totalMultiplicity (r : BagRelation D S) : ℕ := r.degree

private def keyValue (ha : a ∈ S) (t : Tuple.Over D S) : D :=
  (t.val a).get ((t.property a).2 ha)

private theorem some_keyValue (ha : a ∈ S) (t : Tuple.Over D S) :
    some (keyValue ha t) = t.val a :=
  Option.some_get _

section Join

variable [DecidableEq A]

/-- **Bag key counts.** Project onto the single attribute `a` and index the resulting
multiplicities by its values. Only finitely many key values have nonzero counts. -/
noncomputable def keyCounts (ha : a ∈ S) (r : BagRelation D S) : D →₀ ℕ :=
  (project (Finset.singleton_subset_iff.mpr ha) r).mapDomain fun t =>
    (t.val a).get ((t.property a).2 (Finset.mem_singleton_self a))

private theorem keyCounts_eq_mapDomain (ha : a ∈ S) (r : BagRelation D S) :
    keyCounts ha r = r.mapDomain (keyValue ha) := by
  change ((project _ r).mapDomain (keyValue (Finset.mem_singleton_self a))) = _
  rw [project, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr rfl
  intro t _
  apply Option.some.inj
  rw [Function.comp_apply, some_keyValue, some_keyValue]
  simp [Tuple.Over.restrict]

open Classical in
/-- The count of a key value is the sum of the input row multiplicities in its fiber. -/
theorem keyCounts_apply (ha : a ∈ S) (r : BagRelation D S) (k : D) :
    keyCounts ha r k = ∑ t ∈ r.support with t.val a = some k, r t := by
  rw [keyCounts_eq_mapDomain, Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← some_keyValue ha, Option.some.injEq]
  apply Finset.sum_congr
  · ext t
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => eq_comm
  · intro _ _
    rfl

private theorem compatible_iff_keyValue_eq (ha : a ∈ S) (hb : a ∈ T)
    (hST : S ∩ T = {a}) (u : Tuple.Over D S) (v : Tuple.Over D T) :
    u.val.Compatible v.val ↔ keyValue ha u = keyValue hb v := by
  constructor
  · intro h
    simpa only [← some_keyValue ha u, ← some_keyValue hb v, reduceCtorEq, false_or,
      Option.some.injEq] using h a
  · intro h b
    by_cases hs : b ∈ S
    · by_cases ht : b ∈ T
      · have hab : b = a := by simpa [hST] using Finset.mem_inter.mpr ⟨hs, ht⟩
        subst b
        exact Or.inr (Or.inr (by rw [← some_keyValue ha u, ← some_keyValue hb v, h]))
      · exact Or.inr (Or.inl (v.property.eq_none ht))
    · exact Or.inl (u.property.eq_none hs)

open Classical in
/-- Every compatible pair of supported tuples contributes the product of their multiplicities
exactly once to the natural join. -/
theorem totalMultiplicity_join_eq_sum_pairs (r : BagRelation D S) (s : BagRelation D T) :
    totalMultiplicity (join r s) =
      ∑ p ∈ (r.support ×ˢ s.support).filter (fun p => p.1.val.Compatible p.2.val),
        r p.1 * s p.2 := by
  simp only [Finsupp.degree_apply]
  refine Finset.sum_bij'
    (fun t _ => (t.restrict Finset.subset_union_left, t.restrict Finset.subset_union_right))
    (fun p _ => ⟨p.1.val.merge p.2.val, Tuple.isOver_merge p.1.property p.2.property⟩)
    (fun t ht => Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ((mem_support_join r s t).mp ht), compatible_restrictions t⟩)
    ?_ (fun t _ => Subtype.ext (merge_restrictions t)) ?_ (fun t _ => join_apply r s t)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hc⟩
    rw [Finsupp.mem_support_iff, join_apply_merge r s p.1 p.2 hc]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).1)
      (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).2)
  · intro p hp
    exact Prod.ext (Subtype.ext (Tuple.restrict_merge_left p.1.property))
      (Subtype.ext (Tuple.restrict_merge_right p.2.property (Finset.mem_filter.mp hp).2))

/-- **Size of a one-key bag join.** If the schemas overlap exactly at `a`, the size of their
natural join is the sum of products of the two multiplicities at each key. Summing over
only the left key support suffices, since the other left counts are zero. -/
theorem totalMultiplicity_join_eq_sum_keyCounts (ha : a ∈ S) (hb : a ∈ T)
    (hST : S ∩ T = {a}) (r : BagRelation D S) (s : BagRelation D T) :
    totalMultiplicity (join r s) =
      ∑ k ∈ (keyCounts ha r).support, keyCounts ha r k * keyCounts hb s k := by
  classical
  rw [totalMultiplicity_join_eq_sum_pairs, Finset.sum_filter, Finset.sum_product]
  change (∑ u ∈ r.support, ∑ v ∈ s.support,
    if u.val.Compatible v.val then r u * s v else 0) =
    (keyCounts ha r).sum (fun k m => m * keyCounts hb s k)
  rw [keyCounts_eq_mapDomain ha, Finsupp.sum_mapDomain_index
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun u _ => ?_
  have hc (v : Tuple.Over D T) :
      u.val.Compatible v.val ↔ v.val a = some (keyValue ha u) := by
    rw [← some_keyValue hb v, Option.some.injEq]
    exact (compatible_iff_keyValue_eq ha hb hST u v).trans eq_comm
  change (∑ v ∈ s.support, if u.val.Compatible v.val then r u * s v else 0) =
    r u * keyCounts hb s (keyValue ha u)
  rw [keyCounts_apply, Finset.mul_sum]
  simp_rw [hc, ← Finset.sum_filter]

/-- An attribute permutation that fixes the key preserves its histogram. -/
theorem keyCounts_rename (ha : a ∈ S) (f : Equiv.Perm A) (hf : f a = a)
    (hb : a ∈ S.map f.toEmbedding) (r : BagRelation D S) :
    keyCounts hb (rename f r) = keyCounts ha r := by
  rw [keyCounts_eq_mapDomain, keyCounts_eq_mapDomain, rename, Finsupp.embDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr rfl
  intro t _
  apply Option.some.inj
  rw [Function.comp_apply, some_keyValue, some_keyValue]
  have h : f.symm a = a := f.symm_apply_eq.mpr hf.symm
  change t.val (f.symm a) = t.val a
  rw [h]

/-- **Size of a bag self-join.** A copy that fixes the key and renames the other attributes
apart produces a natural join of size equal to the second moment of the key histogram. -/
theorem totalMultiplicity_selfJoin_eq_sum_keyCounts_sq (ha : a ∈ S) (f : Equiv.Perm A)
    (hf : f a = a) (hS : S ∩ S.map f.toEmbedding = {a}) (r : BagRelation D S) :
    totalMultiplicity (join r (rename f r)) =
      ∑ k ∈ (keyCounts ha r).support, keyCounts ha r k ^ 2 := by
  have hb : a ∈ S.map f.toEmbedding := Finset.mem_map.mpr ⟨a, ha, hf⟩
  rw [totalMultiplicity_join_eq_sum_keyCounts ha hb hS, keyCounts_rename ha f hf hb]
  simp only [pow_two]

end Join

/-- **Signed sketch of a bag's key histogram.** Count the bag's rows by key, then sum the
signs at supported keys, weighted by their multiplicities. -/
noncomputable def amsSketch {Ω : Type*} [DecidableEq A] (ha : a ∈ S) (r : BagRelation D S)
    (ε : D → Ω → ℝ) (ω : Ω) : ℝ :=
  (keyCounts ha r).sum fun k m => (m : ℝ) * ε k ω

section Expectation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ε : D → Ω → ℝ}
variable [DecidableEq A]

/-- **Unbiased shared-sign estimator for a bag join.** The expected product of the two
sketches, using the same measurable, fair, pairwise-independent signs, equals the true
bag multiplicity of the natural join on the sole shared key. -/
theorem integral_amsSketch_join (ha : a ∈ S) (hb : a ∈ T) (hST : S ∩ T = {a})
    (r : BagRelation D S) (s : BagRelation D T) (hmeas : ∀ k, Measurable (ε k))
    (hsign : ∀ k ω, ε k ω = 1 ∨ ε k ω = -1) (hmean : ∀ k, ∫ ω, ε k ω ∂μ = 0)
    (hind : Pairwise fun i j => IndepFun (ε i) (ε j) μ) :
    ∫ ω, amsSketch ha r ε ω * amsSketch hb s ε ω ∂μ =
      (totalMultiplicity (join r s) : ℝ) := by
  classical
  simp only [amsSketch, Finsupp.sum]
  rw [MathlibExt.Probability.Streaming.AMS.integral_weightedSum_mul _ _ _ _
    hmeas hsign hmean hind, totalMultiplicity_join_eq_sum_keyCounts ha hb hST, Nat.cast_sum]
  simp only [Nat.cast_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ (keyCounts hb s).support
  · simp [hk]
  · simp [hk, Finsupp.notMem_support_iff.mp hk]

end Expectation

end Cslib.Databases.BagRelation
