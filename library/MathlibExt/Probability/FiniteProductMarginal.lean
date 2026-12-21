/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Marginals and products of marginals on a finite product space

Coordinates are indexed by a finite type `ι`, and coordinate `i` takes values in a finite type
`X i`, so a point of the product space is a dependent function `x : ∀ i, X i`. A weight is a
function `p : (∀ i, X i) → R`; a probability distribution on the product space is a nonnegative
real weight of total mass `1`.

* `marginalAt s p x`: the total weight of the points that agree with `x` on the coordinates in
  `s`, that is, the marginal of `p` on the coordinates in `s`, evaluated at the restriction of
  `x` to `s`. `marginalAt_univ`: on all coordinates it is `p`; `marginalAt_empty`: on no
  coordinate it is the total mass of `p`.
* `marginalAt_mul`: if `f` depends only on the coordinates in `P` and `g` only on those in `Q`,
  every coordinate is in `P` or `Q`, and `P ∩ Q ⊆ U`, then the `U`-marginal of `f * g` is the
  product of the `(U ∪ Pᶜ)`-marginal of `f` and the `(U ∪ Qᶜ)`-marginal of `g`.
* `marginalAt_marginalAt`: if `s ∪ t` contains every coordinate, the `t`-marginal of the
  `s`-marginal is the `(s ∩ t)`-marginal.
* `marginalAt_prod_marginalAt`: for a finite family `𝒜` of pairwise disjoint sets of coordinates
  covering every coordinate, the `t`-marginal of the product `x ↦ ∏_{A ∈ 𝒜} marginalAt A p x` of
  the marginals of `p` on the blocks of `𝒜` is `∏_{A ∈ 𝒜} marginalAt (A ∩ t) p`. In particular
  (`sum_prod_marginalAt`) this product has total mass `(∑ p) ^ #𝒜`, so for a probability
  distribution `p` it is again a probability distribution, the product of the marginals of `p` on
  the blocks of `𝒜`.

The marginal is written as a finite sum, so that weights can be added and subtracted: signed
combinations of such products appear as linkage-disequilibrium operators in recombination models.
`MetaMathlibExt.FiniteWeight.marginal` is the corresponding notion for configurations with a
single alphabet, `x : V → α`; this file allows a different finite type at each coordinate, and
`marginalAt_mul` adapts the statement and the proof of `MetaMathlibExt.FiniteWeight.marginal_mul`
to it.
-/

@[expose] public section

namespace MathlibExt.Probability.FiniteProductMarginal

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {R : Type*}

section AddCommMonoid

variable [AddCommMonoid R]

/-- **Marginal on a set of coordinates.** Let `ι` be a finite type, let `X i` be a finite type
for every `i : ι`, and let `p` be an `R`-valued weight on the product `∀ i, X i`. For a finite set
`s` of coordinates and a point `x`, `marginalAt s p x` is
$$\sum_{y \,:\, y_i = x_i \text{ for all } i \in s} p(y),$$
the total weight of the points that agree with `x` on `s`. For a probability distribution `p`
this is the marginal distribution of `p` on the coordinates in `s`, evaluated at the restriction
of `x` to `s`. -/
def marginalAt (s : Finset ι) (p : (∀ i, X i) → R) (x : ∀ i, X i) : R :=
  ∑ y with ∀ i ∈ s, y i = x i, p y

-- The marginal on all coordinates is the weight itself.
theorem marginalAt_univ (p : (∀ i, X i) → R) : marginalAt univ p = p := by
  funext x
  rw [marginalAt, Finset.sum_eq_single_of_mem x (by simp)]
  intro y hy hyx
  simp only [mem_filter, mem_univ, true_and] at hy
  exact absurd (funext fun i => hy i trivial) hyx

-- The marginal on no coordinate is the total mass of the weight.
theorem marginalAt_empty (p : (∀ i, X i) → R) (x : ∀ i, X i) :
    marginalAt ∅ p x = ∑ y, p y := by
  simp [marginalAt]

-- The `s`-marginal at `x` depends only on the coordinates of `x` in `s`.
theorem dependsOn_marginalAt (s : Finset ι) (p : (∀ i, X i) → R) :
    DependsOn (marginalAt s p) (s : Set ι) := by
  intro x x' h
  simp only [marginalAt]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact forall₂_congr fun i hi => by rw [h i hi]

theorem marginalAt_add (s : Finset ι) (p q : (∀ i, X i) → R) :
    marginalAt s (p + q) = marginalAt s p + marginalAt s q := by
  funext x
  simp [marginalAt, sum_add_distrib]

theorem marginalAt_sum {κ : Type*} (s : Finset ι) (t : Finset κ) (p : κ → (∀ i, X i) → R) :
    marginalAt s (∑ c ∈ t, p c) = ∑ c ∈ t, marginalAt s (p c) := by
  funext x
  simp only [marginalAt, Finset.sum_apply]
  exact Finset.sum_comm

theorem marginalAt_smul {S : Type*} [Monoid S] [DistribMulAction S R] (s : Finset ι) (c : S)
    (p : (∀ i, X i) → R) : marginalAt s (c • p) = c • marginalAt s p := by
  funext x
  simp [marginalAt, Finset.smul_sum]

end AddCommMonoid

theorem marginalAt_sub [AddCommGroup R] (s : Finset ι) (p q : (∀ i, X i) → R) :
    marginalAt s (p - q) = marginalAt s p - marginalAt s q := by
  funext x
  simp [marginalAt, sum_sub_distrib]

theorem marginalAt_nonneg [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {p : (∀ i, X i) → R} (hp : ∀ x, 0 ≤ p x) (s : Finset ι) (x : ∀ i, X i) :
    0 ≤ marginalAt s p x :=
  Finset.sum_nonneg fun y _ => hp y

section CommSemiring

variable [CommSemiring R]

-- The statement and the proof (the same bijection and the same steps) are adapted from
-- `MetaMathlibExt.FiniteWeight.marginal_mul`, which is stated for a single alphabet.
/-- **Marginals of a product.** Let `f` depend only on the coordinates in `P` and `g` only on
those in `Q`, where every coordinate lies in `P` or in `Q`, and let `P ∩ Q ⊆ U`. Then for every
point `x`, the `U`-marginal of the pointwise product `f * g` at `x` is the `(U ∪ Pᶜ)`-marginal of
`f` at `x` times the `(U ∪ Qᶜ)`-marginal of `g` at `x` (adapted from
`MetaMathlibExt.FiniteWeight.marginal_mul`, which has a single alphabet). -/
theorem marginalAt_mul {f g : (∀ i, X i) → R} {P Q U : Finset ι}
    (hf : DependsOn f (P : Set ι)) (hg : DependsOn g (Q : Set ι)) (hPQ : ∀ i, i ∈ P ∨ i ∈ Q)
    (hU : P ∩ Q ⊆ U) (x : ∀ i, X i) :
    marginalAt U (f * g) x = marginalAt (U ∪ Pᶜ) f x * marginalAt (U ∪ Qᶜ) g x := by
  simp only [marginalAt]
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun y => (fun i => if i ∈ P then y i else x i,
      fun i => if i ∈ Q then y i else x i)) (fun z i => if i ∈ P then z.1 i else z.2 i)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_union, mem_compl]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hiP : i ∈ P
      · simp only [hiP, ↓reduceIte]
        exact hy i (hi.resolve_right (not_not.mpr hiP))
      · simp only [hiP, ↓reduceIte]
    · by_cases hiQ : i ∈ Q
      · simp only [hiQ, ↓reduceIte]
        exact hy i (hi.resolve_right (not_not.mpr hiQ))
      · simp only [hiQ, ↓reduceIte]
  · intro z hz
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_union, mem_compl] at hz
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    by_cases hiP : i ∈ P
    · simp only [hiP, ↓reduceIte]
      exact hz.1 i (Or.inl hi)
    · simp only [hiP, ↓reduceIte]
      exact hz.2 i (Or.inl hi)
  · intro y _
    funext i
    by_cases hiP : i ∈ P
    · simp [hiP]
    · simp [hiP, (hPQ i).resolve_left hiP]
  · intro z hz
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_union, mem_compl] at hz
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hiP : i ∈ P
      · simp [hiP]
      · simp only [hiP, ↓reduceIte]
        exact (hz.1 i (Or.inr hiP)).symm
    · by_cases hiQ : i ∈ Q
      · by_cases hiP : i ∈ P
        · simp only [hiQ, hiP, ↓reduceIte]
          rw [hz.1 i (Or.inl (hU (mem_inter.2 ⟨hiP, hiQ⟩))),
            hz.2 i (Or.inl (hU (mem_inter.2 ⟨hiP, hiQ⟩)))]
        · simp [hiQ, hiP]
      · simp only [hiQ, ↓reduceIte]
        exact (hz.2 i (Or.inr hiQ)).symm
  · intro y _
    simp only [Pi.mul_apply]
    congr 1
    · exact hf fun i hi => by simp [show i ∈ P from hi]
    · exact hg fun i hi => by simp [show i ∈ Q from hi]

/-- **Marginal of a marginal.** If every coordinate lies in `s` or in `t`, then the `t`-marginal
of the `s`-marginal of a weight `p` is the `(s ∩ t)`-marginal of `p`. -/
theorem marginalAt_marginalAt {s t : Finset ι} (hst : ∀ i, i ∈ s ∨ i ∈ t)
    (p : (∀ i, X i) → R) (x : ∀ i, X i) :
    marginalAt t (marginalAt s p) x = marginalAt (s ∩ t) p x := by
  simp only [marginalAt]
  rw [Finset.sum_comm' (t' := univ.filter fun z : ∀ i, X i => ∀ i ∈ s ∩ t, z i = x i)
    (s' := fun z => {fun i => if i ∈ t then x i else z i})]
  · refine Finset.sum_congr rfl fun z _ => by simp
  · intro y z
    simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_inter]
    constructor
    · rintro ⟨hy, hz⟩
      refine ⟨funext fun i => ?_, fun i hi => (hz i hi.1).trans (hy i hi.2)⟩
      by_cases hit : i ∈ t
      · simp [hit, hy i hit]
      · simp [hit, hz i ((hst i).resolve_right hit)]
    · rintro ⟨rfl, hz⟩
      refine ⟨fun i hi => by simp [hi], fun i hi => ?_⟩
      by_cases hit : i ∈ t
      · simp [hit, hz i ⟨hi, hit⟩]
      · simp [hit]

-- The marginal of the constant weight `1` on all coordinates is `1`.
private theorem marginalAt_univ_one (x : ∀ i, X i) :
    marginalAt univ (fun _ : ∀ i, X i => (1 : R)) x = 1 := by
  rw [marginalAt_univ]

-- Marginals of a product of block marginals, over the coordinates the blocks cover.
private theorem marginalAt_prod_aux (p : (∀ i, X i) → R) (x : ∀ i, X i) :
    ∀ (𝒜 : Finset (Finset ι)), (𝒜 : Set (Finset ι)).PairwiseDisjoint id →
      ∀ t : Finset ι, marginalAt (t ∪ (𝒜.biUnion id)ᶜ) (fun y => ∏ A ∈ 𝒜, marginalAt A p y) x =
        ∏ A ∈ 𝒜, marginalAt (A ∩ t) p x := by
  intro 𝒜
  induction 𝒜 using Finset.induction_on with
  | empty =>
    intro _ t
    simp only [biUnion_empty, compl_empty, prod_empty]
    rw [Finset.union_eq_right.2 (subset_univ t)]
    exact marginalAt_univ_one x
  | insert A 𝒬 hA ih =>
    intro hdisj t
    have hdisj' : (𝒬 : Set (Finset ι)).PairwiseDisjoint id :=
      hdisj.subset (by simp)
    have hAQ : ∀ B ∈ 𝒬, Disjoint A B := fun B hB =>
      hdisj (by simp) (by simp [hB]) (fun h => hA (h ▸ hB))
    set U := 𝒬.biUnion id with hU
    have hAU : Disjoint A U := by
      rw [hU, disjoint_biUnion_right]
      exact hAQ
    have hfun : (fun y => ∏ B ∈ insert A 𝒬, marginalAt B p y) =
        marginalAt A p * fun y => ∏ B ∈ 𝒬, marginalAt B p y := by
      funext y
      simp [prod_insert hA]
    have hg : DependsOn (fun y => ∏ B ∈ 𝒬, marginalAt B p y) ((Aᶜ : Finset ι) : Set ι) := by
      intro y y' h
      refine Finset.prod_congr rfl fun B hB => dependsOn_marginalAt B p fun i hi => h i ?_
      simp only [coe_compl, Set.mem_compl_iff, mem_coe]
      exact fun hiA => disjoint_left.1 (hAQ B hB) hiA hi
    rw [hfun, marginalAt_mul (dependsOn_marginalAt A p) hg (fun i => em' _ |>.symm.imp id
      (fun h => by simpa using h)) (by simp) x, prod_insert hA]
    congr 1
    · have h1 : t ∪ ((insert A 𝒬).biUnion id)ᶜ ∪ Aᶜ = t ∪ Aᶜ := by
        ext i
        simp only [mem_union, mem_compl, mem_biUnion, mem_insert, id]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr fun hiA => h ⟨A, Or.inl rfl, hiA⟩
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      rw [h1, marginalAt_marginalAt (fun i => (em (i ∈ A)).imp id fun h => by simp [h])]
      congr 1
      ext i
      simp only [mem_inter, mem_union, mem_compl]
      tauto
    · have h2 : t ∪ ((insert A 𝒬).biUnion id)ᶜ ∪ Aᶜᶜ = t ∪ Uᶜ := by
        ext i
        simp only [mem_union, mem_compl, mem_biUnion, mem_insert, id, compl_compl, hU]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr fun ⟨B, hB, hiB⟩ => h ⟨B, Or.inr hB, hiB⟩
          · exact Or.inr fun ⟨B, hB, hiB⟩ => disjoint_left.1 (hAQ B hB) h hiB
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · by_cases hiA : i ∈ A
            · exact Or.inr hiA
            · exact Or.inl (Or.inr fun ⟨B, hB, hiB⟩ => hB.elim (fun e => hiA (e ▸ hiB))
                fun hB' => h ⟨B, hB', hiB⟩)
      rw [h2]
      exact ih hdisj' t

/-- **Marginals of a product of block marginals.** Let `𝒜` be a finite family of pairwise
disjoint sets of coordinates such that every coordinate lies in some block of `𝒜`, and let `p`
be a weight. Then for every set `t` of coordinates and every point `x`, the `t`-marginal of the
weight `y ↦ ∏_{A ∈ 𝒜} marginalAt A p y` at `x` is `∏_{A ∈ 𝒜} marginalAt (A ∩ t) p x`. -/
theorem marginalAt_prod_marginalAt {𝒜 : Finset (Finset ι)}
    (hdisj : (𝒜 : Set (Finset ι)).PairwiseDisjoint id) (hcover : ∀ i, ∃ A ∈ 𝒜, i ∈ A)
    (p : (∀ i, X i) → R) (t : Finset ι) (x : ∀ i, X i) :
    marginalAt t (fun y => ∏ A ∈ 𝒜, marginalAt A p y) x = ∏ A ∈ 𝒜, marginalAt (A ∩ t) p x := by
  have h := marginalAt_prod_aux p x 𝒜 hdisj t
  have hU : (𝒜.biUnion id)ᶜ = ∅ := by
    ext i
    obtain ⟨A, hA, hiA⟩ := hcover i
    simp only [mem_compl, mem_biUnion, id, notMem_empty, iff_false, not_not]
    exact ⟨A, hA, hiA⟩
  rwa [hU, union_empty] at h

/-- **Total mass of a product of block marginals.** For a finite family `𝒜` of pairwise disjoint
sets of coordinates covering every coordinate and a weight `p`, the weight
`x ↦ ∏_{A ∈ 𝒜} marginalAt A p x` has total mass `(∑ p) ^ #𝒜`. -/
theorem sum_prod_marginalAt {𝒜 : Finset (Finset ι)}
    (hdisj : (𝒜 : Set (Finset ι)).PairwiseDisjoint id) (hcover : ∀ i, ∃ A ∈ 𝒜, i ∈ A)
    (p : (∀ i, X i) → R) :
    ∑ x, ∏ A ∈ 𝒜, marginalAt A p x = (∑ y, p y) ^ #𝒜 := by
  rcases isEmpty_or_nonempty (∀ i, X i) with hX | hX
  · obtain ⟨i, hi⟩ := isEmpty_pi.1 hX
    obtain ⟨A, hA, -⟩ := hcover i
    have hcard : #𝒜 ≠ 0 := card_ne_zero.2 ⟨A, hA⟩
    simp [hcard]
  inhabit (∀ i, X i)
  have h := marginalAt_prod_marginalAt hdisj hcover p ∅ default
  rw [marginalAt_empty] at h
  rw [h]
  simp [marginalAt_empty, prod_const]

end CommSemiring

end MathlibExt.Probability.FiniteProductMarginal
