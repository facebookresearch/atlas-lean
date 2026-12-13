/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import MathlibExt.Probability.IIDRepeatProbability
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cyclic core of an independent-successor random mapping

Every vertex independently chooses an image with the same law. For a fixed vertex set $U$,
its internal cyclic core is the largest subset on which the map is a permutation. Specifying
the core $S$ means specifying a permutation on $S$ and excluding all cycles in $U\setminus S$;
these two events depend on disjoint rows. This decomposition gives the Burtin–Ross identity
for acyclicity and the full cyclic-set law, including for nonuniform and zero atom masses.

Grouping by size identifies the tails of the cyclic count with distinct-draw probabilities:
this is about *all* components, not the first repeat along one orbit. The uniform law maximizes
every tail. On $N$ uniform vertices, the scaled count has limiting survival function
$e^{-x^2/2}$ for $x\ge0$. A finite additive error estimate relates the birthday product to its
exponential approximation.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors’ PDF, §21.2,
Lemma 21.7 and Theorem 21.8, pp. 485–487. They attribute the acyclicity result to Burtin and
Ross and its partition proof and the count law to Jaworski. The global Rayleigh consequence
and finite error estimate here are deduced from the exact law.
-/

noncomputable section
open Finset MeasureTheory Function Filter Real ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace MathlibExt.Probability.RandomMappingCore
variable {V : Type*} [DecidableEq V]

/-- **Cyclic core inside a set.** The union of all subsets of $U$ on which the sampled
map acts as a permutation. Only cycles staying entirely in $U$ contribute; an orbit
that leaves and later returns need not give a cycle of the induced digraph.

Source: Frieze and Karoński, *Introduction to Random Graphs*,
[§21.2, Lemma 21.7, pp. 485–486](https://www.math.cmu.edu/~af1p/Book.pdf#page=495). -/
@[expose] public def core (f : V → V) (U : Finset V) : Finset V :=
  (U.powerset.filter fun S ↦ S.image f = S).biUnion id

private lemma mem_core {f : V → V} {U : Finset V} {x : V} :
    x ∈ core f U ↔ ∃ S ⊆ U, S.image f = S ∧ x ∈ S := by simp [core, and_assoc]

private lemma sub_core {f : V → V} {S U : Finset V} (le : S ⊆ U) (e : S.image f = S) :
    S ⊆ core f U :=
  fun _ hx ↦ mem_core.mpr ⟨S, le, e, hx⟩
private lemma core_sub (f : V → V) (U : Finset V) : core f U ⊆ U := by
  intro x hx; obtain ⟨S, le, _, h⟩ := mem_core.mp hx; exact le h
private lemma core_image (f : V → V) (U : Finset V) : (core f U).image f = core f U := by
  unfold core; rw [biUnion_image]; apply biUnion_congr rfl; intro S h; exact (mem_filter.mp h).2

private lemma decompose {f : V → V} {U S : Finset V} (sub : S ⊆ U) :
    core f U = S ↔ S.image f = S ∧ core f (U \ S) = ∅ := by
  constructor
  · intro e; have inv := core_image f U; rw [e] at inv; refine ⟨inv, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr; intro x hx
    have ⟨A, le, hA, xa⟩ := mem_core.mp hx
    have h := sub_core (le.trans sdiff_subset) hA xa
    rw [e] at h; exact (mem_sdiff.mp (le xa)).2 h
  · rintro ⟨inv, z⟩; have inside := sub_core sub inv; apply Subset.antisymm _ inside
    let C := core f U
    have ci : C.image f = C := core_image ..
    have rest : (C \ S).image f = C \ S := by
      rw [image_sdiff_of_injOn (injOn_of_card_image_eq (congrArg card ci)) inside, ci, inv]
    have le : C \ S ⊆ U \ S := fun x hx ↦
      mem_sdiff.mpr ⟨core_sub f U (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have empty := sub_core le rest; rw [z] at empty
    exact sdiff_eq_empty_iff_subset.mp (subset_empty.mp empty)

variable [Fintype V]

/-- **The full core is exactly the periodic points.** Membership requires a positive
iterate of the same mapping to return to the vertex, not merely an eventual repeat.

Source: the cyclic vertices of Frieze and Karoński,
[§21.2, Thm. 21.8, p. 487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497),
identified here with Mathlib's `Function.periodicPts`. -/
public theorem core_univ (f : V → V) : (core f univ : Set V) = periodicPts f := by
  classical
  let A := (periodicPts f).toFinset
  have e : A.image f = A := (image_eq_iff_bijOn_of_card le_rfl).mpr
    (by simpa [A] using bijOn_periodicPts f)
  apply Set.Subset.antisymm _ (by simpa [A] using sub_core (subset_univ A) e)
  intro x hx; obtain ⟨T, _, eq, hx⟩ := mem_core.mp hx
  have bij := (image_eq_iff_bijOn_of_card le_rfl).mp eq
  let g (x : T) : T := ⟨f x, bij.mapsTo x.2⟩
  have inj : Injective g := fun a b h ↦ Subtype.ext (bij.injOn a.2 b.2 (congrArg Subtype.val h))
  have sem : Semiconj (Subtype.val : T → V) g f := fun _ ↦ rfl
  exact sem.mapsTo_periodicPts (inj.mem_periodicPts ⟨x, hx⟩)

omit [Fintype V] in
private lemma local_core (f g : V → V) (U : Finset V) (h : ∀ i ∈ U, f i = g i) :
    core f U = core g U := by
  ext x; simp only [mem_core]; apply exists_congr; intro S; by_cases hs : S ⊆ U
  · rw [Finset.image_congr (fun i hi ↦ h i (hs hi))]
  · simp [hs]

variable [MeasurableSpace V] [MeasurableSingletonClass V] (μ : Measure V) [IsProbabilityMeasure μ]
local notation "M" => Measure.pi (fun _ : V ↦ μ)

private def cylinder {S : Finset V} (σ : Equiv.Perm S) : Set (V → V) := {f | ∀ i : S, f i = σ i}
omit [MeasurableSingletonClass V] [DecidableEq V] in
private lemma cyl_mass {S : Finset V} (σ : Equiv.Perm S) :
    (M).real (cylinder σ) = ∏ x ∈ S, μ.real {x} := by
  classical
  let A (x : V) : Set V := if h : x ∈ S then {(σ ⟨x, h⟩).val} else Set.univ
  have e : cylinder σ = (S : Set V).pi A := by
    ext f; simp only [cylinder, Set.mem_ofPred_eq, Set.mem_pi, mem_coe, Subtype.forall, A]
    constructor <;> intro h i hi <;> simpa [hi] using h i hi
  rw [e, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod, ← prod_attach]
  have a (x : S) : (μ (A x.val)).toReal = μ.real {((σ x):V)} := by simp [A, x.2, measureReal_def]
  simp_rw [a]; rw [attach_eq_univ]
  exact (Equiv.prod_comp σ (fun x : S ↦ μ.real {x.val})).trans
    (by simpa using prod_attach S (fun x ↦ μ.real {x}))

private lemma perm_mass (S : Finset V) :
    (M).real {f : V → V | S.image f = S} = S.card.factorial * ∏ i ∈ S, μ.real {i} := by
  classical
  have e : {f : V → V | S.image f = S} = ⋃ σ : Equiv.Perm S, cylinder σ := by
    ext f; constructor
    · intro h; have b := (image_eq_iff_bijOn_of_card le_rfl).mp (show S.image f = S from h)
      exact Set.mem_iUnion.mpr ⟨b.equiv _, fun _ ↦ rfl⟩
    · intro h; obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp h; ext y; constructor
      · intro hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact (hσ ⟨x, hx⟩ ▸ (σ ⟨x, hx⟩).2)
      · intro hy; let x := σ.symm ⟨y, hy⟩
        exact mem_image.mpr ⟨x, x.2, (hσ x).trans (congrArg Subtype.val (σ.apply_symm_apply _))⟩
  rw [e, measureReal_iUnion_fintype]; swap
  · intro σ τ ne; apply Set.disjoint_left.mpr; intro f hs ht
    exact ne (Equiv.ext fun x ↦ Subtype.ext ((hs x).symm.trans (ht x)))
  · simp [cyl_mass, Fintype.card_perm, Fintype.card_coe]
  exact fun _ ↦ (Set.toFinite _).measurableSet

private lemma core_mass_split (U S : Finset V) (le : S ⊆ U) :
    (M).real {f | core f U = S} =
      (S.card.factorial * ∏ i ∈ S, μ.real {i}) * (M).real {f | core f (U \ S) = ∅} := by
  classical
  let D := U \ S
  have ind : iIndepFun (fun i (f : V → V) ↦ f i) M :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have ij := ind.indepFun_finset S D disjoint_sdiff_self_right (fun i ↦ measurable_pi_apply i)
  let perm (v : S → V) := S.attach.image v = S
  let forest (v : D → V) := core (fun x ↦ if h : x ∈ D then v ⟨x, h⟩ else x) D = ∅
  let L := (fun (f : V → V) (i : S) ↦ f i) ⁻¹' {v | perm v}
  let R := (fun (f : V → V) (i : D) ↦ f i) ⁻¹' {v | forest v}
  have l : L = {f : V → V | S.image f = S} := by
    ext f; change S.attach.image (fun i ↦ f i.val) = S ↔ _
    have eq : S.attach.image (fun i ↦ f i.val) = S.image f := by ext; simp
    rw [eq]; rfl
  have r : R = {f : V → V | core f D = ∅} := by
    ext f; change (core _ D = ∅) ↔ _; rw [local_core _ f D (fun x hx ↦ by simp [hx])]; rfl
  have both : {f | core f U = S} = L ∩ R := by rw [l, r]; ext; exact decompose le
  rw [both, measureReal_def,
    ij.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
      (Set.toFinite _).measurableSet,
    ENNReal.toReal_mul]
  change (M).real L * (M).real R = _; rw [l, r, perm_mass]

private def weight (p : V → ℝ) (S : Finset V) : ℝ := S.card.factorial * ∏ i ∈ S, p i
private def prefixMass (p : V → ℝ) (U : Finset V) (k : ℕ) : ℝ := ∑ S ∈ U.powersetCard k, weight p S

-- Extend a distinct k-prefix by one new element. Each (k+1)-set has k+1 choices
-- for the last element. This identity does not use positivity or normalization.
omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma extend (p : V → ℝ) (U : Finset V) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, weight p S * (∑ x ∈ U \ S, p x) = prefixMass p U (k + 1) := by
  classical
  let A := U.powersetCard k; let B := U.powersetCard (k + 1)
  let w (S : Finset V) := ∏ i ∈ S, p i
  have bij (x : V) (hx : x ∈ U) : (∑ S ∈ A with x ∉ S, w S * p x) = ∑ T ∈ B with x ∈ T, w T := by
    refine sum_bij' (fun S _ ↦ insert x S) (fun T _ ↦ T.erase x) ?_ ?_ ?_ ?_ ?_
    · intro S hs; obtain ⟨hS, hxS⟩ := mem_filter.mp hs; obtain ⟨sub, card⟩ := mem_powersetCard.mp hS
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx sub,
        by rw [card_insert_of_notMem hxS, card]⟩, mem_insert_self ..⟩
    · intro T hT; obtain ⟨ht, hxT⟩ := mem_filter.mp hT; obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans sub,
        by simp [card_erase_of_mem hxT, card]⟩, by simp⟩
    · intro S hs; exact erase_insert (mem_filter.mp hs).2
    · intro T ht; exact insert_erase (mem_filter.mp ht).2
    · intro S hs; simp [w, prod_insert (mem_filter.mp hs).2, mul_comm]
  have eq : (∑ S ∈ A, w S * (∑ x ∈ U \ S, p x)) = ∑ T ∈ B, (k + 1 : ℕ) * w T := by
    calc _ = ∑ S ∈ A, ∑ x ∈ U, if x ∉ S then w S * p x else 0 := by
           apply sum_congr rfl; intro S _; rw [← sum_filter, ← sdiff_eq_filter, mul_sum]
         _ = ∑ x ∈ U, ∑ S ∈ A with x ∉ S, w S * p x := by rw [sum_comm]; simp_rw [sum_filter]
         _ = ∑ x ∈ U, ∑ T ∈ B with x ∈ T, w T := sum_congr rfl bij
         _ = ∑ T ∈ B, ∑ x ∈ U with x ∈ T, w T := by simp_rw [sum_filter]; rw [sum_comm]
         _ = _ := by
           apply sum_congr rfl; intro T ht; obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
           rw [filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul, card]
  calc _ = (k.factorial : ℝ) * ∑ S ∈ A, w S * (∑ x ∈ U \ S, p x) := by
         rw [mul_sum]; apply sum_congr rfl; intro S hs
         simp [weight, w, (mem_powersetCard.mp hs).2, mul_assoc]
       _ = _ := by
         rw [eq, mul_sum]; apply sum_congr rfl; intro T ht
         simp [weight, w, (mem_powersetCard.mp ht).2, Nat.factorial_succ]; ring

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma layer (p : V → ℝ) (U : Finset V) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, weight p S * (1 - ∑ i ∈ U \ S, p i) =
      prefixMass p U k - prefixMass p U (k + 1) := by
  simp_rw [mul_sub, mul_one, sum_sub_distrib, extend]; rfl

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma normalize (p : V → ℝ) (U : Finset V) :
    ∑ S ∈ U.powerset, weight p S * (1 - ∑ i ∈ U \ S, p i) = 1 := by
  rw [sum_powerset]; simp_rw [layer]
  rw [sum_range_sub',
    show prefixMass p U 0 = 1 by simp [prefixMass, weight],
    show prefixMass p U (U.card + 1) = 0
      by simp [prefixMass, powersetCard_eq_empty.mpr (by omega : U.card < U.card + 1)]]; ring

/-- **Burtin–Ross acyclicity identity.** If successors are independent with common law
$\mu$, the probability of no directed cycle lying entirely in $U$ is the one-draw
mass outside $U$. Self-loops count as cycles; zero masses are allowed.

Source: Frieze and Karoński,
[§21.2, Lemma 21.7, pp. 485–486](https://www.math.cmu.edu/~af1p/Book.pdf#page=495),
crediting Burtin and Ross and giving Jaworski's partition proof. -/
public theorem acyclic_probability (U : Finset V) :
    (M).real {f | core f U = ∅} = 1 - ∑ i ∈ U, μ.real {i} := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    let mass (S : Finset V) := (M).real {f | core f U = S}
    have partition : ⋃ S ∈ U.powerset, {f : V → V | core f U = S} = Set.univ := by
      apply Set.eq_univ_of_forall; intro f
      exact Set.mem_biUnion (mem_powerset.mpr (core_sub f U)) rfl
    have prob : ∑ S ∈ U.powerset, mass S = 1 := by
      rw [← probReal_univ (μ := M), ← partition, measureReal_biUnion_finset]
      · intro S _ T _ ne; exact Set.disjoint_left.mpr fun _ a b ↦ ne (a.symm.trans b)
      · exact fun _ _ ↦ (Set.toFinite _).measurableSet
    have e := normalize (fun i ↦ μ.real {i}) U
    rw [← sum_erase_add _ _ (show ∅ ∈ U.powerset by simp)] at prob e
    have eq : (∑ S ∈ U.powerset.erase ∅, mass S) =
        ∑ S ∈ U.powerset.erase ∅, weight (fun i ↦ μ.real {i}) S *
          (1 - ∑ i ∈ U \ S, μ.real {i}) := by
      apply sum_congr rfl; intro S hs
      have ss := mem_powerset.mp (mem_of_mem_erase hs)
      have sn := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs)
      have lt : U \ S ⊂ U := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, by
          obtain ⟨i, hi⟩ := sn
          intro h; exact (mem_sdiff.mp (h.symm ▸ ss hi : i ∈ U \ S)).2 hi⟩
      dsimp [mass]; rw [core_mass_split μ U S ss, ih _ lt]; rfl
    rw [eq] at prob; have w0 : weight (fun i ↦ μ.real {i}) ∅ = 1 := by simp [weight]
    rw [w0, one_mul, sdiff_empty] at e; change mass ∅ = _; linarith

/-- **Law of the whole cyclic vertex set.** On a finite vertex set, let each vertex choose its
successor independently with the same law $\mu$. For any subset $S$, the probability that the
periodic points are exactly $S$ is $|S|!\,(\prod_{i\in S}p_i)\sum_{i\in S}p_i$, where
$p_i=\mu\{i\}$.

Source: Frieze and Karoński,
[§21.2, Lemma 21.7 and Thm. 21.8, pp. 485–487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497);
the set form follows by retaining the actual cyclic set in Jaworski's count. -/
public theorem exact_set (S : Finset V) :
    (M).real {f | core f univ = S} =
      (S.card.factorial * ∏ i ∈ S, μ.real {i}) * (∑ i ∈ S, μ.real {i}) := by
  rw [core_mass_split μ univ S (subset_univ _), acyclic_probability]
  have total : ∑ i : V, μ.real {i} = 1 := by rw [sum_measureReal_singleton]; simp
  have e := sum_sdiff (f := fun i ↦ μ.real {i}) (subset_univ S)
  rw [total] at e; congr 1; linarith

private lemma layer_probability (U : Finset V) (k : ℕ) :
    (M).real {f | (core f U).card = k} =
      prefixMass (fun x ↦ μ.real {x}) U k - prefixMass (fun x ↦ μ.real {x}) U (k + 1) := by
  classical
  have eq : {f : V → V | (core f U).card = k} = ⋃ S ∈ U.powersetCard k, {f | core f U = S} := by
    ext f; constructor
    · intro h; exact Set.mem_biUnion (mem_powersetCard.mpr ⟨core_sub f U, h⟩) rfl
    · intro h; obtain ⟨S, hs, e⟩ := Set.mem_iUnion₂.mp h
      change (core f U).card = k; rw [show core f U = S from e]
      exact (mem_powersetCard.mp hs).2
  rw [eq, measureReal_biUnion_finset]; swap
  · intro S _ T _ ne; exact Set.disjoint_left.mpr fun _ a b ↦ ne (a.symm.trans b)
  · rw [← layer]; exact sum_congr rfl fun S hs ↦ by
      rw [core_mass_split μ U S (mem_powersetCard.mp hs).1, acyclic_probability]; rfl
  exact fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma tail_probability (U : Finset V) (k : ℕ) :
    (M).real {f | k ≤ (core f U).card} = prefixMass (fun x ↦ μ.real {x}) U k := by
  induction k with
  | zero => simp [prefixMass, weight]
  | succ k ih =>
    have partition : {f : V → V | k ≤ (core f U).card} =
        {f | (core f U).card = k} ∪ {f | k + 1 ≤ (core f U).card} := by
      ext f; simp; omega
    rw [partition, measureReal_union] at ih
    · linarith [layer_probability μ U k]
    · exact Set.disjoint_left.mpr (fun f he hl ↦ by
        change (core f U).card = k at he
        change k + 1 ≤ (core f U).card at hl; omega)
    · exact (Set.toFinite _).measurableSet

/-- **Jaworski's tail law for the number of cyclic vertices.** On a finite vertex set, choose each
successor independently from the same law. For any vertex subset $U$ and natural number $k$, the
probability that at least $k$ vertices belong to cycles entirely inside $U$ is $k!$ times the
degree-$k$ elementary symmetric sum of the atom masses on $U$. This includes $k=0$ and $k>|U|$ by
the empty-product and empty-sum conventions.

Source: Frieze and Karoński,
[§21.2, Thm. 21.8, p. 487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497)
(Jaworski); the induced-set version follows here by the same partition as Lemma 21.7. -/
public theorem cyclic_tail (U : Finset V) (k : ℕ) : (M).real {f | k ≤ (core f U).card} =
    (k.factorial : ℝ) * ∑ S ∈ U.powersetCard k, ∏ x ∈ S, μ.real {x} := by
  rw [tail_probability, prefixMass, mul_sum]; apply sum_congr rfl; intro S hs
  rw [weight, (mem_powersetCard.mp hs).2]

private lemma distinct_tail (k : ℕ) : (M).real {f | k ≤ (core f univ).card} =
    (μ.toPMF.iidDistinctProbability k).toReal := by
  rw [cyclic_tail, PMF.toReal_iidDistinctProbability]; rfl

/-- **Birthday interpretation.** Suppose each vertex of a finite set chooses its successor
independently from the same law. For every natural number $k$, the probability that at least $k$
vertices are periodic equals the probability that $k$ independent draws from that law are all
distinct. This is an equality of probabilities, not a coupling tracing an orbit from a fixed
start.

Source: obtained here from Jaworski's cyclic-count formula in Frieze and Karoński,
[§21.2, Thm. 21.8, p. 487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497),
using the existing grouping of distinct tuples by their image. -/
public theorem birthday_tail (k : ℕ) : (M).real {f | k ≤ (core f univ).card} =
    (Measure.pi (fun _ : Fin k ↦ μ)).real {g : Fin k → V | Injective g} := by
  classical
  have law : (μ.toPMF.iidTuple k).toMeasure = Measure.pi (fun _ : Fin k ↦ μ) := by
    apply Measure.ext_of_singleton; intro g
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.iidTuple_apply,
      Measure.pi_singleton]; rfl
  rw [distinct_tail, ← law, measureReal_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet]
  rw [PMF.iidDistinctProbability_eq_sum, PMF.toOuterMeasure_apply_fintype, sum_filter]
  apply congrArg ENNReal.toReal; apply sum_congr rfl; intro g _
  by_cases h : Injective g <;> simp [Set.indicator, h]

/-- **Uniform successors maximize cyclic-count tails.** Let the vertices of a nonempty finite set
$V$ choose their successors independently from a common law. For each natural number $k$, the
probability that at least $k$ vertices are periodic is at most $(|V|)_k/|V|^k$, the tail for
uniform successors (see `uniform_tail`). Here $(|V|)_k$ is the falling factorial.

Source: derived here by combining Jaworski's formula in Frieze and Karoński,
[§21.2, Thm. 21.8](https://www.math.cmu.edu/~af1p/Book.pdf#page=497), with the uniform
extremal theorem for finite i.i.d. samples. -/
public theorem uniform_maximizes [Nonempty V] (k : ℕ) : (M).real {f | k ≤ (core f univ).card} ≤
    ((Fintype.card V).descFactorial k : ℝ) / (Fintype.card V : ℝ) ^ k := by
  rw [distinct_tail]
  have le := (PMF.iidRepeatProbability_uniform_minimizes V μ.toPMF k).1
  have finite : ((Fintype.card V).descFactorial k : ℝ≥0∞) / (Fintype.card V : ℝ≥0∞) ^ k ≠ ⊤ := by
    exact ENNReal.div_ne_top (by finiteness)
      (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero))
  simpa [ENNReal.toReal_div] using ENNReal.toReal_mono finite le

/-- **Exact uniform cyclic-count tail.** Let each of $n>0$ vertices independently choose its
successor uniformly among all $n$ vertices. For every natural number $k$, the probability of at
least $k$ periodic vertices is $(n)_k/n^k$, where $(n)_k$ is the falling factorial. In particular
it vanishes for $k>n$.

Source: uniform specialization of Frieze and Karoński,
[§21.2, Thm. 21.8, p. 487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497). -/
public theorem uniform_tail [Nonempty V] (k : ℕ) :
    (Measure.pi (fun _ : V ↦ (PMF.uniformFintype V).toMeasure)).real {f | k ≤ (core f univ).card} =
      ((Fintype.card V).descFactorial k : ℝ) / (Fintype.card V : ℝ) ^ k := by
  rw [distinct_tail, PMF.toMeasure_toPMF, PMF.iidDistinctProbability_uniformFintype]
  simp [ENNReal.toReal_div]

private lemma one_factor {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ exp (-u) - (1 - u) ∧ exp (-u) - (1 - u) ≤ u ^ 2 := by
  have l := Real.add_one_le_exp (-u)
  have h : 1 + u ≤ exp u := by linarith [Real.add_one_le_exp u]
  have e : exp (-u) ≤ 1 / (1 + u) := by rw [exp_neg, one_div]; exact inv_anti₀ (by linarith) h
  constructor
  · linarith
  · suffices 1 / (1 + u) ≤ u ^ 2 + (1 - u) by linarith
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hu 3]

private lemma sum_ratio (n k : ℕ) :
    (∑ j ∈ range k, (j : ℝ) / n) = (k : ℝ) * ((k : ℝ) - 1) / (2 * n) := by
  cases k with
  | zero => simp
  | succ k =>
    have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_range_id_mul_two (k + 1))
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one] at h
    rw [← sum_div]; push_cast; linear_combination (1 / (2 * (n : ℝ))) * h

private lemma product_error (n k : ℕ) (np : 0 < n) (le : k ≤ n) :
    let u (i : ℕ) := (i : ℝ) / n
    let d := exp (-(∑ i ∈ range k, u i)) - ∏ i ∈ range k, (1 - u i)
    0 ≤ d ∧ d ≤ ∑ i ∈ range k, (u i) ^ 2 := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have bound := ih (by omega)
    let a := (k : ℝ) / n; let v := 1 - a
    let E := exp (-(∑ j ∈ range k, (j : ℝ) / n))
    let B := ∏ j ∈ range k, (1 - (j : ℝ) / n)
    have ap : 0 ≤ a := by dsimp [a]; positivity
    have v0 : 0 ≤ v := by
      dsimp [v, a]; rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (show k ≤ n by omega)
    have v1 : v ≤ 1 := by dsimp [v]; linarith
    have E1 : E ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ ↦ by positivity))
    have fac := one_factor ap
    rw [sum_range_succ, neg_add, exp_add, prod_range_succ, sum_range_succ]
    change 0 ≤ E * exp (-a) - B * v ∧ E * exp (-a) - B * v ≤ _
    have eq : E * exp (-a) - B * v = E * (exp (-a) - v) + (E - B) * v := by ring
    rw [eq]; refine ⟨add_nonneg (mul_nonneg (exp_pos _).le fac.1) (mul_nonneg bound.1 v0), ?_⟩
    have h1 : E * (exp (-a) - v) ≤ a ^ 2 := by simpa using mul_le_mul E1 fac.2 fac.1 zero_le_one
    have h2 : (E - B) * v ≤ (∑ i ∈ range k, ((i : ℝ) / n) ^ 2) := by
      exact (mul_le_mul_of_nonneg_left v1 bound.1).trans (by simpa using bound.2)
    exact (add_le_add h1 h2).trans_eq (add_comm ..)

/-- **Finite uniform birthday approximation.** Let each of $N>0$ vertices choose its successor
independently and uniformly. For a natural number $k\le N$, the probability of at least $k$
periodic vertices is no greater than $\exp(-k(k-1)/(2N))$, and the difference is at most
$k^3/N^2$.

Source: elementary error estimate proved here from the uniform specialization of
Frieze and Karoński, [§21.2, Thm. 21.8](https://www.math.cmu.edu/~af1p/Book.pdf#page=497). -/
public theorem uniform_error [Nonempty V] (k : ℕ) (le : k ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let err := exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * N))) -
      (Measure.pi (fun _ : V ↦ (PMF.uniformFintype V).toMeasure)).real {f | k ≤ (core f univ).card}
    0 ≤ err ∧ err ≤ (k : ℝ) ^ 3 / N ^ 2 := by
  intro N err; dsimp only [err, N]; rw [uniform_tail, ← sum_ratio]
  have eq : ((Fintype.card V).descFactorial k : ℝ) / (Fintype.card V : ℝ) ^ k =
      ∏ j ∈ range k, (1 - (j : ℝ) / Fintype.card V) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (Fintype.card V : ℝ) ^ k = ∏ _j ∈ range k, (Fintype.card V : ℝ) by simp,
      ← prod_div_distrib]
    apply prod_congr rfl; intro j hj; rw [Nat.cast_sub ((mem_range.mp hj).le.trans le)]; field_simp
  rw [eq]; obtain ⟨lo, hi⟩ := product_error (Fintype.card V) k Fintype.card_pos le
  refine ⟨lo, hi.trans ?_⟩
  calc _ ≤ ∑ _j ∈ range k, ((k : ℝ) / Fintype.card V) ^ 2 := by
         apply sum_le_sum; intro i hi
         change ((i : ℝ) / Fintype.card V) ^ 2 ≤ _; gcongr; exact_mod_cast (mem_range.mp hi).le
       _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private abbrev uniformMap (n : ℕ) :=
  Measure.pi (fun _ : Fin (n + 1) ↦ (PMF.uniformFintype (Fin (n + 1))).toMeasure)

/-- **Rayleigh tail for the whole uniform cyclic core.** Let each of $N>0$ vertices choose its
successor independently and uniformly. For each real $x\ge0$, as $N$ tends to infinity, the
probability that the total number of periodic vertices divided by $\sqrt N$ is strictly greater
than $x$ tends to $e^{-x^2/2}$.

Source: the Rayleigh consequence derived here from the exact cyclic-count law of
Frieze and Karoński,
[§21.2, Thm. 21.8, p. 487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497). -/
public theorem rayleigh_tail (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin (n + 1) ↦ (PMF.uniformFintype (Fin (n + 1))).toMeasure)).real
      {f | x < ((core f univ).card : ℝ) / sqrt (n + 1 : ℝ)}) atTop (𝓝 (exp (-(x ^ 2 / 2)))) := by
  let N (n : ℕ) : ℝ := n + 1
  let k (n : ℕ) := ⌊x * sqrt (N n)⌋₊ + 1
  have pos (n) : 0 < N n := by dsimp [N]; positivity
  have sq (n) := Real.sq_sqrt (pos n).le
  have sp (n) := Real.sqrt_pos.mpr (pos n)
  have big : Tendsto (fun n ↦ sqrt (N n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have inv := tendsto_inv_atTop_zero.comp big
  have ratio : Tendsto (fun n ↦ (k n : ℝ) / sqrt (N n)) atTop (𝓝 x) := by
    have lo n : x ≤ (k n : ℝ) / sqrt (N n) :=
      (le_div_iff₀ (sp n)).mpr (by
        dsimp [k]; push_cast
        exact (Nat.lt_floor_add_one _).le)
    have hi n : (k n : ℝ) / sqrt (N n) ≤ x + (sqrt (N n))⁻¹ := by
      rw [div_le_iff₀ (sp n), add_mul, inv_mul_cancel₀ (sp n).ne']
      dsimp [k]; push_cast; linarith [Nat.floor_le (mul_nonneg hx (sp n).le)]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ lo hi
    simpa using (tendsto_const_nhds (x := x)).add inv
  have small : Tendsto (fun n ↦ (k n : ℝ) / N n) atTop (𝓝 0) := by
    have h := ratio.mul inv; rw [mul_zero] at h; apply h.congr; intro n
    change (k n : ℝ) / sqrt (N n) * (sqrt (N n))⁻¹ = _; rw [← sq n]
    simp [div_eq_mul_inv, pow_two, mul_assoc]
  have rate : Tendsto (fun n ↦ (k n : ℝ) * ((k n : ℝ) - 1) / (2 * N n)) atTop (𝓝 (x ^ 2 / 2)) := by
    have h := ((ratio.pow 2).sub small).div_const 2; rw [sub_zero] at h; apply h.congr; intro n
    rw [div_pow, sq n]; field_simp [ne_of_gt (pos n)]
  have error : Tendsto (fun n ↦ (k n : ℝ) ^ 3 / (N n) ^ 2) atTop (𝓝 0) := by
    have h := (ratio.pow 2).mul small; rw [mul_zero] at h; apply h.congr; intro n
    rw [div_pow, sq n]; field_simp [ne_of_gt (pos n)]
  let Q n := (uniformMap n).real {f | k n ≤ (core f univ).card}
  have approx := Real.continuous_exp.continuousAt.tendsto.comp rate.neg
  have diff : Tendsto (fun n ↦ exp (-((k n : ℝ) * ((k n : ℝ) - 1) / (2 * N n))) - Q n)
      atTop (𝓝 0) := by
    have ev := (small.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono
      (fun n hn ↦ (div_lt_one (pos n)).mp hn)
    have bd := ev.mono (fun n hn ↦ uniform_error (V := Fin (n + 1)) (k n)
      (by rw [Fintype.card_fin]; dsimp [N] at hn; exact_mod_cast hn.le))
    apply squeeze_zero' _ _ error
    · filter_upwards [bd] with n h; simpa [Q, uniformMap, N] using h.1
    · filter_upwards [bd] with n h; simpa [Q, uniformMap, N] using h.2
  have limit := approx.sub diff; rw [sub_zero] at limit
  apply limit.congr; intro n; change _ = (uniformMap n).real _
  change exp _ - (exp _ - Q n) = _; rw [sub_sub_cancel]; unfold Q
  apply congrArg (uniformMap n).real; ext f
  change ⌊x * sqrt (N n)⌋₊ + 1 ≤ (core f univ).card ↔ x < ((core f univ).card : ℝ) / sqrt (N n)
  rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (mul_nonneg hx (sp n).le), lt_div_iff₀ (sp n)]

end MathlibExt.Probability.RandomMappingCore
