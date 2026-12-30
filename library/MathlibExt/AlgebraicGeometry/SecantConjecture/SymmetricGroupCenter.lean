/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.GetD
import MathlibExt.GroupTheory.ClassSumBasis
import MathlibExt.GroupTheory.Perm.ConjClassesPartition
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# The centre of the group algebra of a symmetric group

Let `G` be a finite group. The centre of `ℂ[G]` acts on the complex functions on a `G`-set
(`centerAct`), and every nonzero subspace of a finite-dimensional space which is stable under the
action of a commutative algebra contains a joint eigenvector, whose eigenvalues form a character
of the algebra (`exists_center_eigenvector`).

The dimension of the centre of `ℂ[Sₙ]` is the number of partitions of `n` (`finrank_center_perm`).
To a partition of `n` and `P ≥ n` we attach the strictly increasing sequence `partitionExponent`
of `P` natural numbers obtained by adding `0, 1, …, P - 1` to the parts in increasing order,
padded by zeros; it determines the partition (`partitionExponent_injective`).
-/

noncomputable section

open Matrix

namespace SecantConjecture

variable {G : Type*} [Group G] [Fintype G]

/-- The representation of `G` on the complex functions on a `G`-set. -/
@[expose] public def funRep (G Ω : Type*) [Group G] [MulAction G Ω] :
    Representation ℂ G (Ω → ℂ) where
  toFun σ :=
    { toFun := fun φ w => φ (σ⁻¹ • w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext; simp
  map_mul' σ τ := by
    apply LinearMap.ext; intro φ; funext w
    simp [mul_smul]

/-- The element `∑ σ, h σ • σ` of the group algebra. -/
@[expose] public def ofFun (h : G → ℂ) : MonoidAlgebra ℂ G := ∑ σ, MonoidAlgebra.single σ (h σ)

omit [Group G] in
lemma ofFun_coeff (h : G → ℂ) : ((ofFun h).coeff : G → ℂ) = h := by
  classical
  ext g
  simp [ofFun, Finsupp.single_apply]

/-- If `h` is a class function, `ofFun h` is central. -/
public lemma ofFun_mem_center (h : G → ℂ) (hh : ∀ σ τ, h (τ * σ * τ⁻¹) = h σ) :
    ofFun h ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  rw [MonoidAlgebra.mem_center_iff_isClassFunction, ofFun_coeff]
  exact hh

/-- The action of the centre of the group algebra on the functions on a `G`-set. -/
@[expose] public def centerAct (Ω : Type*) [MulAction G Ω] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) →ₐ[ℂ] Module.End ℂ (Ω → ℂ) :=
  (funRep G Ω).asAlgebraHom.comp (Subalgebra.val _)

/-- For a class function `h`, `ofFun h` sends `φ` to `w ↦ ∑ σ, h σ * φ (σ⁻¹ • w)`. -/
public lemma centerAct_ofFun (Ω : Type*) [MulAction G Ω] (h : G → ℂ)
    (hh : ∀ σ τ, h (τ * σ * τ⁻¹) = h σ) (φ : Ω → ℂ) (w : Ω) :
    centerAct Ω ⟨ofFun h, ofFun_mem_center h hh⟩ φ w = ∑ σ, h σ * φ (σ⁻¹ • w) := by
  simp only [centerAct, AlgHom.comp_apply, Subalgebra.coe_val, ofFun, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Representation.asAlgebraHom_single]
  rfl

/-- A joint eigenvector of a commutative algebra in a nonzero stable subspace (finite dimension). -/
public lemma exists_center_eigenvector {V Z : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing Z] [Algebra ℂ Z] (Θ : Z →ₐ[ℂ] Module.End ℂ V)
    (U : Submodule ℂ V) (hU : U ≠ ⊥) (hst : ∀ h, ∀ v ∈ U, Θ h v ∈ U) :
    ∃ v ∈ U, v ≠ 0 ∧ ∃ χ : Z →ₐ[ℂ] ℂ, ∀ h, Θ h v = χ h • v := by
  have hnt : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  obtain ⟨χ, v, hv0, hv⟩ := Module.End.exists_common_eigenvector_of_commute
    (fun h : Z => (Θ h).restrict (hst h)) (fun h h' => by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change Θ h (Θ h' v) = Θ h' (Θ h v)
      rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp])
  have hv' : ∀ h, Θ h v = χ h • (v : V) := fun h => congrArg Subtype.val (hv h)
  have hv0' : (v : V) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hinj : ∀ c d : ℂ, c • (v : V) = d • (v : V) → c = d :=
    fun c d h => smul_left_injective ℂ hv0' h
  let L : Z →ₗ[ℂ] ℂ :=
    { toFun := χ
      map_add' := fun x y => hinj _ _ (by
        rw [← hv', map_add, LinearMap.add_apply, hv', hv', add_smul])
      map_smul' := fun c x => hinj _ _ (by
        rw [← hv', map_smul, LinearMap.smul_apply, hv', smul_smul]; rfl) }
  refine ⟨v, v.2, hv0', AlgHom.ofLinearMap L (hinj _ _ ?_) fun x y => hinj _ _ ?_, hv'⟩
  · change χ 1 • (v : V) = _
    rw [← hv', map_one, one_smul]; rfl
  · change χ (x * y) • (v : V) = (χ x * χ y) • (v : V)
    rw [← hv', map_mul, mul_apply_eq_comp, hv', map_smul, hv', smul_smul, mul_comm]

/-! ### Exponents attached to partitions -/

lemma sum_getD (l : List ℕ) (P : ℕ) (h : l.length ≤ P) :
    ∑ i ∈ Finset.range P, l.getD i 0 = l.sum := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr h) fun i _ hi =>
      List.getD_eq_default _ _ (by simpa using hi),
    ← Fin.sum_univ_eq_sum_range (fun i => l.getD i 0), ← Fin.sum_univ_getElem]
  exact Finset.sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.isLt

variable {N : ℕ}

/-- The parts of a partition in decreasing order, padded by zeros. -/
@[expose] public def sortedPart (π : N.Partition) (i : ℕ) : ℕ := (π.parts.sort (· ≥ ·)).getD i 0

lemma length_sort_parts_le (π : N.Partition) : (π.parts.sort (· ≥ ·)).length ≤ N := by
  rw [Multiset.length_sort]
  have h1 : Multiset.card π.parts • 1 ≤ π.parts.sum :=
    Multiset.card_nsmul_le_sum fun x hx => π.parts_pos hx
  rw [π.parts_sum] at h1
  simpa using h1

lemma sortedPart_antitone (π : N.Partition) {i j : ℕ} (hij : i ≤ j) :
    sortedPart π j ≤ sortedPart π i := by
  have hs : (π.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  unfold sortedPart
  rcases Nat.lt_or_ge j (π.parts.sort (· ≥ ·)).length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans_lt hj)]
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs i j _ hj hlt
  · rw [List.getD_eq_default _ _ hj]; exact Nat.zero_le _

lemma sum_sortedPart (π : N.Partition) {P : ℕ} (hP : N ≤ P) :
    ∑ i ∈ Finset.range P, sortedPart π i = N := by
  unfold sortedPart
  rw [sum_getD _ _ ((length_sort_parts_le π).trans hP)]
  have : (π.parts.sort (· ≥ ·)).sum = π.parts.sum := by
    conv_rhs => rw [← Multiset.sort_eq π.parts (· ≥ ·)]
    rw [Multiset.sum_coe]
  rw [this, π.parts_sum]

lemma eq_of_sortedPart_eq {π π' : N.Partition} {P : ℕ} (hP : N ≤ P)
    (h : ∀ i < P, sortedPart π i = sortedPart π' i) : π = π' := by
  have hpos : ∀ (π : N.Partition) (i : ℕ) (hi : i < (π.parts.sort (· ≥ ·)).length),
      0 < (π.parts.sort (· ≥ ·))[i] := by
    intro π i hi
    apply π.parts_pos
    rw [← Multiset.mem_sort (r := (· ≥ ·))]
    exact List.getElem_mem hi
  have hlen : ∀ (π π' : N.Partition), (∀ i < P, sortedPart π i = sortedPart π' i) →
      (π.parts.sort (· ≥ ·)).length ≤ (π'.parts.sort (· ≥ ·)).length := by
    intro π π' h
    by_contra hcon
    push Not at hcon
    have h1 := h _ (hcon.trans_le ((length_sort_parts_le π).trans hP))
    unfold sortedPart at h1
    rw [List.getD_eq_getElem _ _ hcon, List.getD_eq_default _ _ le_rfl] at h1
    exact absurd h1 (hpos π _ hcon).ne'
  have hl : (π.parts.sort (· ≥ ·)).length = (π'.parts.sort (· ≥ ·)).length :=
    le_antisymm (hlen π π' h) (hlen π' π fun i hi => (h i hi).symm)
  have : π.parts.sort (· ≥ ·) = π'.parts.sort (· ≥ ·) := by
    apply List.ext_getElem hl
    intro i h1 h2
    have := h i (h1.trans_le ((length_sort_parts_le π).trans hP))
    unfold sortedPart at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  ext1
  rw [← Multiset.sort_eq π.parts (· ≥ ·), ← Multiset.sort_eq π'.parts (· ≥ ·), this]

/-- The `i`-th exponent attached to a partition: its part of index `P - 1 - i`, plus `i`. -/
@[expose] public def partitionExponent (P : ℕ) (π : N.Partition) (i : Fin P) : ℕ :=
  sortedPart π (P - 1 - i) + i

/-- The exponents attached to a partition are strictly increasing. -/
public lemma partitionExponent_strictMono (P : ℕ) (π : N.Partition) :
    StrictMono (partitionExponent P π) := by
  intro i j hij
  have h1 := Fin.lt_def.mp hij
  have h2 := sortedPart_antitone π (show P - 1 - (j : ℕ) ≤ P - 1 - i by omega)
  unfold partitionExponent
  omega

/-- For `P ≥ N`, the exponents attached to a partition of `N` add up to `N + ∑ c < P, c`. -/
public lemma partitionExponent_sum {P : ℕ} (π : N.Partition) (hP : N ≤ P) :
    N + ∑ c : Fin P, (c : ℕ) = ∑ i, partitionExponent P π i := by
  unfold partitionExponent
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => sortedPart π (P - 1 - i)) P, Finset.sum_range_reflect,
    sum_sortedPart π hP]

/-- For `P ≥ N`, the `P` exponents determine the partition of `N`. -/
public lemma partitionExponent_injective {P : ℕ} (hP : N ≤ P) :
    Function.Injective (partitionExponent (N := N) P) := by
  intro π π' h
  apply eq_of_sortedPart_eq hP
  intro i hi
  have := congrFun h ⟨P - 1 - i, by omega⟩
  unfold partitionExponent at this
  simp only at this
  have h2 : P - 1 - (P - 1 - i) = i := by omega
  rw [h2] at this
  omega

/-! ### Dimension of the centre -/

/-- The dimension of the centre of `ℂ[Sₙ]` is the number of partitions of `n`. -/
public lemma finrank_center_perm (n : ℕ) :
    Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))) =
      Nat.card (Fintype.card (Fin n)).Partition := by
  obtain ⟨e, -⟩ := MetaMathlibExt.exists_conjClasses_perm_equiv_partition n
  rw [MonoidAlgebra.finrank_center_eq_card_conjClasses, Nat.card_congr e]

end SecantConjecture
