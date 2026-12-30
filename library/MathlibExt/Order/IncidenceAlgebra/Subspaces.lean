/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import MathlibExt.Combinatorics.Enumerative.QBinomialTheorem
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Möbius function of the subspace lattice

A complement of $U$ in $W$ identifies the interval $[U,W]$ with a full subspace lattice.
Group the proposed Möbius values by dimension there. The finite $q$-binomial theorem at
$x=-1$ makes their sum vanish whenever the complement has positive dimension.
-/

open Finset IncidenceAlgebra Module

namespace MathlibExt.Order.IncidenceAlgebra.Subspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

-- Intersecting with C inverts the map X ↦ U + X. The dimension shift is constant.
private lemma sum_Icc_of_disjoint [LocallyFiniteOrder (Submodule F V)] {U C : Submodule F V}
    [Fintype (Submodule F C)] (hd : Disjoint U C) (f : ℕ → ℤ) :
    ∑ X ∈ Icc U (U ⊔ C), f (finrank F X - finrank F U) =
      ∑ Y : Submodule F C, f (finrank F Y) := by
  have recover (Y : Set.Iic C) : C ⊓ (U ⊔ Y.val) = Y.val := by
    rw [← inf_sup_assoc_of_le U Y.property, hd.symm.eq_bot, bot_sup_eq]
  symm
  refine sum_bij (fun Y _ ↦ U ⊔ (C.mapIic Y).val) ?_ ?_ ?_ ?_
  · exact fun Y _ ↦ mem_Icc.mpr ⟨le_sup_left, sup_le_sup_left (C.mapIic Y).property U⟩
  · intro Y _ Z _ h
    apply C.mapIic.injective
    apply Subtype.ext
    exact (recover _).symm.trans ((congrArg (C ⊓ ·) h).trans (recover _))
  · intro X hX
    obtain ⟨hUX, hXC⟩ := mem_Icc.mp hX
    refine ⟨C.mapIic.symm ⟨C ⊓ X, Set.mem_Iic.mpr inf_le_left⟩, mem_univ _, ?_⟩
    rw [OrderIso.apply_symm_apply]
    exact (sup_inf_assoc_of_le C hUX).symm.trans (inf_eq_right.mpr hXC)
  · intro Y _
    have h := U.finrank_sup_add_finrank_inf_eq (C.mapIic Y).val
    rw [(hd.mono_right (C.mapIic Y).property).eq_bot, finrank_bot, add_zero] at h
    rw [h, Nat.add_sub_cancel_left, Submodule.coe_mapIic_apply, Submodule.finrank_map_subtype_eq]

variable [Finite F]

variable (F V) in
private lemma sum_weight_eq_zero [Fintype (Submodule F V)] (h : 0 < finrank F V) :
    ∑ X : Submodule F V, (-1 : ℤ) ^ finrank F X * (Nat.card F : ℤ) ^ (finrank F X).choose 2 =
      0 := by
  have cast (n k : ℕ) : ((gaussBinom (Nat.card F) n k : ℕ) : ℤ) =
      gaussBinom (Nat.card F : ℤ) n k := by
    induction n generalizing k with
    | zero => cases k <;> simp
    | succ n ih => cases k <;> simp [gaussBinom_succ_succ, ih]
  have bound (X : Submodule F V) (_ : X ∈ univ) : finrank F X ∈ range (finrank F V + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le X.finrank_le)
  rw [← sum_fiberwise_of_maps_to' (g := fun X : Submodule F V ↦ finrank F X) bound
    (fun k ↦ (-1 : ℤ) ^ k * (Nat.card F : ℤ) ^ k.choose 2)]
  -- The factor at i = 0 vanishes. Each summand in the expansion counts one dimension class.
  have prod : ∏ i ∈ range (finrank F V), (1 + (-1 : ℤ) * (Nat.card F : ℤ) ^ i) = 0 :=
    prod_eq_zero (mem_range.mpr h) (by simp)
  rw [prod_one_add_mul_pow_eq_sum_gaussBinom] at prod
  refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) prod
  rw [sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Submodule.card_submodule_finrank_eq_gaussBinom, cast, mul_comm]

/-- **Möbius function of the subspace lattice.** Let $V$ be a finite-dimensional vector space
over a field $F$ with $q$ elements. Order the subspaces of $V$ by inclusion and let $\mu$ be
the integer-valued Möbius function of this finite lattice. The equality test on subspaces and
the enumerations of intervals are arbitrary. For subspaces $U \subseteq W$ put
$k = \dim_F W - \dim_F U$. Then $\mu(U,W) = (-1)^k q^{k(k-1)/2}$, including the value
$1$ when $U=W$.

Source: R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012 (Chapter 3); G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*, Zeitschrift
für Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368. -/
public theorem mu_submodule [LocallyFiniteOrder (Submodule F V)] [DecidableEq (Submodule F V)]
    {U W : Submodule F V} (h : U ≤ W) :
    let k := finrank F W - finrank F U
    mu ℤ U W = (-1) ^ k * (Nat.card F : ℤ) ^ (k * (k - 1) / 2) := by
  let f (k : ℕ) := (-1 : ℤ) ^ k * (Nat.card F : ℤ) ^ k.choose 2
  dsimp only
  rw [← Nat.choose_two_right]
  change mu ℤ U W = f (finrank F W - finrank F U)
  induction W using WellFounded.induction (measure fun X : Submodule F V ↦ finrank F X).wf with
  | h W ih =>
    obtain rfl | hne := eq_or_ne U W
    · simp [f]
    have hsum : ∑ X ∈ Icc U W, f (finrank F X - finrank F U) = 0 := by
      obtain ⟨C, hd, rfl⟩ := IsModularLattice.exists_disjoint_and_sup_eq h
      have hdim := U.finrank_sup_add_finrank_inf_eq C
      rw [hd.eq_bot, finrank_bot, add_zero] at hdim
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hne)
      have : Finite C := Module.finite_of_finite F
      let := Fintype.ofFinite (Submodule F C)
      rw [sum_Icc_of_disjoint hd f]
      exact sum_weight_eq_zero F C (by omega)
    rw [← sum_Ico_add_eq_sum_Icc h] at hsum
    rw [mu_eq_neg_sum_Ico_of_ne hne, ← neg_eq_of_add_eq_zero_right hsum]
    congr 1
    refine sum_congr rfl fun X hX ↦ ?_
    obtain ⟨hUX, hXW⟩ := mem_Ico.mp hX
    exact ih X (Submodule.finrank_lt_finrank_of_lt hXW) hUX

end MathlibExt.Order.IncidenceAlgebra.Subspaces
