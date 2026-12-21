/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Pi
import MathlibExt.LinearAlgebra.SmithNormalForm

/-!
# Invariant-factor decomposition over a principal ideal domain

A finitely generated module over a principal ideal domain is a product of a finite free module
and finitely many cyclic quotients with nonzero nonunit moduli in divisibility order. Finite
products here represent the corresponding finite direct sums.

The proof takes the Smith normal form of the kernel of a finite free presentation. In the aligned
coordinates, the quotient separates into a quotient by each diagonal entry and one free coordinate
for each remaining basis vector. The cyclic factors with unit moduli are zero and can be omitted.

## References

* Keith Conrad, *Modules over a PID*, Theorem 2.14, Corollary 2.16, and Theorem 4.1.
* Paul Garrett, *Abstract Algebra*, §10.1, Theorem 1.0.1.
* `AddCommGroup.equiv_free_prod_directSum_invariant_factors` is Atlas's integer version.
-/

open Module

@[expose] public section

namespace MathlibExt.LinearAlgebra.InvariantFactors

variable {R : Type*} [CommRing R]

private abbrev Cyclic (a : R) := R ⧸ Ideal.span ({a} : Set R)

private def diagonal {n m : ℕ} (a : Fin n → R) (j : Fin m) : Submodule R R :=
  if h : j.val < n then Ideal.span ({a ⟨j.val, h⟩} : Set R) else ⊥

private theorem diagonal_castLE {n m : ℕ} (hnm : n ≤ m) (a : Fin n → R) (i : Fin n) :
    diagonal a (Fin.castLE hnm i) = (Ideal.span ({a i} : Set R) : Submodule R R) := by
  simp [diagonal, i.isLt]

private theorem map_aligned_basis_eq_pi {V : Type*} [AddCommGroup V] [Module R V]
    {N : Submodule R V} {n m : ℕ} (hnm : n ≤ m) (bV : Basis (Fin m) R V)
    (bN : Basis (Fin n) R N) (a : Fin n → R)
    (halign : ∀ i, (bN i : V) = a i • bV (Fin.castLE hnm i)) :
    N.map bV.equivFun.toLinearMap = Submodule.pi Set.univ (diagonal (m := m) a) := by
  classical
  let gen (i : Fin n) : Fin m → R := Pi.single (Fin.castLE hnm i) (a i)
  have hgen (i : Fin n) : bV.equivFun (bN i : V) = gen i := by
    rw [halign, map_smul]
    ext j
    by_cases h : j = Fin.castLE hnm i
    · subst j
      simp [gen]
    · simp [gen, Ne.symm h]
  have hspan : N.map bV.equivFun.toLinearMap = Submodule.span R (Set.range gen) := by
    calc
      N.map bV.equivFun.toLinearMap =
          ((⊤ : Submodule R N).map N.subtype).map bV.equivFun.toLinearMap := by
        rw [Submodule.map_subtype_top]
      _ = _ := by
        rw [← bN.span_eq, ← Submodule.map_comp, Submodule.map_span]
        apply congrArg (Submodule.span R)
        apply Set.ext
        intro w
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, (hgen i).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨bN i, ⟨i, rfl⟩, hgen i⟩
  rw [hspan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ∀ j ∈ (Set.univ : Set (Fin m)), gen i j ∈ diagonal a j
    intro j _
    by_cases h : j = Fin.castLE hnm i
    · subst j
      rw [diagonal_castLE]
      simp [gen]
    · simp [gen, Ne.symm h]
  · intro x hx
    have hcoord (j : Fin m) : x j ∈ diagonal a j := Submodule.mem_pi.mp hx j (Set.mem_univ j)
    rw [← LinearMap.sum_single_apply (fun _ : Fin m => R) x]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hmem : x j ∈ Ideal.span ({a i} : Set R) := by
        simpa only [diagonal, dite_eq_left hj] using hcoord j
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      have hxi : x j = c • a i := by simpa only [smul_eq_mul] using hc.symm
      have hji : Fin.castLE hnm i = j := Fin.ext rfl
      have hsingle : Pi.single j (x j) = c • gen i := by
        rw [hxi]
        simpa only [gen, hji, LinearMap.single_apply] using
          map_smul (LinearMap.single R (fun _ : Fin m => R) j) c (a i)
      rw [hsingle]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hz : x j = 0 := by
        simpa [diagonal, hj] using hcoord j
      rw [hz]
      simp

private noncomputable def splitDiagonal {n m : ℕ} (hnm : n ≤ m) (a : Fin n → R) :
    (∀ j : Fin m, R ⧸ diagonal a j) ≃ₗ[R]
      ((Fin (m - n) → R) × (∀ i : Fin n, Cyclic (a i))) := by
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hnm))
  let family (j : Fin m) := R ⧸ diagonal a j
  let regroup : (∀ j : Fin n ⊕ Fin (m - n), family (e j)) ≃ₗ[R]
      ((∀ i : Fin n, family (e (Sum.inl i))) × (∀ j : Fin (m - n), family (e (Sum.inr j)))) :=
    { Equiv.sumPiEquivProdPi (fun j => family (e j)) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hleft (i : Fin n) : diagonal a (e (Sum.inl i)) =
      (Ideal.span ({a i} : Set R) : Submodule R R) := by
    have : e (Sum.inl i) = Fin.castLE hnm i := Fin.ext rfl
    rw [this, diagonal_castLE]
  have hright (j : Fin (m - n)) : diagonal a (e (Sum.inr j)) = ⊥ := by
    have hv : (e (Sum.inr j)).val = n + j.val := rfl
    simp [diagonal, hv]
  let pieces := (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (hleft i)).prodCongr
    (LinearEquiv.piCongrRight fun j => Submodule.quotEquivOfEqBot _ (hright j))
  exact ((LinearEquiv.piCongrLeft R family e).symm.trans regroup).trans
    (pieces.trans (LinearEquiv.prodComm R _ _))

private noncomputable def restrictNonunits {n : ℕ} (a : Fin n → R)
    (S : Finset (Fin n)) (hS : ∀ i, i ∈ S ↔ ¬ IsUnit (a i)) :
    (∀ i, Cyclic (a i)) ≃ₗ[R] (∀ j : S, Cyclic (a j.val)) := by
  classical
  let restrict : (∀ i, Cyclic (a i)) →ₗ[R] (∀ j : S, Cyclic (a j.val)) :=
    { toFun := fun f j => f j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective restrict ⟨?_, ?_⟩
  · intro u v huv
    funext i
    by_cases hi : i ∈ S
    · exact congrFun huv ⟨i, hi⟩
    · have hunit : IsUnit (a i) := not_not.mp (fun h => hi ((hS i).mpr h))
      have hz (z : Cyclic (a i)) : z = 0 := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [Ideal.span_singleton_eq_top.mpr hunit]
        exact Submodule.mem_top
      exact (hz (u i)).trans (hz (v i)).symm
  · intro u
    refine ⟨fun i => if hi : i ∈ S then u ⟨i, hi⟩ else 0, funext fun i => ?_⟩
    change (if hi : i.val ∈ S then u ⟨i.val, hi⟩ else 0) = u i
    simp only [dite_eq_left i.property]

private theorem dvd_of_adjacent {n : ℕ} (a : Fin n → R)
    (h : ∀ (i : ℕ) (hi : i < n) (hi' : i + 1 < n), a ⟨i, hi⟩ ∣ a ⟨i + 1, hi'⟩)
    (i j : Fin n) (hij : i ≤ j) : a i ∣ a j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega) hj)

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Every finitely generated module over a principal ideal domain is a product of a finite free
module and finitely many cyclic quotients by nonzero nonunit moduli in increasing divisibility
order. Over finite index sets the products are also direct sums. -/
theorem exists_invariantFactorDecomposition (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (r k : ℕ) (a : Fin k → R),
      (∀ i, a i ≠ 0) ∧ (∀ i, ¬ IsUnit (a i)) ∧ (∀ i j : Fin k, i ≤ j → a i ∣ a j) ∧
        Nonempty (M ≃ₗ[R] (Fin r → R) × (∀ i, R ⧸ Ideal.span ({a i} : Set R))) := by
  classical
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let f : (Fin d → R) →ₗ[R] M := Fintype.linearCombination R v
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  obtain ⟨n, m, hnm, bV, bN, a, halign, hne, hchain⟩ :=
    Submodule.exists_smith_normal_form_dvd_chain (LinearMap.ker f)
  let S := Finset.univ.filter fun i : Fin n => ¬ IsUnit (a i)
  have hS (i : Fin n) : i ∈ S ↔ ¬ IsUnit (a i) := by simp [S]
  let σ : Fin S.card ≃o S := Finset.orderIsoOfFin S rfl
  let e₀ := (LinearMap.quotKerEquivOfSurjective f hsurj).symm
  let e₁ := Submodule.Quotient.equiv _ _ bV.equivFun
    (map_aligned_basis_eq_pi hnm bV bN a halign)
  let e₂ := (Submodule.quotientPi (diagonal (m := m) a)).trans (splitDiagonal hnm a)
  let e₃ := (restrictNonunits a S hS).trans
    (LinearEquiv.piCongrLeft R (fun i : S => Cyclic (a i.val)) σ.toEquiv).symm
  refine ⟨m - n, S.card, fun i => a (σ i).val, fun i => hne _,
    fun i => (hS _).mp (σ i).property, ?_, ⟨?_⟩⟩
  · intro i j hij
    exact dvd_of_adjacent a hchain (σ i).val (σ j).val (σ.monotone hij)
  · exact e₀.trans (e₁.trans (e₂.trans ((LinearEquiv.refl R _).prodCongr e₃)))

end MathlibExt.LinearAlgebra.InvariantFactors
