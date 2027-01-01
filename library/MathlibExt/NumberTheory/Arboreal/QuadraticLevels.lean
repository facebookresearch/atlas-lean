/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The identification by Sylow cardinality follows `Mathlib/GroupTheory/RegularWreathProduct.lean`.
Copyright (c) 2025 Francisco Silva. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Tactic.LinearCombination

/-!
# Maximal Galois groups of quadratic iterates

For a monic quadratic over a field, a separable `n`-th iterate has splitting-field degree at most
`2 ^ (2 ^ n - 1)`. For any separable polynomial of degree `2 ^ n` whose splitting field has
exactly this degree, the splitting field contains at least `n` distinct quadratic subfields.
-/

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.Arboreal

private def aggregate {D A : Type*} [Group D] [Group A] [Fintype A]
    {B : Type*} [CommGroup B] (h : D →* B) : D ≀ᵣ A →* B where
  toFun w := ∏ i : A, h (w.left i)
  map_one' := by simp
  map_mul' w v := by
    change (∏ i : A, h (w.left i * v.left (w.right⁻¹ * i))) = _
    simp only [map_mul, Finset.prod_mul_distrib]
    exact congrArg ((∏ i : A, h (w.left i)) * ·)
      (Equiv.prod_comp (Equiv.mulLeft w.right⁻¹) (fun i ↦ h (v.left i)))

private theorem exists_component_quotient (A : Type*) [CommGroup A] [Finite A] (n : ℕ) :
    ∃ h : IteratedWreathProduct A n →* (Fin n → A), Function.Surjective h := by
  classical
  let fin : Fintype A := Fintype.ofFinite A
  induction n with
  | zero => exact ⟨1, fun v ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih
    let h' : (IteratedWreathProduct A n ≀ᵣ A) →* (Fin (n + 1) → A) := {
      toFun := fun w ↦ Fin.cons w.right (aggregate h w)
      map_one' := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
      map_mul' := by intro u v; ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp }
    refine ⟨h', fun v ↦ ?_⟩
    obtain ⟨w, hw⟩ := hh (fun j ↦ v j.succ)
    refine ⟨⟨fun a ↦ if a = 1 then w else 1, v 0⟩, ?_⟩
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rfl
    · change (aggregate h ⟨_, _⟩) i = v i.succ
      simp [aggregate, apply_ite h, ite_apply, hw]

private abbrev C₂ := Multiplicative (ZMod 2)

/-- For a separable polynomial of degree `2 ^ n`, if the whole Galois group has order
`2 ^ (2 ^ n - 1)`, it has an elementary abelian quotient of rank `n`. -/
private theorem maximal_quotient {K : Type*} [Field K] (p : K[X]) (n : ℕ) (hs : p.Separable)
    (hd : p.natDegree = 2 ^ n)
    (hr : Module.finrank K p.SplittingField = 2 ^ (∑ i ∈ Finset.range n, 2 ^ i)) :
    ∃ φ : p.Gal →* (Fin n → Multiplicative (ZMod 2)), Function.Surjective φ := by
  classical
  let hsplits : Fact ((p.map (algebraMap K p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  let α := p.rootSet p.SplittingField
  have hc : Nat.card α = 2 ^ n := (Nat.card_eq_fintype_card.trans
    (card_rootSet_eq_natDegree hs hsplits.out)).trans hd
  let f := Gal.galActionHom p p.SplittingField
  let e := MonoidHom.ofInjective (Gal.galActionHom_injective p p.SplittingField)
  let P : Sylow 2 (Equiv.Perm α) := Sylow.ofCard f.range (by
    rw [← Nat.card_congr e.toEquiv, Gal.card_of_separable hs, hr, Nat.card_perm, hc,
      ← Nat.multiplicity_eq_factorization Nat.prime_two,
      Nat.Prime.multiplicity_factorial_pow Nat.prime_two])
  let w := Sylow.mulEquivIteratedWreathProduct 2 n α hc C₂ (Nat.card_zmod 2) P
  obtain ⟨χ, hχ⟩ := exists_component_quotient C₂ n
  exact ⟨(χ.comp w.toMonoidHom).comp e.toMonoidHom, hχ.comp (w.surjective.comp e.surjective)⟩

private theorem kernels {G : Type*} [Group G] {n : ℕ} (φ : G →* (Fin n → C₂))
    (hφ : Function.Surjective φ) :
    ∃ H : Fin n → Subgroup G, Function.Injective H ∧ ∀ i, (H i).index = 2 := by
  classical
  let χ (i : Fin n) := (Pi.evalMonoidHom (fun _ : Fin n ↦ C₂) i).comp φ
  let H (i : Fin n) := (χ i).ker
  refine ⟨H, ?_, ?_⟩
  · intro i j hij
    by_contra h
    let b : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
    have hb : b ≠ 1 := by decide
    obtain ⟨g, hg⟩ := hφ (fun k ↦ if k = i then b else 1)
    have hg' : g ∈ H j := by
      change φ g j = 1
      simp [hg, Ne.symm h]
    rw [← hij] at hg'
    change φ g i = 1 at hg'
    simp [hg, hb] at hg'
  · intro i
    have he : Function.Surjective (χ i) := fun b ↦ by
      obtain ⟨g, hg⟩ := hφ (fun _ ↦ b)
      exact ⟨g, congrFun hg i⟩
    rw [show H i = (χ i).ker from rfl, Subgroup.index_ker, MonoidHom.range_eq_top.mpr he,
      Subgroup.card_top]
    exact Nat.card_zmod 2

/-- At maximal order, the splitting field has at least `n` distinct quadratic subfields. -/
theorem quadratic_subfields {K : Type*} [Field K] (p : K[X]) (n : ℕ) (hs : p.Separable)
    (hd : p.natDegree = 2 ^ n)
    (hr : Module.finrank K p.SplittingField = 2 ^ (∑ i ∈ Finset.range n, 2 ^ i)) :
    ∃ F : Fin n → IntermediateField K p.SplittingField,
      Function.Injective F ∧ ∀ i, Module.finrank K (F i) = 2 := by
  obtain ⟨φ, hφ⟩ := maximal_quotient p n hs hd hr
  let ψ : (p.SplittingField ≃ₐ[K] p.SplittingField) →* (Fin n → C₂) := φ
  obtain ⟨H, hH, hi⟩ := kernels ψ hφ
  let hGal : IsGalois K p.SplittingField := IsGalois.of_separable_splitting_field hs
  refine ⟨fun i ↦ IntermediateField.fixedField (H i), ?_, ?_⟩
  · intro i j hij
    apply hH
    simpa only [IntermediateField.fixingSubgroup_fixedField] using
      congrArg IntermediateField.fixingSubgroup hij
  · intro i
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    exact hi i

private theorem square_fixes_preimage {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (hf : f.Monic) (hd : f.natDegree = 2) (σ : L ≃ₐ[K] L) (x : L)
    (hσ : σ (aeval x f) = aeval x f) : σ (σ x) = x := by
  have hc : f.coeff 2 = 1 := hd ▸ hf.coeff_natDegree
  have he (z : L) : aeval z f = algebraMap K L (f.coeff 0) +
      algebraMap K L (f.coeff 1) * z + z ^ 2 := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd]
    simp [Finset.sum_range_succ, hc]
  rw [he, map_add, map_add, map_mul, map_pow, σ.commutes, σ.commutes] at hσ
  have h : (σ x - x) * (σ x + x + algebraMap K L (f.coeff 1)) = 0 := by
    linear_combination hσ
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, sub_eq_zero.mp h]
  · have h' := congrArg σ h
    simp only [map_add, σ.commutes, map_zero] at h'
    linear_combination h' - h

private theorem pow_fixes_root {K L : Type*} [Field K] [Field L] [Algebra K L] (f : K[X])
    (hf : f.Monic) (hd : f.natDegree = 2) (σ : L ≃ₐ[K] L) (n : ℕ) (x : L)
    (hx : (fun z : L ↦ aeval z f)^[n] x = 0) : (σ ^ (2 ^ n)) x = x := by
  induction n generalizing x with
  | zero => simp only [Function.iterate_zero_apply] at hx; simp [hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx
    have hs := square_fixes_preimage f hf hd (σ ^ (2 ^ n)) x (ih _ hx)
    rw [pow_succ, pow_mul, pow_two]
    exact hs

/-- The Galois group of a quadratic iterate is a 2-group, including inseparable iterates. -/
private theorem iterate_two_group {K : Type*} [Field K] (f : K[X]) (hf : f.Monic)
    (hd : f.natDegree = 2) (n : ℕ) : IsPGroup 2 ((f.comp)^[n] X).Gal := by
  intro σ
  refine ⟨n, Gal.ext _ fun x hx ↦ ?_⟩
  have hx' := (mem_rootSet.mp hx).2
  change eval₂ (algebraMap K _) x ((f.comp)^[n] X) = 0 at hx'
  rw [iterate_comp_eval₂, eval₂_X] at hx'
  exact pow_fixes_root f hf hd (σ : _ ≃ₐ[K] _) n x hx'

/-- A separable quadratic iterate has at most the full binary tree degree. -/
theorem iterate_bound {K : Type*} [Field K] (f : K[X]) (hf : f.Monic)
    (hd : f.natDegree = 2) (n : ℕ) (hs : ((f.comp)^[n] X).Separable) :
    Module.finrank K ((f.comp)^[n] X).SplittingField ≤ 2 ^ (∑ i ∈ Finset.range n, 2 ^ i) := by
  classical
  let p := (f.comp)^[n] X
  let sp : Fact ((p.map (algebraMap K p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  let α := p.rootSet p.SplittingField
  let g := Gal.galActionHom p p.SplittingField
  let e := MonoidHom.ofInjective (Gal.galActionHom_injective p p.SplittingField)
  have hc : Nat.card α = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hs sp.out]
    simp [hd]
  have hp : IsPGroup 2 g.range := (iterate_two_group f hf hd n).of_equiv e
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  let w := Sylow.mulEquivIteratedWreathProduct 2 n α hc C₂ (Nat.card_zmod 2) P
  calc
    _ = Nat.card p.Gal := (Gal.card_of_separable hs).symm
    _ = Nat.card g.range := Nat.card_congr e.toEquiv
    _ ≤ Nat.card P :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hP) (Subgroup.inclusion_injective hP)
    _ = _ := by
      rw [Nat.card_congr w.toEquiv, IteratedWreathProduct.card,
        show Nat.card C₂ = 2 from Nat.card_zmod 2]

end MathlibExt.NumberTheory.Arboreal
