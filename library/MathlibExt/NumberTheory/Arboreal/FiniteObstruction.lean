/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import MathlibExt.NumberTheory.Arboreal.QuadraticLevels

/-!
# A finite obstruction to maximal quadratic iteration

Let `f` be a monic quadratic over `K`, and let `s` be a finite set outside `K` in an algebraically
closed extension. There is an intermediate field of degree at most two over `K` avoiding `s`.
Over this field, the iterate at level `s.card + 1` is inseparable or its splitting-field degree
is strictly less than the full binary-tree degree. The obstruction persists over every extension.
-/

@[expose] public section

open Polynomial IntermediateField
open scoped IntermediateField

namespace MathlibExt.NumberTheory.Arboreal

/-- Fewer than `n` forbidden elements outside the base cannot meet all of `n` distinct
quadratic subfields. -/
private theorem avoid_quadratics {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {n : ℕ} (T : Fin n → IntermediateField K Ω) (hT : Function.Injective T)
    (hr : ∀ i, Module.finrank K (T i) = 2) (s : Finset Ω)
    (hs : ∀ x ∈ s, x ∉ (⊥ : IntermediateField K Ω)) (hn : s.card < n) :
    ∃ i, ∀ x ∈ s, x ∉ T i := by
  classical
  by_contra! h
  choose x hx hxi using h
  have he (i : Fin n) : K⟮x i⟯ = T i := by
    let hfin : FiniteDimensional K (T i) := Module.finite_of_finrank_pos (by rw [hr]; decide)
    have hle := adjoin_simple_le_iff.mpr (hxi i)
    have hnz : K⟮x i⟯ ≠ ⊥ := fun e ↦ hs _ (hx i) (e ▸ mem_adjoin_simple_self K _)
    have hdvd := finrank_dvd_of_le_right hle
    rw [hr] at hdvd
    have hdeg := (Nat.dvd_prime Nat.prime_two).mp hdvd
    exact eq_of_le_of_finrank_eq hle
      ((hdeg.resolve_left (mt finrank_eq_one_iff.mp hnz)).trans (hr i).symm)
  have hinj : Function.Injective x := fun i j h ↦
    hT ((he i).symm.trans ((congrArg (fun z ↦ K⟮z⟯) h).trans (he j)))
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) x
    (fun i _ ↦ hx i) hinj.injOn
  exact hn.not_ge (by simpa using hcard)

/-- After extending scalars, the Galois group of the polynomial embeds in the original group. -/
private theorem gal_map_embeds {K : Type*} [Field K]
    (E : Type*) [Field E] [Algebra K E] (p : K[X]) :
    ∃ j : (p.map (algebraMap K E)).Gal →* p.Gal, Function.Injective j := by
  let q := p.map (algebraMap K E)
  let L := q.SplittingField
  let sp : Fact ((p.map (algebraMap K L)).Splits) := ⟨by
    rw [IsScalarTower.algebraMap_eq K E L, ← Polynomial.map_map]
    exact SplittingField.splits q⟩
  let res : q.Gal →* p.Gal := (Gal.restrict p L).comp (AlgEquiv.restrictScalarsHom K)
  refine ⟨res, fun σ τ hστ ↦ Gal.ext q fun x hx ↦ ?_⟩
  have hx' : x ∈ p.rootSet L := (rootSet_map L E p) ▸ hx
  let r : p.rootSet L := ⟨x, hx'⟩
  exact (Gal.restrict_smul (p := p) (σ.restrictScalars K) r).symm.trans
    ((congrArg (fun g : p.Gal ↦ ((g • r : p.rootSet L) : L)) hστ).trans
      (Gal.restrict_smul (p := p) (τ.restrictScalars K) r))

/-- The splitting-field degree of a separable polynomial cannot grow under base change. -/
private theorem finrank_map_le {K : Type*} [Field K] (E : Type*) [Field E] [Algebra K E] (p : K[X])
    (hp : p.Separable) : Module.finrank E (p.map (algebraMap K E)).SplittingField ≤
      Module.finrank K p.SplittingField := by
  obtain ⟨j, hj⟩ := gal_map_embeds E p
  rw [← Gal.card_of_separable hp, ← Gal.card_of_separable hp.map]
  exact Nat.card_le_card_of_injective j hj

/-- An embedding of an intermediate field of the splitting field bounds the splitting-field
degree after base change by the remaining relative degree. -/
private theorem finrank_le_remaining {K : Type*} [Field K] (p : K[X]) (hp : p.Separable)
    (M : IntermediateField K p.SplittingField) {B : Type*} [Field B] [Algebra K B] (j : M →ₐ[K] B) :
    Module.finrank B (p.map (algebraMap K B)).SplittingField ≤
      Module.finrank M p.SplittingField := by
  let alg : Algebra M B := j.toRingHom.toAlgebra
  let tower : IsScalarTower K M B := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  let q := p.map (algebraMap K M)
  have he : q.map (algebraMap M B) = p.map (algebraMap K B) := by
    rw [show q = p.map (algebraMap K M) by rfl, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [← he]
  exact (finrank_map_le B q hp.map).trans_eq
    (IsSplittingField.algEquiv p.SplittingField q).toLinearEquiv.finrank_eq.symm

/-- Let `f` be a monic quadratic over `K`. In an algebraically closed extension `Ω`, let `s` be
a finite set disjoint from the image of `K`. Some intermediate field `E` of degree at most two
avoids `s`. After any base change through `E`, the iterate at level `s.card + 1` is inseparable
or has splitting-field degree strictly smaller than the full binary-tree degree. -/
theorem kill_quadratic {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (s : Finset Ω) (hs : ∀ x ∈ s, x ∉ (⊥ : IntermediateField K Ω))
    (f : K[X]) (hm : f.Monic) (hd : f.natDegree = 2) : ∃ E : IntermediateField K Ω,
    FiniteDimensional K E ∧ Module.finrank K E ≤ 2 ∧ (∀ x ∈ s, x ∉ E) ∧
      ∀ (B : Type*) [Field B] [Algebra K B], (E →ₐ[K] B) →
        let q := ((f.comp)^[s.card + 1] X).map (algebraMap K B)
        ¬ (q.Separable ∧ Module.finrank B q.SplittingField =
          2 ^ (∑ i ∈ Finset.range (s.card + 1), 2 ^ i)) := by
  classical
  let n := s.card + 1
  let p := (f.comp)^[n] X
  let maxDeg := 2 ^ (∑ i ∈ Finset.range n, 2 ^ i)
  by_cases hp : p.Separable
  · have hb : Module.finrank K p.SplittingField ≤ maxDeg := iterate_bound f hm hd n hp
    by_cases he : Module.finrank K p.SplittingField = maxDeg
    · obtain ⟨T, hT, hr⟩ := quadratic_subfields p n hp (by simp [p, hd]) he
      let ι := SplittingField.lift p (IsAlgClosed.splits (p.map (algebraMap K Ω)))
      let D (i : Fin n) := (T i).map ι
      have hD (i : Fin n) : Module.finrank K (D i) = 2 :=
        ((T i).equivMap ι).toLinearEquiv.finrank_eq.symm.trans (hr i)
      obtain ⟨i, hi⟩ := avoid_quadratics D ((map_injective ι).comp hT) hD s hs (Nat.lt_succ_self _)
      refine ⟨D i, Module.finite_of_finrank_pos (by rw [hD]; decide), (hD i).le, hi, ?_⟩
      intro B _ _ j
      dsimp only
      intro h
      have hj := finrank_le_remaining p hp (T i) (j.comp ((T i).equivMap ι).toAlgHom)
      have hmax : Module.finrank B (p.map (algebraMap K B)).SplittingField = maxDeg := h.2
      rw [hmax, ← he] at hj
      have hmul := Module.finrank_mul_finrank K (T i) p.SplittingField
      rw [hr i] at hmul
      have hpos := Module.finrank_pos (R := T i) (M := p.SplittingField)
      omega
    · refine ⟨⊥, inferInstance, by rw [IntermediateField.finrank_bot]; decide, hs, ?_⟩
      intro B _ _ _
      dsimp only
      intro h
      have hj := finrank_map_le B p hp
      have hmax : Module.finrank B (p.map (algebraMap K B)).SplittingField = maxDeg := h.2
      exact he (le_antisymm hb (hmax ▸ hj))
  · refine ⟨⊥, inferInstance, by rw [IntermediateField.finrank_bot]; decide, hs, ?_⟩
    intro B _ _ _
    dsimp only
    intro h
    exact hp ((separable_map (algebraMap K B)).mp h.1)

end MathlibExt.NumberTheory.Arboreal
