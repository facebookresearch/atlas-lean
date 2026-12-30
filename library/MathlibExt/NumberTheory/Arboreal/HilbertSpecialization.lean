/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import MathlibExt.NumberTheory.Arboreal.Conditions

/-!
# Protecting Hilbert specializations

Let `Ω` have characteristic zero. Suppose that for each finitely generated subfield `E` there is
a `t ∈ Ω` transcendental over `E`. Given a finite family of bivariate polynomials and finitely
many excluded parameters, every condition has a refinement with this property: in each compatible
field containing the coefficients in which the polynomials remain irreducible of degree at least
two in the root variable, they have a common root-free specialization outside the exclusions.
-/

@[expose] public section

open Polynomial IntermediateField
open scoped IntermediateField

namespace MathlibExt.NumberTheory.Arboreal

/-- Irreducibility after a coefficient embedding rules out a root at a new indeterminate,
inside the simple transcendental extension of the original coefficient field. -/
private theorem no_generic_root {K Ω F : Type*} [Field K] [Field Ω] [Field F] [Algebra K Ω]
    (j : K →+* F) (t : Ω) (ht : Transcendental K t) (p : K[X][X])
    (hp : Irreducible (p.map (mapRingHom j))) (hd : 2 ≤ p.natDegree) (y : K⟮t⟯) :
    (p.map (aeval t).toRingHom).eval (y : Ω) ≠ 0 := by
  let t' := AdjoinSimple.gen K t
  let α := (aeval t' : K[X] →ₐ[K] K⟮t⟯).toRingHom
  let e := RatFunc.algEquivOfTranscendental t ht
  let v := (algebraMap F[X] (RatFunc F)).comp (mapRingHom j)
  have hv : Function.Injective v :=
    (IsFractionRing.injective F[X] (RatFunc F)).comp
      (Polynomial.map_injective _ j.injective)
  let u := (IsFractionRing.lift (K := RatFunc K) hv).comp e.symm.toRingHom
  have hu : u.comp α = v := by
    apply RingHom.ext
    intro q
    change IsFractionRing.lift hv (e.symm (aeval t' q)) = v q
    rw [RatFunc.algEquivOfTranscendental_symm_aeval, IsFractionRing.lift_algebraMap]
  have hval : (K⟮t⟯.val.toRingHom).comp α = (aeval t).toRingHom :=
    RingHom.ext fun q ↦ (aeval_algHom_apply K⟮t⟯.val t' q).symm
  intro hy
  have hzero : eval₂ α y p = 0 := by
    apply K⟮t⟯.val.toRingHom.injective
    rw [hom_eval₂, hval, map_zero]
    exact (eval_map _ _).symm.trans hy
  have hz := congrArg u hzero
  rw [hom_eval₂, hu, map_zero] at hz
  let P := p.map (mapRingHom j)
  have hdeg : P.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (f := mapRingHom j) (Polynomial.map_injective _ j.injective) p
  have hprim := hp.isPrimitive (by omega : P.natDegree ≠ 0)
  have hir : Irreducible (P.map (algebraMap F[X] (RatFunc F))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hp
  apply hir.not_isRoot_of_natDegree_ne_one (x := u y) (by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective F[X] (RatFunc F)), hdeg]
    omega)
  change (P.map (algebraMap F[X] (RatFunc F))).eval (u y) = 0
  rw [show P = p.map (mapRingHom j) by rfl, Polynomial.map_map, eval_map]
  exact hz

/-- A fresh transcendental over `H` keeps the intersection of `K(t)` with `H` equal to `K`. -/
private theorem mem_base_of_mem_both {Ω : Type*} [Field Ω] [CharZero Ω]
    {K H : IntermediateField ℚ Ω}
    (hKH : K ≤ H) {t x : Ω} (ht : Transcendental H t) (hx : x ∈ H) (hxt : x ∈ K⟮t⟯) : x ∈ K := by
  let j := (inclusion hKH).toRingHom
  let x' : H := ⟨x, hx⟩
  obtain ⟨p, q, he⟩ := (mem_adjoin_simple_iff _ _).mp hxt
  by_cases hz : aeval t q = 0
  · rw [hz, div_zero] at he
    exact he ▸ K.zero_mem
  have hpoly : p.map j = C x' * q.map j := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul, aeval_C, ← aeval_eq_aeval_map (φ := j) rfl p t,
      ← aeval_eq_aeval_map (φ := j) rfl q t]
    exact ((eq_div_iff hz).mp he).symm
  have hq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun e ↦ hz (by rw [e, map_zero]))
  have hcoeff := congrArg (fun r : H[X] ↦ r.coeff q.natDegree) hpoly
  simp only [coeff_map, coeff_C_mul, coeff_natDegree] at hcoeff
  have hquo : j (p.coeff q.natDegree / q.leadingCoeff) = x' := by
    rw [map_div₀, div_eq_iff ((map_ne_zero j).mpr hq)]
    exact hcoeff
  have hxq : ((p.coeff q.natDegree / q.leadingCoeff : K) : Ω) = x := congrArg Subtype.val hquo
  rw [← hxq]
  exact Subtype.property _

/-- Fresh transcendental parameters force the simultaneous Hilbert specialization requirement. -/
theorem dense_hilbert {Ambient : Type*} [Field Ambient] [CharZero Ambient]
    (fresh : ∀ E : IntermediateField ℚ Ambient, E.FG → ∃ t : Ambient, Transcendental E t)
    (A : IntermediateField ℚ Ambient) (s : Finset A[X][X]) (z : Finset Ambient) :
    Dense (HilReq A s z) := by
  classical
  apply dense_over
  intro c hA
  let K := c.field
  by_cases ok : ∃ (B : IntermediateField ℚ Ambient) (h : K ≤ B), ∀ p ∈ s,
      Irreducible (p.map (mapRingHom (inclusion (hA.trans h)).toRingHom)) ∧ 2 ≤ p.natDegree
  · obtain ⟨B, hKB, hB⟩ := ok
    let H := K ⊔ adjoin ℚ ((c.excluded ∪ z : Finset Ambient) : Set Ambient)
    obtain ⟨t, ht⟩ := fresh H (fg_sup c.fg (fg_adjoin_finset _))
    have hKH : K ≤ H := le_sup_left
    have htK : Transcendental K t := Transcendental.of_tower_top_of_subalgebra_le
      (A := K.toSubalgebra) (B := H.toSubalgebra) hKH ht
    have hno (p : A[X][X]) (hp : p ∈ s) (y : K⟮t⟯) : (specialize t p).eval (y : Ambient) ≠ 0 := by
      let q := p.map (mapRingHom (inclusion hA).toRingHom)
      have he : q.map (mapRingHom (inclusion hKB).toRingHom) =
          p.map (mapRingHom (inclusion (hA.trans hKB)).toRingHom) := by
        rw [show q = _ from rfl, Polynomial.map_map, mapRingHom_comp]
        rfl
      have hq : q.natDegree = p.natDegree := natDegree_map_eq_of_injective
        (f := mapRingHom (inclusion hA).toRingHom)
        (Polynomial.map_injective _ (inclusion hA).injective) p
      rw [← specialize_inclusion hA]
      exact no_generic_root (inclusion hKB).toRingHom t htK q (by rw [he]; exact (hB p hp).1)
        (by rw [hq]; exact (hB p hp).2) y
    let T := (K⟮t⟯).restrictScalars ℚ
    have hKT : K ≤ T := fun x hx ↦ (K⟮t⟯).algebraMap_mem (⟨x, hx⟩ : K)
    have hT : T.FG := by
      change ((adjoin K {t}).restrictScalars ℚ).FG
      rw [restrictScalars_adjoin_eq_sup]
      exact fg_sup c.fg (fg_adjoin_of_finite (Set.finite_singleton t))
    let roots := s.biUnion (fun p ↦ (specialize t p).roots.toFinset)
    have hprot (x : Ambient) (hx : x ∈ c.excluded ∪ z) : x ∈ H :=
      (le_sup_right : adjoin ℚ _ ≤ H) (subset_adjoin ℚ _ hx)
    let d : Condition Ambient := ⟨T, hT, c.excluded ∪ roots, by
      intro x hx hxt
      rcases Finset.mem_union.mp hx with hx | hx
      · exact c.avoids _ hx (mem_base_of_mem_both hKH ht (hprot x (Finset.mem_union_left _ hx)) hxt)
      · obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
        exact hno p hp ⟨x, hxt⟩ (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxp))⟩
    refine ⟨d, ⟨hKT, Finset.subset_union_left⟩, fun F hF _ _ ↦ ?_⟩
    refine ⟨t, hF.1 (mem_adjoin_simple_self K t), ?_, ?_⟩
    · intro hz
      exact ht (isAlgebraic_algebraMap (⟨t, hprot t (Finset.mem_union_right _ hz)⟩ : H))
    · intro p hp x hx hr
      have hn : specialize t p ≠ 0 := fun hz ↦ hno p hp 0 (by rw [hz]; exact eval_zero)
      exact hF.2 x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hp, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hr)⟩)) hx
  · exact ⟨c, le_rfl, fun F hF _ hg ↦ (ok ⟨F, hF.1, hg⟩).elim⟩

end MathlibExt.NumberTheory.Arboreal
