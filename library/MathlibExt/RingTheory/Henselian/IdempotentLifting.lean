/-
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
-/

/-
Adapted from https://github.com/anthropics/fermats-last-theorem, compared with the
source files at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`:
`Theorems/Thm_HenselianLocalRing_existsUnique_isIdempotentElem_mk_eq_of_moduleFinite.lean`
and
`P2M/Sol/S_HenselianLocalRing_existsUnique_isIdempotentElem_mk_eq_of_moduleFinite.lean`.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
Adaptations copyright (c) Meta Platforms, Inc. and affiliates, under the
license in the root LICENSE file.
-/

module

public import Mathlib.RingTheory.Henselian

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.MvPolynomial.Basic
import MathlibExt.RingTheory.Henselian.EtaleLift

/-!
# Lifting idempotents over a Henselian local ring

Over a Henselian local ring `R`, every idempotent of the closed fibre
`S ⧸ 𝔪 S` of a finite `R`-algebra `S` lifts to a unique idempotent of `S`.

For a monic `f : R[X]`, idempotents of `B[X] ⧸ (f)` correspond to `B`-points of
a fixed étale `R`-algebra, so Hensel's lemma for étale algebras lifts an
idempotent over the residue field to one over `R`; evaluating it at an element
of `S` that satisfies `f` gives existence. Uniqueness holds because `𝔪 S` lies
in the Jacobson radical of `S`. Only the lifting theorem is public.
-/

@[expose] public section

open Polynomial

namespace HenselIdem

universe u

section poly

variable {T : Type*} [CommRing T]

private noncomputable def poly {n : ℕ} (c : Fin n → T) : T[X] := ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private theorem coeff_poly_fin {n : ℕ} (c : Fin n → T) (i : Fin n) : (poly c).coeff i = c i := by
  simp [poly, Fin.val_eq_val]

private theorem poly_coeff_eq_of_degree_lt {n : ℕ} (p : T[X]) (hp : p.degree < n) :
    poly (fun i : Fin n => p.coeff i) = p :=
  (Polynomial.sum_fin (fun i a => C a * X ^ i) (by simp) hp).trans p.sum_C_mul_X_pow_eq

private theorem poly_map {n : ℕ} (c : Fin n → T) {T' : Type*} [CommRing T'] (φ : T →+* T') :
    (poly c).map φ = poly (fun i => φ (c i)) := by
  unfold poly
  simp [Polynomial.map_sum]

private theorem poly_injective {n : ℕ} {c c' : Fin n → T} (h : poly c = poly c') : c = c' := by
  funext i
  rw [← coeff_poly_fin c i, ← coeff_poly_fin c' i, h]

private theorem eq_of_dvd_sub_of_degree_lt {F p q : T[X]} (hF : F.Monic)
    (hp : p.degree < F.degree) (hq : q.degree < F.degree) (h : F ∣ p - q) : p = q := by
  apply sub_eq_zero.mp
  by_contra hne
  exact hF.not_dvd_of_degree_lt hne ((degree_sub_le p q).trans_lt (max_lt hp hq)) h

end poly

section scheme

variable {R : Type u} [CommRing R] (f : R[X])

private abbrev P : Type u := MvPolynomial (Fin f.natDegree) R

private noncomputable def genericElem : (P f)[X] :=
  poly (fun i : Fin f.natDegree => (MvPolynomial.X i : P f))

private noncomputable def idemRem : (P f)[X] :=
  (genericElem f * genericElem f - genericElem f) %ₘ (f.map (algebraMap R (P f)))

private noncomputable def idemIdeal : Ideal (P f) := Ideal.span (↑(idemRem f).coeffs : Set (P f))

private theorem idemIdeal_fg : (idemIdeal f).FG := ⟨(idemRem f).coeffs, rfl⟩

private abbrev E : Type u := P f ⧸ idemIdeal f

variable {f}

section points

variable {B : Type*} [CommRing B] [Algebra R B]

private noncomputable def elemOf (ψ : P f →ₐ[R] B) : B[X] :=
  poly (fun i : Fin f.natDegree => ψ (MvPolynomial.X i))

private theorem genericElem_map (ψ : P f →ₐ[R] B) :
    (genericElem f).map (ψ : P f →+* B) = elemOf ψ := by
  unfold genericElem elemOf
  rw [poly_map]
  rfl

private theorem map_algebraMap_map (ψ : P f →ₐ[R] B) :
    (f.map (algebraMap R (P f))).map (ψ : P f →+* B) = f.map (algebraMap R B) := by
  rw [Polynomial.map_map, AlgHom.comp_algebraMap]

private theorem idemRem_map (hf : f.Monic) (ψ : P f →ₐ[R] B) :
    (idemRem f).map (ψ : P f →+* B) =
      (elemOf ψ * elemOf ψ - elemOf ψ) %ₘ (f.map (algebraMap R B)) := by
  unfold idemRem
  rw [map_modByMonic _ (hf.map _), Polynomial.map_sub, Polynomial.map_mul, genericElem_map,
    map_algebraMap_map]

private theorem forall_idemIdeal_iff (hf : f.Monic) (ψ : P f →ₐ[R] B) :
    (∀ a ∈ idemIdeal f, ψ a = 0) ↔
      IsIdempotentElem (AdjoinRoot.mk (f.map (algebraMap R B)) (elemOf ψ)) := by
  have key : (∀ a ∈ idemIdeal f, ψ a = 0) ↔ (idemRem f).map (ψ : P f →+* B) = 0 := by
    constructor
    · intro h
      ext j
      rw [coeff_map, coeff_zero]
      by_cases hj : (idemRem f).coeff j = 0
      · rw [hj]; exact map_zero _
      · exact h _ (Ideal.subset_span (Polynomial.coeff_mem_coeffs hj))
    · intro h a ha
      unfold idemIdeal at ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro x hx
        obtain ⟨j, -, rfl⟩ := (Polynomial.mem_coeffs_iff).mp hx
        have := congrArg (fun q => q.coeff j) h
        simpa [coeff_map] using this
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  rw [key, idemRem_map hf, modByMonic_eq_zero_iff_dvd (hf.map _), IsIdempotentElem,
    ← map_mul, AdjoinRoot.mk_eq_mk]

private theorem elemOf_comp {B' : Type*} [CommRing B'] [Algebra R B'] (χ : B →ₐ[R] B')
    (ψ : P f →ₐ[R] B) :
    elemOf (χ.comp ψ) = (elemOf ψ).map (χ : B →+* B') := by
  unfold elemOf
  rw [poly_map]
  rfl

private theorem degree_elemOf_lt (ψ : P f →ₐ[R] B) : (elemOf ψ).degree < f.natDegree :=
  degree_sum_fin_lt _

private theorem degree_map_eq (hf : f.Monic) [Nontrivial B] :
    (f.map (algebraMap R B)).degree = f.natDegree := by
  rw [degree_eq_natDegree (hf.map _).ne_zero, hf.natDegree_map]

/-- For a monic polynomial `f` over a commutative ring `R` and a commutative `R`-algebra `B`,
two `R`-algebra maps from `E f` to `B` are equal if their associated polynomials agree modulo
the image of `f` in `B[X]`. -/
private theorem algHom_eq_of_mk_eq (hf : f.Monic) {ψ₁ ψ₂ : E f →ₐ[R] B}
    (h : AdjoinRoot.mk (f.map (algebraMap R B))
        (elemOf (ψ₁.comp (Ideal.Quotient.mkₐ R (idemIdeal f)))) =
      AdjoinRoot.mk (f.map (algebraMap R B))
        (elemOf (ψ₂.comp (Ideal.Quotient.mkₐ R (idemIdeal f))))) :
    ψ₁ = ψ₂ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Subsingleton.elim _ _
  rw [AdjoinRoot.mk_eq_mk] at h
  have hdeg := degree_map_eq (B := B) hf
  have heq := eq_of_dvd_sub_of_degree_lt (hf.map _) (hdeg ▸ degree_elemOf_lt _)
    (hdeg ▸ degree_elemOf_lt _) h
  exact congrFun (poly_injective heq) i

/-- For a monic polynomial over a commutative ring `R` and a commutative `R`-algebra `B`,
each `R`-algebra map from `E f` to `B` gives an idempotent modulo the image of `f` in `B[X]`. -/
private theorem isIdempotentElem_of_algHom (hf : f.Monic) (ψ : E f →ₐ[R] B) :
    IsIdempotentElem (AdjoinRoot.mk (f.map (algebraMap R B))
      (elemOf (ψ.comp (Ideal.Quotient.mkₐ R (idemIdeal f))))) := by
  apply (forall_idemIdeal_iff hf _).mp
  intro a ha
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- For a monic `g` over a commutative ring `B`, every class in `AdjoinRoot g` is `mk g y` for
some polynomial `y : B[X]` with `y.degree < g.natDegree`. -/
private theorem exists_degree_lt_mk_eq {g : B[X]} (hg : g.Monic)
    (x : AdjoinRoot g) : ∃ y : B[X], y.degree < g.natDegree ∧ AdjoinRoot.mk g y = x := by
  have hx := (AdjoinRoot.powerBasis' hg).basis.mem_span x
  rw [PowerBasis.coe_basis, PowerBasis.mem_span_pow'] at hx
  obtain ⟨y, hydeg, hyx⟩ := hx
  exact ⟨y, hydeg, (AdjoinRoot.aeval_eq y).symm.trans hyx.symm⟩

private theorem exists_algHom_of_isIdempotentElem (hf : f.Monic)
    (x : AdjoinRoot (f.map (algebraMap R B))) (hx : IsIdempotentElem x) :
    ∃ ψ : E f →ₐ[R] B, AdjoinRoot.mk (f.map (algebraMap R B))
      (elemOf (ψ.comp (Ideal.Quotient.mkₐ R (idemIdeal f)))) = x := by
  obtain ⟨y, hydeg, hyx⟩ := exists_degree_lt_mk_eq (hf.map (algebraMap R B)) x
  let χ : P f →ₐ[R] B := MvPolynomial.aeval (fun i : Fin f.natDegree => y.coeff i)
  have hχ : elemOf χ = y := by
    simp only [elemOf, χ, MvPolynomial.aeval_X]
    exact poly_coeff_eq_of_degree_lt y (hydeg.trans_le (Nat.cast_le.mpr natDegree_map_le))
  have hkill : ∀ a ∈ idemIdeal f, χ a = 0 := by
    rw [forall_idemIdeal_iff hf, hχ, hyx]
    exact hx
  refine ⟨Ideal.Quotient.liftₐ (idemIdeal f) χ hkill, ?_⟩
  rw [Ideal.Quotient.liftₐ_comp, hχ, hyx]

end points

private theorem formallyEtale_E (hf : f.Monic) : Algebra.FormallyEtale R (E f) := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ J hJ
  have hFG : (f.map (algebraMap R B)).map (Ideal.Quotient.mk J) = f.map (algebraMap R (B ⧸ J)) := by
    rw [Polynomial.map_map]
    rfl
  let F := f.map (algebraMap R B)
  let eFG := Ideal.quotEquivOfEq (congrArg (fun p => Ideal.span {p}) hFG)
  let e := (AdjoinRoot.quotEquivQuotMap F J).toRingEquiv.trans eFG
  let red : AdjoinRoot F →+* AdjoinRoot (f.map (algebraMap R (B ⧸ J))) :=
    e.toRingHom.comp (Ideal.Quotient.mk _)
  have hred : ∀ χ : P f →ₐ[R] B,
      red (AdjoinRoot.mk F (elemOf χ)) =
        AdjoinRoot.mk _ (elemOf ((Ideal.Quotient.mkₐ R J).comp χ)) := by
    intro χ
    rw [elemOf_comp]
    exact congrArg eFG (AdjoinRoot.quotEquivQuotMap_apply_mk F (elemOf χ) J)
  have hker : ∀ x ∈ RingHom.ker red, IsNilpotent x := by
    intro x hx
    have hker_eq : RingHom.ker red = J.map (AdjoinRoot.of F) :=
      (RingHom.ker_equiv_comp (Ideal.Quotient.mk _) e).trans Ideal.mk_ker
    rw [hker_eq] at hx
    have hx2 := Ideal.pow_mem_pow hx 2
    rw [← Ideal.map_pow, hJ, Ideal.map_bot] at hx2
    exact ⟨2, Ideal.mem_bot.mp hx2⟩
  constructor
  · intro ψ₁ ψ₂ h
    apply algHom_eq_of_mk_eq hf
    apply eq_of_isNilpotent_sub_of_isIdempotentElem (isIdempotentElem_of_algHom hf ψ₁)
      (isIdempotentElem_of_algHom hf ψ₂)
    apply hker
    rw [RingHom.mem_ker, map_sub, hred, hred, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, h,
      sub_self]
  · intro g
    have hi := isIdempotentElem_of_algHom hf g
    have hsurj : Function.Surjective red := e.surjective.comp Ideal.Quotient.mk_surjective
    obtain ⟨x, hx, hxred⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent red hker _
      (RingHom.mem_range.mpr (hsurj _)) hi
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_isIdempotentElem hf x hx
    refine ⟨ψ, ?_⟩
    apply algHom_eq_of_mk_eq hf
    rw [← hxred, ← hψ, hred, AlgHom.comp_assoc]

private theorem etale_E (hf : f.Monic) : Algebra.Etale R (E f) :=
  { formallyEtale := formallyEtale_E hf
    finitePresentation := Algebra.FinitePresentation.quotient (idemIdeal_fg f) }

end scheme

section hensel

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

open IsLocalRing

/-- For a monic polynomial `f` over a Henselian local ring `R`, any idempotent modulo the
reduction of `f` over the residue field lifts to a polynomial over `R` idempotent modulo `f`. -/
private theorem exists_dvd_and_mk_map_residue_eq {f : R[X]} (hf : f.Monic)
    (x : AdjoinRoot (f.map (residue R))) (hx : IsIdempotentElem x) :
    ∃ e : R[X], f ∣ e * e - e ∧ AdjoinRoot.mk (f.map (residue R)) (e.map (residue R)) = x := by
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isIdempotentElem (B := ResidueField R) hf x hx
  have : Algebra.Etale R (E f) := etale_E hf
  obtain ⟨ψ, hψ⟩ := HenselianLocalRing.exists_algHom_lift_of_etale (E f) φ
  let χ := ψ.comp (Ideal.Quotient.mkₐ R (idemIdeal f))
  refine ⟨elemOf χ, ?_, ?_⟩
  · have hi := isIdempotentElem_of_algHom hf ψ
    rw [IsIdempotentElem, ← map_mul, AdjoinRoot.mk_eq_mk, Algebra.algebraMap_self,
      Polynomial.map_id] at hi
    exact hi
  · have hχ : (Algebra.ofId R (ResidueField R)).comp χ =
        φ.comp (Ideal.Quotient.mkₐ R (idemIdeal f)) := AlgHom.ext fun a => hψ _
    rw [← hχ, elemOf_comp] at hφ
    exact hφ

end hensel

section finite

open IsLocalRing

variable {R : Type u} [CommRing R]

private theorem exists_isIdempotentElem_of_isArtinianRing {C : Type*} [CommRing C]
    [IsArtinianRing C] (c : C) : ∃ (N : ℕ) (d : C), 1 ≤ N ∧ IsIdempotentElem (d * c ^ N) ∧
      c ^ N = (d * c ^ N) * c ^ N := by
  let g : ℕ →o (Ideal C)ᵒᵈ :=
    ⟨fun k => OrderDual.toDual (Ideal.span {c ^ k}), fun k m hkm =>
      OrderDual.toDual_le_toDual.mpr
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow c hkm))⟩
  obtain ⟨N₀, hN₀⟩ := IsArtinian.monotone_stabilizes g
  set N := N₀ + 1 with hN
  have hst : Ideal.span {c ^ N} = Ideal.span {c ^ (2 * N)} := by
    have h1 := hN₀ N (by omega)
    have h2 := hN₀ (2 * N) (by omega)
    have : g N = g (2 * N) := h1.symm.trans h2
    exact OrderDual.toDual.injective this
  have hmem : c ^ N ∈ Ideal.span {c ^ (2 * N)} := hst ▸ Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨N, d, by omega, ?_, ?_⟩
  · unfold IsIdempotentElem
    calc d * c ^ N * (d * c ^ N) = d * (d * c ^ (2 * N)) := by ring
      _ = d * c ^ N := by rw [hd]
  · calc c ^ N = d * c ^ (2 * N) := hd.symm
      _ = d * c ^ N * c ^ N := by ring

private theorem map_maximalIdeal_le_jacobson [IsLocalRing R] {S : Type*} [CommRing S] [Algebra R S]
    [Module.Finite R S] :
    (maximalIdeal R).map (algebraMap R S) ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.jacobson, le_sInf_iff]
  rintro 𝔫 ⟨-, h𝔫⟩
  rw [Ideal.map_le_iff_le_comap]
  have : (𝔫.comap (algebraMap R S)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) 𝔫
  rw [IsLocalRing.eq_maximalIdeal this]

private theorem eq_of_sub_mem_jacobson {S : Type*} [CommRing S] {e₁ e₂ : S}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (h : e₁ - e₂ ∈ Ideal.jacobson (⊥ : Ideal S)) :
    e₁ = e₂ := by
  have h3 : (e₁ - e₂) ^ 3 = e₁ - e₂ := by
    have h1 := he₁.eq
    have h2 := he₂.eq
    have : (e₁ - e₂) ^ 3 =
        e₁ * e₁ * e₁ - 3 * (e₁ * e₁) * e₂ + 3 * e₁ * (e₂ * e₂) - e₂ * e₂ * e₂ := by ring
    rw [this, h1, h1, h2, h2]
    ring
  have hsq : (e₁ - e₂) ^ 2 ∈ Ideal.jacobson (⊥ : Ideal S) :=
    Ideal.pow_mem_of_mem _ h 2 (by norm_num)
  have hu : IsUnit ((e₁ - e₂) ^ 2 * (-1) + 1) := Ideal.mem_jacobson_bot.mp hsq (-1)
  have hzero : (e₁ - e₂) * ((e₁ - e₂) ^ 2 * (-1) + 1) = 0 := by
    have : (e₁ - e₂) * ((e₁ - e₂) ^ 2 * (-1) + 1) = (e₁ - e₂) - (e₁ - e₂) ^ 3 := by ring
    rw [this, h3, sub_self]
  have := (IsUnit.mul_left_eq_zero hu).mp hzero
  exact sub_eq_zero.mp this

variable [HenselianLocalRing R]

private theorem existsUnique_isIdempotentElem_mk_eq {S : Type*} [CommRing S] [Algebra R S]
    [Module.Finite R S]
    (ē : S ⧸ (maximalIdeal R).map (algebraMap R S)) (hē : IsIdempotentElem ē) :
    ∃! e : S, IsIdempotentElem e ∧
      Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) e = ē := by

  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective ē
  set 𝔪S := (maximalIdeal R).map (algebraMap R S) with h𝔪S
  obtain ⟨f, hf, hfs⟩ : IsIntegral R s := Algebra.IsIntegral.isIntegral s

  set κ := ResidueField R
  set j : κ →+* S ⧸ 𝔪S := Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk 𝔪S).comp (algebraMap R S)) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha) with hj
  have hjres : j.comp (residue R) = (Ideal.Quotient.mk 𝔪S).comp (algebraMap R S) := by
    ext a; rfl

  set fκ : κ[X] := f.map (residue R) with hfκ
  have hfκm : fκ.Monic := hf.map _
  have hπ0 : fκ.eval₂ j (Ideal.Quotient.mk 𝔪S s) = 0 := by
    rw [hfκ, Polynomial.eval₂_map, hjres, ← Polynomial.hom_eval₂, hfs, map_zero]
  set π : AdjoinRoot fκ →+* S ⧸ 𝔪S := AdjoinRoot.lift j (Ideal.Quotient.mk 𝔪S s) hπ0 with hπ
  have hπroot : π (AdjoinRoot.root fκ) = Ideal.Quotient.mk 𝔪S s := by
    rw [hπ, AdjoinRoot.lift_root]
  have hπmk : ∀ p : R[X], π (AdjoinRoot.mk fκ (p.map (residue R))) =
      Ideal.Quotient.mk 𝔪S (p.eval₂ (algebraMap R S) s) := by
    intro p
    rw [hπ, AdjoinRoot.lift_mk, Polynomial.eval₂_map, hjres, ← Polynomial.hom_eval₂]

  haveI : Module.Finite κ (AdjoinRoot fκ) := hfκm.finite_adjoinRoot
  haveI : IsArtinianRing (AdjoinRoot fκ) := IsArtinianRing.of_finite κ (AdjoinRoot fκ)
  obtain ⟨N, d, hN1, hε, hcN⟩ := exists_isIdempotentElem_of_isArtinianRing (AdjoinRoot.root fκ)
  set ε := d * AdjoinRoot.root fκ ^ N with hεdef

  have hb : IsIdempotentElem (Ideal.Quotient.mk 𝔪S s) := hē
  have hπcN : π (AdjoinRoot.root fκ ^ N) = Ideal.Quotient.mk 𝔪S s := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [map_pow, hπroot, hb.pow_succ_eq]
  have hπε : π ε = Ideal.Quotient.mk 𝔪S s := by
    have ha : π ε * Ideal.Quotient.mk 𝔪S s = π ε := by
      rw [hεdef, map_mul, hπcN, mul_assoc, hb.eq]
    have hb' : Ideal.Quotient.mk 𝔪S s = π ε * Ideal.Quotient.mk 𝔪S s := by
      conv_lhs => rw [← hπcN, hcN, map_mul, hπcN]
    rw [← ha, ← hb']

  obtain ⟨e, hediv, hemap⟩ := exists_dvd_and_mk_map_residue_eq hf ε hε

  have hidem' : IsIdempotentElem (e.eval₂ (algebraMap R S) s) := by
    obtain ⟨t, ht⟩ := hediv
    have := congrArg (fun p => p.eval₂ (algebraMap R S) s) ht
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, hfs, zero_mul] at this
    exact sub_eq_zero.mp this
  have hmk : Ideal.Quotient.mk 𝔪S (e.eval₂ (algebraMap R S) s) = Ideal.Quotient.mk 𝔪S s := by
    rw [← hπmk, hemap, hπε]
  refine ⟨e.eval₂ (algebraMap R S) s, ⟨hidem', hmk⟩, ?_⟩
  rintro e' ⟨he', he'mk⟩
  apply eq_of_sub_mem_jacobson he' hidem'
  exact map_maximalIdeal_le_jacobson (R := R) (Ideal.Quotient.eq.mp (he'mk.trans hmk.symm))

end finite

end HenselIdem

universe u v

/-- **Idempotents of the closed fibre lift uniquely.** Over a Henselian local
ring `R`, every idempotent of the closed fibre `S ⧸ 𝔪 S` of a finite
`R`-algebra `S`, where `𝔪` is the maximal ideal of `R`, lifts to a unique
idempotent of `S`. -/
theorem HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S]
    (ē : S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) (hē : IsIdempotentElem ē) :
    ∃! e : S, IsIdempotentElem e ∧
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) e = ē :=
  HenselIdem.existsUnique_isIdempotentElem_mk_eq ē hē
