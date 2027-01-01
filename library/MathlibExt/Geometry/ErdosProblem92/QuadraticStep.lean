/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.LinearCombination

/-!
# Integral families in quadratic towers

At each step we may return to a basis of the full ring of integers. The determinant
of the displayed family controls both the field discriminant and the primes at
which agreement on that family detects equality of maps on all integers.
-/

open Module Matrix
open scoped nonZeroDivisors

namespace NumberField

variable {L K : Type*} [Field L] [NumberField L] [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem family_discr (v : ι → 𝓞 L) (e : ι ≃ (L →ₐ[ℚ] ℂ)) :
    (Algebra.discr ℤ v : ℂ) =
      (Algebra.embeddingsMatrixReindex ℚ ℂ (fun i ↦ (v i : L)) e).det ^ 2 := by
  have ht : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i ↦ (v i : L)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, RingOfIntegers.coe_eq_algebraMap, ← map_mul]
    exact (Algebra.trace_localization ℤ ℤ⁰ _).symm
  rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, Algebra.discr_def,
    Algebra.discr_def, ← ht, ← RingHom.map_det]
  simp

private theorem family_index (v : ι → 𝓞 L) (e : ι ≃ (L →ₐ[ℚ] ℂ)) :
    ∃ b : Basis ι ℤ (𝓞 L), Algebra.discr ℤ v = (b.toMatrix v).det ^ 2 * discr L := by
  let b := RingOfIntegers.basis L
  let c := b.reindex (Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans
    ((RingOfIntegers.rank L).trans ((AlgHom.card ℚ L ℂ).symm.trans (Fintype.card_congr e).symm))))
  refine ⟨c, ?_⟩
  have hc := Algebra.discr_of_matrix_vecMul c (c.toMatrix v)
  rwa [c.toMatrix_map_vecMul, discr_eq_discr L c] at hc

omit [NumberField L] in
private theorem family_ext {R : Type*} [CommRing R] (b : Basis ι ℤ (𝓞 L)) (v : ι → 𝓞 L)
    (hu : IsUnit ((b.toMatrix v).det : R)) (f g : 𝓞 L →+* R) (h : ∀ i, f (v i) = g (v i)) :
    f = g := by
  let C := (algebraMap ℤ R).mapMatrix (b.toMatrix v)
  have hc : IsUnit C := by
    unfold C
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hu
  have eval (φ : 𝓞 L →+* R) : (φ ∘ b) ᵥ* C = φ ∘ v := by
    funext i
    have hφ := φ.map_vecMul ((b.toMatrix v).map (algebraMap ℤ (𝓞 L))) b i
    rw [b.toMatrix_map_vecMul, Matrix.map_map] at hφ
    have hmap : φ ∘ algebraMap ℤ (𝓞 L) = algebraMap ℤ R := by ext; simp
    rw [hmap] at hφ
    exact hφ.symm
  have he : f ∘ b = g ∘ b := Matrix.vecMul_injective_of_isUnit hc
    ((eval f).trans ((funext h).trans (eval g).symm))
  ext x
  rw [← b.sum_repr x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [map_zsmul, show f (b i) = g (b i) from congrFun he i]

private theorem block_det (A : Matrix ι ι ℂ) (p q : ι → ℂ) :
    (fromBlocks A A (A * diagonal p) (A * diagonal q)).det ^ 2 =
      (A.det ^ 2) ^ 2 * ∏ i, (q i - p i) ^ 2 := by
  have he : fromBlocks A A (A * diagonal p) (A * diagonal q) =
      fromBlocks A 0 (A * diagonal p) (A * (diagonal q - diagonal p)) *
        fromBlocks (1 : Matrix ι ι ℂ) 1 0 1 := by
    rw [fromBlocks_multiply, mul_sub]
    simp
  rw [he, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_mul, diagonal_sub,
    det_diagonal, Finset.prod_pow]
  simp only [det_one]
  ring

variable [Algebra L K]

private theorem two_lifts (hd : finrank L K = 2) (h : 𝓞 K)
    (hg : Algebra.adjoin L {(h : K)} = ⊤) (a u : 𝓞 L)
    (hs : (2 * (h : K) - algebraMap L K a) ^ 2 = algebraMap L K u) (σ : L →ₐ[ℚ] ℂ) :
    ∃ f g : K →ₐ[ℚ] ℂ, f.domRestrict L = σ ∧ g.domRestrict L = σ ∧
      f ≠ g ∧ (g h - f h) ^ 2 = σ u := by
  classical
  let := σ.toRingHom.toAlgebra
  let E : Fin 2 ≃ (K →ₐ[L] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,
    AlgHom.card, hd])
  let f := E 0
  let g := E 1
  have hne : f h ≠ g h := by
    intro hc
    have he : f = g := AlgHom.ext_of_adjoin_eq_top hg (by
      intro x hx
      obtain rfl : x = (h : K) := hx
      exact hc)
    exact zero_ne_one (E.injective he)
  refine ⟨f.restrictScalars ℚ, g.restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · ext x
    exact f.commutes x
  · ext x
    exact g.commutes x
  · exact fun he ↦ hne (DFunLike.congr_fun he (h : K))
  · have hf := congrArg f hs
    have hk := congrArg g hs
    simp only [map_pow, map_sub, map_mul, map_ofNat, AlgHom.commutes] at hf hk
    change (g h - f h) ^ 2 = algebraMap L ℂ u
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hf.trans hk.symm) with he | he
    · exact (hne (by linear_combination he / 2)).elim
    · rw [← hf, show g h - f h = -(2 * f h - algebraMap L ℂ a) by linear_combination he / 2,
        neg_sq]

omit [DecidableEq ι] [Fintype ι] in
private theorem pair_lifts (hd : finrank L K = 2) (h : 𝓞 K)
    (hg : Algebra.adjoin L {(h : K)} = ⊤) (a u : 𝓞 L)
    (hs : (2 * (h : K) - algebraMap L K a) ^ 2 = algebraMap L K u) (e : ι ≃ (L →ₐ[ℚ] ℂ)) :
    ∃ E : (ι ⊕ ι) ≃ (K →ₐ[ℚ] ℂ), ∀ i,
      (E (.inl i)).domRestrict L = e i ∧ (E (.inr i)).domRestrict L = e i ∧
        (E (.inr i) h - E (.inl i) h) ^ 2 = e i u := by
  classical
  let := Fintype.ofEquiv (L →ₐ[ℚ] ℂ) e.symm
  choose f g hf hg' hne hs' using fun i ↦ two_lifts hd h hg a u hs (e i)
  let F := Sum.elim f g
  have hinj : Function.Injective F := by
    rintro (i | i) (j | j) hij <;>
      have hres := congrArg (fun φ : K →ₐ[ℚ] ℂ ↦ φ.domRestrict L) hij <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, hf, hg'] at hres <;>
      obtain rfl := e.injective hres
    · rfl
    · exact (hne _ hij).elim
    · exact (hne _ hij.symm).elim
    · rfl
  have hcard : Fintype.card (ι ⊕ ι) = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_sum, Fintype.card_congr e, AlgHom.card, AlgHom.card,
      ← Module.finrank_mul_finrank ℚ L K, hd, mul_two]
  refine ⟨Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨hinj, hcard⟩), fun i ↦ ⟨hf i, hg' i, hs' i⟩⟩

/-- Let `K/L` have degree two and let the integral generator `h` satisfy
`(2h − a)² = u` for integers `a,u` of `L`. For a family `v` of integers of `L` indexed
by its complex embeddings, the discriminant of the two blocks `v, vh` is the square
of the discriminant of `v` times the norm of `u` to the rationals. -/
public theorem discr_quadratic_family (hd : finrank L K = 2) (h : 𝓞 K)
    (hg : Algebra.adjoin L {(h : K)} = ⊤) (a u : 𝓞 L)
    (hs : (2 * (h : K) - algebraMap L K a) ^ 2 = algebraMap L K u)
    (v : ι → 𝓞 L) (e : ι ≃ (L →ₐ[ℚ] ℂ)) :
    Algebra.discr ℤ (Sum.elim (fun i ↦ algebraMap (𝓞 L) (𝓞 K) (v i))
      (fun i ↦ algebraMap (𝓞 L) (𝓞 K) (v i) * h)) =
      Algebra.discr ℤ v ^ 2 * Algebra.norm ℤ u := by
  obtain ⟨E, hE⟩ := pair_lifts hd h hg a u hs e
  let w := Sum.elim (fun i ↦ algebraMap (𝓞 L) (𝓞 K) (v i))
    (fun i ↦ algebraMap (𝓞 L) (𝓞 K) (v i) * h)
  let A := Algebra.embeddingsMatrixReindex ℚ ℂ (fun i ↦ (v i : L)) e
  let p := fun i ↦ E (.inl i) h
  let q := fun i ↦ E (.inr i) h
  have hmat : Algebra.embeddingsMatrixReindex ℚ ℂ (fun i ↦ (w i : K)) E =
      fromBlocks A A (A * diagonal p) (A * diagonal q) := by
    ext (i | i) (j | j)
    · exact DFunLike.congr_fun (hE j).1 (v i : L)
    · exact DFunLike.congr_fun (hE j).2.1 (v i : L)
    · rw [fromBlocks_apply₂₁, mul_diagonal]
      change E (.inl j) (algebraMap L K (v i) * (h : K)) = _
      rw [map_mul, show E (.inl j) (algebraMap L K (v i)) = e j (v i) from
        DFunLike.congr_fun (hE j).1 (v i : L)]
      rfl
    · rw [fromBlocks_apply₂₂, mul_diagonal]
      change E (.inr j) (algebraMap L K (v i) * (h : K)) = _
      rw [map_mul, show E (.inr j) (algebraMap L K (v i)) = e j (v i) from
        DFunLike.congr_fun (hE j).2.1 (v i : L)]
      rfl
  have hn : (Algebra.norm ℤ u : ℂ) = ∏ i, (q i - p i) ^ 2 := by
    have hu : Algebra.norm ℚ (u : L) = algebraMap ℤ ℚ (Algebra.norm ℤ u) :=
      Algebra.norm_localization ℤ ℤ⁰ u
    have hu' : algebraMap ℚ ℂ (Algebra.norm ℚ (u : L)) = (Algebra.norm ℤ u : ℂ) := by
      rw [hu]
      simp
    rw [← hu', Algebra.norm_eq_prod_embeddings]
    exact (Fintype.prod_equiv e (fun i ↦ (q i - p i) ^ 2) (fun σ ↦ σ u)
      (fun i ↦ (hE i).2.2)).symm
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, Int.cast_pow, family_discr w E, family_discr v e, hmat, block_det, hn]

/-- Suppose `K/L` is quadratic and generated by an integer `h` satisfying `(2h − a)² = u`
for integers `a,u` of `L`. The discriminant of `K` divides the square of the discriminant
of `L` times the norm of `u`. In prime characteristic not dividing that product, two ring
maps from the integers of `K` agreeing on the integers of `L` and at `h` agree everywhere. -/
public theorem quadratic_discr_and_ext (hd : finrank L K = 2) (h : 𝓞 K)
    (hg : Algebra.adjoin L {(h : K)} = ⊤) (a u : 𝓞 L)
    (hs : (2 * (h : K) - algebraMap L K a) ^ 2 = algebraMap L K u) :
    discr K ∣ discr L ^ 2 * Algebra.norm ℤ u ∧
      ∀ {p : ℕ}, p.Prime → ¬ (p : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ u →
        ∀ {R : Type*} [CommRing R] [CharP R p] (f g : 𝓞 K →+* R),
          (∀ x : 𝓞 L, f (algebraMap (𝓞 L) (𝓞 K) x) = g (algebraMap (𝓞 L) (𝓞 K) x)) →
          f h = g h → f = g := by
  classical
  let b := RingOfIntegers.basis L
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans
    ((RingOfIntegers.rank L).trans (AlgHom.card ℚ L ℂ).symm))
  let v := Sum.elim (fun i ↦ algebraMap (𝓞 L) (𝓞 K) (b i))
    (fun i ↦ algebraMap (𝓞 L) (𝓞 K) (b i) * h)
  obtain ⟨E, _⟩ := pair_lifts hd h hg a u hs e
  obtain ⟨c, hc⟩ := family_index v E
  have he : discr L ^ 2 * Algebra.norm ℤ u = (c.toMatrix v).det ^ 2 * discr K :=
    (discr_quadratic_family hd h hg a u hs b e).symm.trans hc
  rw [he]
  refine ⟨dvd_mul_left _ _, ?_⟩
  intro p hp hnd R _ _ f g hL hh
  have hu : IsUnit ((c.toMatrix v).det : R) := by
    refine (CharP.isUnit_intCast_iff hp).mpr fun hdiv ↦ hnd ?_
    exact dvd_mul_of_dvd_left (hdiv.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  apply family_ext c v hu f g
  rintro (i | i)
  · exact hL _
  · simp only [v, Sum.elim_inr, map_mul, hL, hh]

end NumberField
