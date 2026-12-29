/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.Algebra.Polynomial.Wronskian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.AlgebraicGeometry.SecantConjecture.ConeExpansion
import MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian

/-!
# Tuples of polynomials whose Wronskian has only real roots

If all the complex roots of the Wronskian of a tuple `f` of `p > 0` complex polynomials are real,
and the Wronskian is not zero, then the span of `f` is stable under complex conjugation of the
coefficients (`conj_mem_span_of_wronskian_roots_real`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- The tuple translated by `s`. -/
def translate (s : ℂ) (f : Fin p → ℂ[X]) : Fin p → ℂ[X] := fun a => (f a).comp (X + C s)

lemma iterate_derivative_shift (s : ℂ) (f : ℂ[X]) (c : ℕ) :
    derivative^[c] (f.comp (X + C s)) = (derivative^[c] f).comp (X + C s) := by
  have h : Function.Semiconj (fun f : ℂ[X] => f.comp (X + C s)) derivative derivative :=
    fun f => by simp [derivative_comp]
  exact (h.iterate_right c f).symm

lemma wronskian_translate (s : ℂ) (f : Fin p → ℂ[X]) :
    Wr (translate s f) = (Wr f).comp (X + C s) := by
  rw [wronskian_eq_det, wronskian_eq_det, ← coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext1 a c
  simp only [of_apply, translate, iterate_derivative_shift, RingHom.mapMatrix_apply,
    Matrix.map_apply, coe_compRingHom_apply]

/-- If the Wronskian is nonzero and all its roots are real, the evaluation determinants at distinct
points to the right of some real number are nonzero real multiples of its leading coefficient. -/
lemma exists_real_det_eval (hp : 0 < p) (f : Fin p → ℂ[X]) (hf : Wr f ≠ 0)
    (hreal : ∀ r : ℂ, (Wr f).eval r = 0 → r.im = 0) :
    ∃ s : ℝ, ∀ y : Fin p → ℝ, (∀ j, 0 < y j) → Function.Injective y →
      ∃ r : ℝ, r ≠ 0 ∧ (Matrix.of fun i j => (f i).eval ((s + y j : ℝ) : ℂ)).det =
        (Wr f).leadingCoeff * r := by
  -- a real number beyond all roots
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ r : ℂ, (Wr f).eval r = 0 → r.re < s := by
    obtain ⟨B, hB⟩ := ((Wr f).roots.toFinset.image Complex.re).exists_le
    refine ⟨B + 1, fun r hr => ?_⟩
    have := hB r.re (Finset.mem_image.mpr ⟨r, by rw [Multiset.mem_toFinset, mem_roots hf]; exact hr,
        rfl⟩)
    linarith
  have hwr : Wr (translate (s : ℂ) f) ≠ 0 := by
    rw [wronskian_translate]
    intro h0
    apply hf
    have := congrArg (fun P : ℂ[X] => P.comp (X - C (s : ℂ))) h0
    simpa [comp_assoc] using this
  have hlc : (Wr (translate (s : ℂ) f)).leadingCoeff = (Wr f).leadingCoeff := by
    rw [wronskian_translate, leadingCoeff_comp (by simp)]; simp
  obtain ⟨n, z, hz, h⟩ := exists_cone_expansion hp (translate (s : ℂ) f) hwr
  have hzpos : ∀ j, ∃ t : ℝ, 0 < t ∧ z j = t := by
    intro j
    have h1 : (Wr f).eval (-z j + s) = 0 := by
      have h2 : (Wr (translate (s : ℂ) f)).eval (-z j) = 0 := by
        rw [hz, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
      rw [wronskian_translate, eval_comp] at h2
      simpa using h2
    have h3 := hreal _ h1
    have h4 := hs _ h1
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, add_zero, neg_eq_zero] at h3
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h4
    exact ⟨(z j).re, by linarith, by apply Complex.ext <;> simp [h3]⟩
  choose t ht htz using hzpos
  refine ⟨s, fun y hy0 hy => ?_⟩
  set σ := Tuple.sort y with hσ
  have hmono : StrictMono (y ∘ σ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp σ.injective)
  obtain ⟨q, hq0, hq1, hq2⟩ := h (y ∘ σ) (fun j => hy0 _) hmono
  have hdet : (Matrix.of fun i j => (f i).eval ((s + y (σ j) : ℝ) : ℂ)).det =
      (Equiv.Perm.sign σ : ℤ) * (Matrix.of fun i j => (f i).eval ((s + y j : ℝ) : ℂ)).det := by
    exact Matrix.det_permute' σ (Matrix.of fun i j => (f i).eval ((s + y j : ℝ) : ℂ))
  have hpos : 0 < ∑ S, q S * ∏ j ∈ Sᶜ, t j :=
    Finset.sum_pos' (fun S _ => mul_nonneg (hq0 S) (Finset.prod_nonneg fun j _ => (ht j).le))
      ⟨∅, Finset.mem_univ _, mul_pos hq1 (Finset.prod_pos fun j _ => ht j)⟩
  have hval : (Matrix.of fun i j => (f i).eval ((s + y (σ j) : ℝ) : ℂ)).det =
      (Wr f).leadingCoeff * ((∑ S, q S * ∏ j ∈ Sᶜ, t j : ℝ) : ℂ) := by
    rw [← hlc]
    have h5 : (Matrix.of fun i j => (f i).eval ((s + y (σ j) : ℝ) : ℂ)) =
        Matrix.of fun i j => (translate (s : ℂ) f i).eval (((y ∘ σ) j : ℝ) : ℂ) := by
      ext i j
      simp only [of_apply, translate, eval_comp, eval_add, eval_X, eval_C, Function.comp]
      congr 1; push_cast; ring
    rw [h5, hq2]
    congr 1
    push_cast
    simp only [htz]
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ S, q S * ∏ j ∈ Sᶜ, t j, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign σ).ne_zero) hpos.ne'
  · rw [hval] at hdet
    have := congrArg (fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * x) hdet
    simp only [← mul_assoc, hsq, one_mul] at this
    rw [← this]; push_cast; ring

/-- If `p > 0`, `Wr f ≠ 0` and its roots are real, the conjugate of `f a` is in the span of `f`. -/
public theorem conj_mem_span_of_wronskian_roots_real (hp : 0 < p) (f : Fin p → ℂ[X]) (hf : Wr f ≠ 0)
    (hreal : ∀ r : ℂ, (Wr f).eval r = 0 → r.im = 0) (a : Fin p) :
    (f a).map (starRingEnd ℂ) ∈ Submodule.span ℂ (Set.range f) := by
  obtain ⟨s, hs⟩ := exists_real_det_eval hp f hf hreal
  set y₀ : Fin p → ℝ := fun j => (j : ℝ) + 1 with hy₀
  have hy₀0 : ∀ j, 0 < y₀ j := fun j => by simp only [hy₀]; positivity
  have hy₀i : Function.Injective y₀ := fun i j h => by
    simp only [hy₀, add_left_inj, Nat.cast_inj] at h; exact Fin.ext h
  obtain ⟨r, hr, hr'⟩ := hs y₀ hy₀0 hy₀i
  set M : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j => (f i).eval ((s + y₀ j : ℝ) : ℂ) with hM
  have hlc : (Wr f).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hdet : M.det ≠ 0 := by rw [hr']; exact mul_ne_zero hlc hrc
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  set L : Fin p → ℂ[X] := fun j => ∑ i, C (M⁻¹ j i) * f i with hL
  have hLspan : ∀ j, L j ∈ Submodule.span ℂ (Set.range f) := by
    intro j
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- the dual basis is real
  have hLreal : ∀ j, (L j).map (starRingEnd ℂ) = L j := by
    intro j
    have hval : ∀ u : ℝ, (p : ℝ) + 1 < u →
        ∃ t : ℝ, (L j).eval ((s + u : ℝ) : ℂ) = t := by
      intro u hu1
      have h1 : (L j).eval ((s + u : ℝ) : ℂ) =
          (M.det)⁻¹ * (M.updateCol j fun i => (f i).eval ((s + u : ℝ) : ℂ)).det := by
        rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hL]
        simp only [eval_finsetSum, eval_mul, eval_C, mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', mul_assoc]
      have h2 : (M.updateCol j fun i => (f i).eval ((s + u : ℝ) : ℂ)) =
          Matrix.of fun i k => (f i).eval ((s + Function.update y₀ j u k : ℝ) : ℂ) := by
        ext i k
        rw [Matrix.updateCol_apply, of_apply]
        split_ifs with hk
        · rw [hk, Function.update_self]
        · rw [Function.update_of_ne hk, hM, of_apply]
      have hlt : ∀ k : Fin p, y₀ k < u := fun k => by
        have : ((k : ℕ) : ℝ) < p := by exact_mod_cast k.isLt
        simp only [hy₀]; linarith
      obtain ⟨r₂, -, hr₂⟩ := hs (Function.update y₀ j u) (fun k => by
          rcases eq_or_ne k j with rfl | hk
          · rw [Function.update_self]; exact (hy₀0 k).trans (hlt k)
          · rw [Function.update_of_ne hk]; exact hy₀0 k) (by
          intro k k' hkk
          rcases eq_or_ne k j with rfl | hk <;> rcases eq_or_ne k' k with rfl | hk'
          · rfl
          · rw [Function.update_self, Function.update_of_ne hk'] at hkk
            exact absurd hkk (hlt k').ne'
          · rfl
          · rcases eq_or_ne k' j with rfl | hk''
            · rw [Function.update_self, Function.update_of_ne hk] at hkk
              exact absurd hkk (hlt k).ne
            · rw [Function.update_of_ne hk, Function.update_of_ne hk''] at hkk
              exact hy₀i hkk)
      refine ⟨r₂ / r, ?_⟩
      rw [h1, h2, hr₂, hr']
      push_cast
      field_simp
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := (fun u : ℝ => ((s + u : ℝ) : ℂ)) '' Set.Ioi ((p : ℝ) + 1)) ?_ ?_
    · rintro _ ⟨u, hu1, rfl⟩
      obtain ⟨t, ht⟩ := hval u hu1
      rw [Set.mem_ofPred_eq]
      have h1 := Polynomial.eval_map_apply (p := L j) (f := starRingEnd ℂ) ((s + u : ℝ) : ℂ)
      rw [Complex.conj_ofReal] at h1
      rw [h1, ht, Complex.conj_ofReal]
    · refine (Set.Ioi_infinite _).image ?_
      intro u _ v _ huv
      have := Complex.ofReal_injective huv
      linarith
  have hfa : f a = ∑ j, C (M a j) * L j := by
    simp only [hL, Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ i, ∑ j, M a j * M⁻¹ j i = if a = i then 1 else 0 := by
      intro i
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
    simp only [h1]
    simp
  rw [hfa, Polynomial.map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, hLreal, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (hLspan j)

end SecantConjecture
