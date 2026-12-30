/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.Algebra.Polynomial.Wronskian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.AlgebraicGeometry.SecantConjecture.CentralCharacters
import MathlibExt.AlgebraicGeometry.SecantConjecture.GeneralizedVandermonde

/-!
# Expansion of evaluation determinants with nonnegative coefficients

Let `f` be a tuple of `p > 0` complex polynomials with nonzero Wronskian, of leading coefficient
`c`. The Wronskian factors as `c ∏ j, (X + z j)` in such a way that, for all real numbers
`0 < y 0 < ⋯ < y (p - 1)`, there are real numbers `q S ≥ 0`, indexed by the sets `S` of indices of
roots and with `q ∅ > 0`, such that `det (f i (y j)) = c * ∑ S, q S * ∏ j ∉ S, z j`
(`exists_cone_expansion`).
-/

noncomputable section

open Polynomial Matrix
open scoped ComplexOrder

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

lemma star_borelEval (y : Fin p → ℂ) (P : MvPolynomial (Fin p) ℂ) :
    star (borelEval y P) = borelEval (fun j => star (y j))
      (MvPolynomial.map (starRingEnd ℂ) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.map_monomial, borelEval_monomial, borelEval_monomial]
    simp
  | add P Q hP hQ => rw [map_add, star_add, hP, hQ, map_add, map_add]

lemma map_vandermondePoly (φ : ℂ →+* ℂ) :
    MvPolynomial.map φ (vandermondePoly p) = vandermondePoly p := by
  rw [vandermondePoly, RingHom.map_det]
  congr 1
  ext1 i j
  simp [vandermonde_apply]

lemma map_weightPoly_zero (φ : ℂ →+* ℂ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.map φ (weightPoly 0 p σ) = weightPoly 0 p σ := by
  rw [weightPoly, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases g l <;> simp

lemma star_classWeight (y : Fin p → ℝ) (σ : Equiv.Perm (Fin n)) :
    star (classWeight n (fun j => (y j : ℂ)) σ) = classWeight n (fun j => (y j : ℂ)) σ := by
  rw [classWeight, borelWeight, star_borelEval, map_mul, map_vandermondePoly, map_weightPoly_zero]
  simp

/-- The class functions `classWeight` define nonnegative operators on every finite permutation
representation, at increasing positive points. -/
theorem classWeight_sum_nonneg {Ω : Type*} [Fintype Ω] [MulAction (Equiv.Perm (Fin n)) Ω]
    (y : Fin p → ℝ) (hy0 : ∀ j, 0 < y j) (hy : StrictMono y) (φ : Ω → ℂ) :
    0 ≤ ∑ σ, classWeight n (fun j => (y j : ℂ)) σ * ∑ w, star (φ w) * φ (σ⁻¹ • w) := by
  classical
  set Y : Fin p → ℂ := fun j => (y j : ℂ) with hY
  set Θ := centerAct (G := Equiv.Perm (Fin n)) Ω with hΘ
  set A := Θ (classWeightCenter n Y) with hA
  have hAv : ∀ ψ w, A ψ w = ∑ σ, classWeight n Y σ * ψ (σ⁻¹ • w) := fun ψ w =>
    centerAct_ofFun Ω _ (classWeight_conj Y) ψ w
  set M := LinearMap.toMatrix' A with hM
  have hMv : ∀ ψ, M *ᵥ ψ = A ψ := fun ψ => by rw [hM, LinearMap.toMatrix'_mulVec]
  have hMe : ∀ w w', M w w' = ∑ σ, classWeight n Y σ * if σ⁻¹ • w = w' then 1 else 0 := by
    intro w w'
    rw [hM, LinearMap.toMatrix'_apply, hAv]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp [Pi.single_apply]
  have hherm : M.IsHermitian := by
    ext w w'
    rw [Matrix.conjTranspose_apply, hMe, hMe, star_sum, ← Equiv.sum_comp (Equiv.inv _)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.inv_apply, inv_inv, star_mul', star_classWeight, classWeight_inv]
    congr 1
    have : σ • w' = w ↔ σ⁻¹ • w = w' := by rw [inv_smul_eq_iff, eq_comm]
    simp only [this]
    split_ifs <;> simp
  have hpsd : M.PosSemidef := by
    rw [hherm.posSemidef_iff_eigenvalues_nonneg]
    intro i
    set v : Ω → ℂ := ⇑(hherm.eigenvectorBasis i) with hv
    have h1 : M *ᵥ v = hherm.eigenvalues i • v := hherm.mulVec_eigenvectorBasis i
    have hv0 : v ≠ 0 := by
      intro h
      apply hherm.eigenvectorBasis.orthonormal.ne_zero i
      ext w
      exact congrFun h w
    let U : Submodule ℂ (Ω → ℂ) := LinearMap.ker (A - ((hherm.eigenvalues i : ℝ) : ℂ) • 1)
    have hU : ∀ ψ, ψ ∈ U ↔ A ψ = ((hherm.eigenvalues i : ℝ) : ℂ) • ψ := by
      intro ψ
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
    obtain ⟨u, hu, hu0, χ, hχ⟩ := exists_center_eigenvector Θ U
      ((Submodule.ne_bot_iff _).mpr ⟨v, (hU v).mpr (by rw [← hMv, h1]; rfl), hv0⟩)
      (fun h ψ hψ => by
        rw [hU] at hψ ⊢
        rw [hA, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, ← hA, hψ,
          map_smul])
    obtain ⟨r, hr, hr'⟩ := character_classWeight_nonneg χ y hy0 hy
    have h2 := (hU u).mp hu
    rw [hA, hχ, hr'] at h2
    have h3 : ((r : ℝ) : ℂ) = ((hherm.eigenvalues i : ℝ) : ℂ) := smul_left_injective ℂ hu0 h2
    have h4 : r = hherm.eigenvalues i := by exact_mod_cast h3
    change 0 ≤ hherm.eigenvalues i
    rw [← h4]; exact hr
  have h5 := hpsd.dotProduct_mulVec_nonneg φ
  rw [hMv] at h5
  convert h5 using 1
  simp only [dotProduct, hAv, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun σ _ => by ring

/-! ### Expansion over the coloured set -/

lemma weightPoly_zero_eq (σ : Equiv.Perm (Fin n)) :
    weightPoly 0 p σ = ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin p => ∀ l, f (σ l) = f l),
      ∏ l, (MvPolynomial.X (f l) : MvPolynomial (Fin p) ℂ) := by
  rw [weightPoly]
  symm
  apply Finset.sum_bij_ne_zero (fun f _ _ => fun l => some (f l))
  · intro f hf _
    have h1 := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => by simp [h1], fun l hl => by
        simp at hl⟩
  · intro f _ _ f' _ _ h
    ext1 l; have := congrFun h l; simpa using this
  · intro g hg hne
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp hg
    have h3 : ∀ l, ∃ j, g l = some j := by
      intro l
      rw [← Option.ne_none_iff_exists']
      intro h0
      apply hne
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; simp)
    choose f hf using h3
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_⟩, ?_, ?_⟩
    · have := h1 l; rw [hf, hf] at this; simpa using this
    · exact Finset.prod_ne_zero_iff.mpr fun l _ => MvPolynomial.X_ne_zero _
    · ext1 l; exact (hf l).symm
  · intro f _ _; simp

/-- A permutation of the elements of `S`, extended by the identity. -/
def extendPerm (S : Finset (Fin n)) : Equiv.Perm (Fin S.card) →* Equiv.Perm (Fin n) :=
  (Equiv.Perm.ofSubtype (p := fun l => l ∈ S)).comp
    (Equiv.permCongrHom S.equivFin.symm).toMonoidHom

lemma extendPerm_apply_mem (S : Finset (Fin n)) (σ : Equiv.Perm (Fin S.card)) (i : Fin S.card) :
    extendPerm S σ (S.equivFin.symm i) = S.equivFin.symm (σ i) := by
  have h := Equiv.Perm.ofSubtype_apply_coe (p := fun l => l ∈ S)
    (Equiv.permCongrHom S.equivFin.symm σ) (S.equivFin.symm i)
  refine h.trans ?_
  congr 1
  change S.equivFin.symm (σ (S.equivFin.symm.symm (S.equivFin.symm i))) = _
  rw [Equiv.symm_apply_apply]

lemma extendPerm_apply_notMem (S : Finset (Fin n)) (σ : Equiv.Perm (Fin S.card)) {l : Fin n}
    (hl : l ∉ S) : extendPerm S σ l = l :=
  Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun l => l ∈ S) _ hl

/-- A colouring of the elements of `S`, extended to a partial colouring of `Fin n`. -/
def extendColouring (S : Finset (Fin n)) (f : Fin S.card → Fin p) (l : Fin n) : Option (Fin p) :=
  if h : l ∈ S then some (f (S.equivFin ⟨l, h⟩)) else none

lemma extendColouring_mem (S : Finset (Fin n)) (f : Fin S.card → Fin p) (i : Fin S.card) :
    extendColouring S f (S.equivFin.symm i) = some (f i) := by
  rw [extendColouring, dite_eq_left (S.equivFin.symm i).2]
  simp

lemma extendColouring_notMem (S : Finset (Fin n)) (f : Fin S.card → Fin p) {l : Fin n}
    (hl : l ∉ S) : extendColouring S f l = none := by
  rw [extendColouring, dite_eq_right hl]

lemma mem_cases (S : Finset (Fin n)) (l : Fin n) :
    (∃ i, l = (S.equivFin.symm i : Fin n)) ∨ l ∉ S := by
  by_cases h : l ∈ S
  · exact Or.inl ⟨S.equivFin ⟨l, h⟩, by simp⟩
  · exact Or.inr h

lemma sum_borelWeight (z : Fin n → ℂ) (y : Fin p → ℂ) (Q : Equiv.Perm (Fin n) → ℂ) :
    ∑ σ, borelWeight z y σ * Q σ = ∑ S : Finset (Fin n), (∏ l ∈ Sᶜ, z l) *
      ∑ σ : Equiv.Perm (Fin S.card), classWeight S.card y σ * Q (extendPerm S σ) := by
  set bv : (Fin n → Option (Fin p)) → ℂ := fun g =>
    borelEval y (vandermondePoly p * ∏ l, (g l).elim (MvPolynomial.C (z l)) MvPolynomial.X) with hbv
  set F : Equiv.Perm (Fin n) → Finset (Fin n → Option (Fin p)) := fun σ =>
    Finset.univ.filter (fun g => (∀ l, g (σ l) = g l) ∧ ∀ l, g l = none → σ l = l) with hF
  have h1 : ∑ σ, borelWeight z y σ * Q σ = ∑ P ∈ Finset.univ.sigma F, bv P.2 * Q P.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [borelWeight, weightPoly, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [h1, ← Finset.sum_fiberwise (s := Finset.univ.sigma F)
    (g := fun P => Finset.univ.filter fun l => P.2 l ≠ none)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : (∏ l ∈ Sᶜ, z l) *
        ∑ σ : Equiv.Perm (Fin S.card), classWeight S.card y σ * Q (extendPerm S σ) =
      ∑ P ∈ Finset.univ.sigma (fun σ : Equiv.Perm (Fin S.card) =>
        Finset.univ.filter (fun f : Fin S.card → Fin p => ∀ l, f (σ l) = f l)),
          (∏ l ∈ Sᶜ, z l) * borelEval y (vandermondePoly p * ∏ l, MvPolynomial.X (P.2 l)) *
            Q (extendPerm S P.1) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [classWeight, borelWeight, weightPoly_zero_eq, Finset.mul_sum, map_sum, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h2]
  symm
  refine Finset.sum_bij (fun P _ => ⟨extendPerm S P.1, extendColouring S P.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨σ, f⟩ hP
    obtain ⟨-, hf⟩ := Finset.mem_sigma.mp hP
    have hf := (Finset.mem_filter.mp hf).2
    dsimp only at hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩, ?_⟩
    · intro l
      rcases mem_cases S l with ⟨i, rfl⟩ | hl
      · dsimp only; rw [extendPerm_apply_mem, extendColouring_mem, extendColouring_mem, hf]
      · dsimp only; rw [extendPerm_apply_notMem S σ hl]
    · intro l hl
      rcases mem_cases S l with ⟨i, rfl⟩ | hl'
      · dsimp only at hl; rw [extendColouring_mem] at hl; simp at hl
      · exact extendPerm_apply_notMem S σ hl'
    · ext l
      rw [Finset.mem_filter]
      rcases mem_cases S l with ⟨i, rfl⟩ | hl'
      · dsimp only; rw [extendColouring_mem]; simp
      · dsimp only; rw [extendColouring_notMem S f hl']; simp [hl']
  · rintro ⟨σ, f⟩ _ ⟨σ', f'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h3, h4⟩ := h
    have h5 : σ = σ' := by
      ext1 i
      have := congrArg (fun τ : Equiv.Perm (Fin n) => τ (S.equivFin.symm i)) h3
      simp only [extendPerm_apply_mem] at this
      exact S.equivFin.symm.injective (Subtype.ext this)
    have h6 : f = f' := by
      ext1 i
      have := congrFun h4 (S.equivFin.symm i)
      rw [extendColouring_mem, extendColouring_mem] at this
      simpa using this
    rw [h5, h6]
  · rintro ⟨σ, g⟩ hP
    obtain ⟨hP, hS⟩ := Finset.mem_filter.mp hP
    obtain ⟨-, hg⟩ := Finset.mem_sigma.mp hP
    obtain ⟨-, hg1, hg2⟩ := Finset.mem_filter.mp hg
    dsimp only at hS hg1 hg2
    have hmem : ∀ l, l ∈ S ↔ g l ≠ none := fun l => by rw [← hS]; simp
    have hσS : ∀ l, σ l ∈ S ↔ l ∈ S := fun l => by rw [hmem, hmem, hg1]
    have hσ : ∀ l, σ l ≠ l → l ∈ S := fun l hl => by
      rw [hmem]; exact fun h0 => hl (hg2 l h0)
    have hf : ∀ i : Fin S.card, ∃ j, g (S.equivFin.symm i) = some j := fun i =>
      Option.ne_none_iff_exists'.mp ((hmem _).mp (S.equivFin.symm i).2)
    choose f hf using hf
    set τ : Equiv.Perm (Fin S.card) :=
      (Equiv.permCongrHom S.equivFin.symm).symm (Equiv.Perm.subtypePerm σ hσS) with hτ
    have hτσ : extendPerm S τ = σ := by
      rw [extendPerm, MonoidHom.comp_apply]
      have : (Equiv.permCongrHom S.equivFin.symm).toMonoidHom τ = Equiv.Perm.subtypePerm σ hσS := by
        rw [hτ]; exact MulEquiv.apply_symm_apply _ _
      rw [this]
      exact Equiv.Perm.ofSubtype_subtypePerm hσS hσ
    have hgf : extendColouring S f = g := by
      ext1 l
      rcases mem_cases S l with ⟨i, rfl⟩ | hl
      · rw [extendColouring_mem, hf]
      · rw [extendColouring_notMem S f hl]
        by_contra h0
        exact hl ((hmem l).mpr fun h => h0 h.symm)
    refine ⟨⟨τ, f⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i => ?_⟩⟩, by simp only [hτσ, hgf]⟩
    dsimp only
    have h7 := hg1 (S.equivFin.symm i)
    rw [← hτσ, extendPerm_apply_mem, hf, hf] at h7
    simpa using h7
  · rintro ⟨σ, f⟩ _
    dsimp only
    congr 1
    rw [hbv]
    dsimp only
    have h8 : ∏ l, (extendColouring S f l).elim (MvPolynomial.C (z l)) MvPolynomial.X =
        MvPolynomial.C (∏ l ∈ Sᶜ, z l) * ∏ i, (MvPolynomial.X (f i) : MvPolynomial (Fin p) ℂ) := by
      rw [← Finset.prod_mul_prod_compl S, mul_comm, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun l hl => ?_
        rw [extendColouring_notMem S f (Finset.mem_compl.mp hl)]; rfl
      · rw [← Finset.prod_coe_sort, ← Equiv.prod_comp S.equivFin.symm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [extendColouring_mem]; rfl
    rw [h8, mul_left_comm, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-! ### The expansion of evaluation determinants -/

lemma borelWeight_eigen' {P q : ℕ} (hqp : q + p = P) (f : Fin P → ℂ[X]) {z : Fin n → ℂ}
    {φ : Equiv.Perm (Fin n) → ℂ} (h : IsJointEigenvector f n z φ) (y : Fin p → ℂ)
    (w : Equiv.Perm (Fin n)) :
    (Wr f).leadingCoeff * ∑ σ, borelWeight z y σ * φ (σ * w) =
      evalDet (fun i => f (Fin.cast hqp i)) y * φ w := by
  subst hqp; exact borelWeight_eigen f h y w

lemma det_ofReal (M : Matrix (Fin p) (Fin p) ℝ) :
    ((M.det : ℝ) : ℂ) = (Matrix.of fun i j => (M i j : ℂ)).det := by
  have := RingHom.map_det Complex.ofRealHom M
  rw [Complex.ofRealHom_eq_coe] at this
  rw [this]; rfl

lemma classWeight_zero_pos (hp : 0 < p) (y : Fin p → ℝ) (hy0 : ∀ j, 0 < y j) (hy : StrictMono y)
    {k : ℕ} (hk : k = 0) (σ : Equiv.Perm (Fin k)) :
    ∃ r : ℝ, 0 < r ∧ classWeight k (fun j => (y j : ℂ)) σ = r := by
  subst hk
  have he : StrictMono (fun i : Fin p => (i : ℕ)) := fun i j h => h
  have hN : 0 + ∑ c : Fin p, (c : ℕ) = ∑ i : Fin p, (fun i : Fin p => (i : ℕ)) i := by simp
  obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff _).mp
    (eigenSubmodule_monomials_ne_bot (n := 0) hp he hN)
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hφ0
  have h1 := borelWeight_eigen' (Nat.zero_add p) _ hφ (fun j => (y j : ℂ)) w
  rw [evalDet_zero] at h1
  obtain ⟨v, hv, hv'⟩ := vandermonde_natCast_pos he
  have h2 : (Wr (monomials fun i : Fin p => (i : ℕ))).leadingCoeff = v := by
    rw [wronskian_monomials _ hN, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one,
      hv']
  have h3 : ∑ τ : Equiv.Perm (Fin 0), borelWeight 0 (fun j => (y j : ℂ)) τ * φ (τ * w) =
      classWeight 0 (fun j => (y j : ℂ)) σ * φ w := by
    rw [Finset.sum_eq_single σ]
    · have : σ * w = w := Subsingleton.elim _ _
      rw [this]; rfl
    · intro τ _ hτ; exact absurd (Subsingleton.elim _ _) hτ
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgv := det_pow_pos (fun i : Fin p => (i : ℕ)) he y hy0 hy
  have h4 : (Matrix.of fun i j : Fin p =>
        ((monomials fun i : Fin p => (i : ℕ)) i).eval (y j : ℂ)).det =
      (((Matrix.of fun i j : Fin p => y j ^ (i : ℕ)).det : ℝ) : ℂ) := by
    rw [det_ofReal]; congr 1; ext i j; simp [monomials]
  rw [h2, h3, h4, ← mul_assoc] at h1
  have h5 := mul_right_cancel₀ hw h1
  refine ⟨_, div_pos hgv hv, ?_⟩
  have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  rw [eq_div_iff this, mul_comm]
  exact h5

/-- The expansion of the module docstring, for `p > 0` and `Wr f ≠ 0`. -/
public theorem exists_cone_expansion (hp : 0 < p) (f : Fin p → ℂ[X]) (hf : Wr f ≠ 0) :
    ∃ (n : ℕ) (z : Fin n → ℂ), Wr f = C (Wr f).leadingCoeff * ∏ j, (X + C (z j)) ∧
      ∀ y : Fin p → ℝ, (∀ j, 0 < y j) → StrictMono y →
        ∃ q : Finset (Fin n) → ℝ, (∀ S, 0 ≤ q S) ∧ 0 < q ∅ ∧
          (Matrix.of fun i j => (f i).eval (y j : ℂ)).det =
            (Wr f).leadingCoeff * ∑ S, (q S : ℂ) * ∏ j ∈ Sᶜ, z j := by
  obtain ⟨n, z, φ, hW, hφ0, hφ⟩ := exists_isJointEigenvector hp f hf
  refine ⟨n, z, hW, fun y hy0 hy => ?_⟩
  set Y : Fin p → ℂ := fun j => (y j : ℂ) with hY
  set ρ : Equiv.Perm (Fin n) → ℂ := fun σ => ∑ w, star (φ w) * φ (σ * w) with hρ
  set K : Finset (Fin n) → ℂ := fun S =>
    ∑ σ : Equiv.Perm (Fin S.card), classWeight S.card Y σ * ρ (extendPerm S σ) with hK
  have hK0 : ∀ S, 0 ≤ K S := by
    intro S
    let _ : MulAction (Equiv.Perm (Fin S.card)) (Equiv.Perm (Fin n)) :=
      MulAction.compHom _ (extendPerm S)
    have h1 := classWeight_sum_nonneg (n := S.card) (Ω := Equiv.Perm (Fin n)) y hy0 hy φ
    rw [hK]
    refine h1.trans_eq ?_
    rw [← Equiv.sum_comp (Equiv.inv _)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.inv_apply, classWeight_inv, inv_inv]
    rfl
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 < N ∧ ρ 1 = N := by
    refine ⟨∑ w, ‖φ w‖ ^ 2, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := Function.ne_iff.mp hφ0
      exact Finset.sum_pos' (fun _ _ => by positivity)
        ⟨w, Finset.mem_univ w, by have : ‖φ w‖ ≠ 0 := norm_ne_zero_iff.mpr hw; positivity⟩
    · rw [hρ]
      simp only [one_mul]
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
  have hmain : (Wr f).leadingCoeff * ∑ S, (∏ l ∈ Sᶜ, z l) * K S =
      (Matrix.of fun i j => (f i).eval (y j : ℂ)).det * N := by
    rw [← sum_borelWeight z Y ρ, ← hN', ← evalDet_zero]
    have h1 := fun w => borelWeight_eigen' (Nat.zero_add p) f hφ Y w
    simp only [hρ, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h2 := h1 w
    rw [Finset.mul_sum] at h2
    calc _ = star (φ w) * ∑ σ, (Wr f).leadingCoeff * (borelWeight z Y σ * φ (σ * w)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ = _ := by rw [h2]; ring
  refine ⟨fun S => (K S).re / N, fun S => div_nonneg ?_ hN.le, div_pos ?_ hN, ?_⟩
  · exact (Complex.nonneg_iff.mp (hK0 S)).1
  · obtain ⟨r, hr, hr'⟩ := classWeight_zero_pos hp y hy0 hy (k := (∅ : Finset (Fin n)).card) rfl 1
    have h1 : K ∅ = ((r * N : ℝ) : ℂ) := by
      rw [hK]
      simp only
      have : Subsingleton (Equiv.Perm (Fin (∅ : Finset (Fin n)).card)) :=
        inferInstanceAs (Subsingleton (Equiv.Perm (Fin 0)))
      rw [Finset.sum_eq_single 1 (fun τ _ hτ => absurd (Subsingleton.elim _ _) hτ)
        (fun h => absurd (Finset.mem_univ _) h), hr',
        map_one, hN']
      push_cast; rfl
    rw [h1, Complex.ofReal_re]
    positivity
  · have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_right_cancel₀ hNc
    rw [← hmain, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 : ((K S).re : ℂ) = K S := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp (hK0 S)).2
    push_cast
    rw [h1]
    field_simp

end SecantConjecture
