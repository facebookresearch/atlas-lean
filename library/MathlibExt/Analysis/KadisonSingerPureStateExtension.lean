/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.StatesOnEll2
import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Sequences
import Mathlib.Tactic
import MathlibExt.Analysis.CStarAlgebra.KadisonSinger

/-!
# The Kadison–Singer extension theorem

Taking the diagonal gives an extension. For uniqueness, a pure diagonal state selects one
cell of each finite partition. Uniform paving of the initial matrix sections gives a paving
of the full operator by compactness; compression to the selected cell then bounds the state.

Source: workshop introduction, in Operator Algebras and Representation Theory: Frames, Wavelets and
Fractals, Oberwolfach Reports 8 (2011), no. 1 (Report 17/2011), p. 902, DOI 10.4171/OWR/2011/17.
UnsolvedMath record UM-30001746 (`OWR-4807-001`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted

open scoped ComplexOrder

/-- The `i`-th standard basis vector of `ℓ²(ℕ)`. -/
noncomputable def basisVec (i : ℕ) : Ell2 := lp.single 2 i 1

/-- `T` is a diagonal operator: `⟪e_i, T e_j⟫ = 0` for `i ≠ j`. The diagonal operators form the
atomic masa `ℓ^∞ ⊆ B(ℓ²)`. -/
def IsDiagonal (T : Ell2 →L[ℂ] Ell2) : Prop :=
  ∀ i j, i ≠ j → inner ℂ (basisVec i) (T (basisVec j)) = 0

/-- A state on the diagonal operators, given by its values on them: `φ` is additive and
`ℂ`-homogeneous on diagonal operators, `φ 1 = 1` and `φ (T* T) ≥ 0` for diagonal `T`. -/
def IsDiagonalState (φ : (Ell2 →L[ℂ] Ell2) → ℂ) : Prop :=
  (∀ S T, IsDiagonal S → IsDiagonal T → φ (S + T) = φ S + φ T) ∧
    (∀ (a : ℂ) T, IsDiagonal T → φ (a • T) = a * φ T) ∧ φ 1 = 1 ∧
    ∀ T, IsDiagonal T → 0 ≤ φ (star T * T)

/-- A pure state on the diagonal operators: an extreme point of the diagonal states, i.e. not a
proper convex combination of two diagonal states that differ from it on the diagonal operators. -/
def IsPureDiagonalState (φ : (Ell2 →L[ℂ] Ell2) → ℂ) : Prop :=
  IsDiagonalState φ ∧
    ∀ φ₁ φ₂ : (Ell2 →L[ℂ] Ell2) → ℂ, IsDiagonalState φ₁ → IsDiagonalState φ₂ →
      ∀ t : ℝ, 0 < t → t < 1 → (∀ T, IsDiagonal T → φ T = t * φ₁ T + (1 - t) * φ₂ T) →
        ∀ T, IsDiagonal T → φ₁ T = φ T

/-- The Kadison-Singer problem (Oberwolfach Report 17/2011, p. 902): every pure state on the
diagonal operators of `B(ℓ²)` extends to a unique state on `B(ℓ²)`. -/
def pureStateUniqueExtension : Prop :=
  ∀ φ : (Ell2 →L[ℂ] Ell2) → ℂ, IsPureDiagonalState φ →
    ∃ ψ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ, IsState ψ ∧ (∀ T, IsDiagonal T → ψ T = φ T) ∧
      ∀ ψ' : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ, IsState ψ' → (∀ T, IsDiagonal T → ψ' T = φ T) → ψ' = ψ

noncomputable section

open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

private abbrev Op := Ell2 →L[ℂ] Ell2

private lemma coord (i : ℕ) (x : Ell2) : inner ℂ (basisVec i) x = x i := by
  simp [basisVec, lp.inner_single_left]

private lemma entry_bound (T : Op) (i : ℕ) : ‖(T (basisVec i)) i‖ ≤ ‖T‖ := by
  refine (lp.norm_apply_le_norm (by simp) _ _).trans ?_
  simpa [basisVec, lp.norm_single (by simp : 0 < (2 : ENNReal))] using
        T.le_opNorm (basisVec i)

private def expectation (T : Op) : Op :=
  diagonalCLM (fun i => T (basisVec i) i) ⟨‖T‖, entry_bound T⟩

private lemma exp_apply (T : Op) (x : Ell2) (i : ℕ) :
    expectation T x i = T (basisVec i) i * x i := diagonalCLM_apply ..

private lemma diag_mult (a : ℕ → ℂ) (ha : ∃ C, ∀ i, ‖a i‖ ≤ C) :
    IsDiagonal (diagonalCLM a ha) := by
  intro i j h
  rw [coord, diagonalCLM_apply]
  simp [basisVec, lp.single_apply, Pi.single_eq_of_ne h]

private lemma exp_diagonal (T : Op) : IsDiagonal (expectation T) := diag_mult _ _

private lemma exp_fixed {T : Op} (hT : IsDiagonal T) : expectation T = T := by
  apply lp.ext_continuousLinearMap (by simp)
  intro j
  apply ContinuousLinearMap.ext
  intro z
  change expectation T (lp.single 2 j z) = T (lp.single 2 j z)
  have h : lp.single (E := fun _ : ℕ => ℂ) 2 j z = z • basisVec j := by
    simpa [basisVec] using lp.single_smul (E := fun _ : ℕ => ℂ) 2 j z (1 : ℂ)
  rw [h, map_smul, map_smul]
  congr 1
  apply lp.ext
  funext i
  rw [exp_apply]
  by_cases hij : i = j
  · subst i
    simp [basisVec, lp.single_apply]
  · have hi : T (basisVec j) i = 0 := by simpa only [coord] using hT i j hij
    rw [hi, show basisVec j i = 0 from lp.single_apply_ne 2 j 1 hij, mul_zero]

private lemma exp_one : expectation 1 = 1 := by
  ext x i
  simp [exp_apply, basisVec, lp.single_apply]

private lemma exp_add (S T : Op) : expectation (S + T) = expectation S + expectation T := by
  ext x i
  simp [exp_apply, add_mul]

private lemma exp_smul (z : ℂ) (T : Op) : expectation (z • T) = z • expectation T := by
  ext x i
  simp [exp_apply, lp_smul_apply, mul_assoc]

private lemma extension_exists {φ : Op → ℂ} (hφ : IsDiagonalState φ) :
    ∃ ψ : Op →ₗ[ℂ] ℂ, IsState ψ ∧ ∀ T, IsDiagonal T → ψ T = φ T := by
  let ψ : Op →ₗ[ℂ] ℂ :=
    { toFun := fun T => φ (expectation T)
      map_add' := fun S T => by rw [exp_add, hφ.1 _ _ (exp_diagonal S) (exp_diagonal T)]
      map_smul' := fun a T => by
        change φ (expectation (a • T)) = a * φ (expectation T)
        rw [exp_smul, hφ.2.1 _ _ (exp_diagonal T)] }
  refine ⟨ψ, ⟨?_, ?_⟩, fun T hT => congrArg φ (exp_fixed hT)⟩
  · change φ (expectation 1) = 1
    rw [exp_one, hφ.2.2.1]
  · intro T
    let a (i : ℕ) : ℂ := ‖T (basisVec i)‖
    have ha : ∃ C, ∀ i, ‖a i‖ ≤ C := by
      refine ⟨‖T‖, fun i => ?_⟩
      simpa [a, basisVec, lp.norm_single (by simp : 0 < (2 : ENNReal))] using
        T.le_opNorm (basisVec i)
    have he : expectation (star T * T) = star (diagonalCLM a ha) * diagonalCLM a ha := by
      ext x i
      rw [exp_apply, ← coord i ((star T * T) (basisVec i))]
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, adjoint_diagonalCLM,
        diagonalCLM_apply, a, Complex.star_def, Complex.conj_ofReal, sq, mul_assoc]
      rfl
    change 0 ≤ φ (expectation (star T * T))
    rw [he]
    exact hφ.2.2.2 _ (diag_mult a ha)

private def mask (s : Set ℕ) : Op := by
  classical
  exact diagonalCLM (fun i => if i ∈ s then 1 else 0) ⟨1, fun i => by split <;> simp⟩

private lemma mask_apply (s : Set ℕ) [DecidablePred (· ∈ s)] (x : Ell2) (i : ℕ) :
    mask s x i = if i ∈ s then x i else 0 := by
  rw [mask, diagonalCLM_apply]
  split <;> simp

private lemma mask_diag (s : Set ℕ) : IsDiagonal (mask s) := diag_mult _ _

private lemma mask_star (s : Set ℕ) : star (mask s) = mask s := by
  apply (isSelfAdjoint_diagonalCLM_iff ..).2
  intro i
  split <;> simp

private lemma mask_sq (s : Set ℕ) : mask s * mask s = mask s := by
  classical
  ext x i
  by_cases hi : i ∈ s <;> simp [mask_apply, hi]

private lemma mask_add_compl (s : Set ℕ) : mask s + mask sᶜ = 1 := by
  classical
  ext x i
  by_cases hi : i ∈ s <;> simp [mask_apply, hi]

private lemma mask_comm {T : Op} (hT : IsDiagonal T) (s : Set ℕ) : T * mask s = mask s * T := by
  classical
  rw [← exp_fixed hT]
  ext x i
  by_cases hi : i ∈ s <;> simp [mul_apply_eq_comp, mask_apply, exp_apply, hi]

private lemma corner_state {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ) (s : Set ℕ)
    {t : ℝ} (ht : 0 < t) (hv : ψ (mask s) = t) :
    IsDiagonalState (fun T => ψ (mask s * T * mask s) / (t : ℂ)) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨fun A B _ _ => ?_, fun a A _ => ?_, ?_, fun A _ => ?_⟩
  · simp [mul_add, add_mul, add_div]
  · simp [mul_smul_comm, smul_mul_assoc, mul_div_assoc]
  · simp [mask_sq, hv, ht']
  · have h := hψ.2 (A * mask s)
    rw [star_mul, mask_star, mul_assoc, ← mul_assoc (star A) A] at h
    exact div_nonneg (by simpa only [mul_assoc] using h) (by exact_mod_cast ht.le)

/-- Nontrivial masses on both sides of a diagonal projection would decompose the state. -/
private lemma pure_mask {φ : Op → ℂ} (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ}
    (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = φ T) (s : Set ℕ) :
    ψ (mask s) = 0 ∨ ψ (mask s) = 1 := by
  have pos (u : Set ℕ) : 0 ≤ ψ (mask u) := by simpa [mask_star, mask_sq] using hψ.2 (mask u)
  let t := ‖ψ (mask s)‖
  let u := ‖ψ (mask sᶜ)‖
  have ht : ψ (mask s) = (t : ℂ) := Complex.eq_coe_norm_of_nonneg (pos s)
  have hu : ψ (mask sᶜ) = (u : ℂ) := Complex.eq_coe_norm_of_nonneg (pos sᶜ)
  have hsum : t + u = 1 := by
    have h := congrArg ψ (mask_add_compl s)
    rw [map_add, ht, hu, hψ.1] at h
    exact_mod_cast h
  by_cases ht0 : t = 0
  · left; simp [ht, ht0]
  by_cases hu0 : u = 0
  · right; simp [ht, show t = 1 by linarith]
  have htpos : 0 < t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0)
  have hupos : 0 < u := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
  have eqn (T : Op) (hT : IsDiagonal T) :
      φ T = (t : ℂ) * (ψ (mask s * T * mask s) / t) +
        (1 - (t : ℂ)) * (ψ (mask sᶜ * T * mask sᶜ) / u) := by
    rw [show 1 - (t : ℂ) = u by exact_mod_cast (show 1 - t = u by linarith),
      mul_div_cancel₀ _ htc, mul_div_cancel₀ _ huc, ← map_add, ← hext T hT]
    congr 1
    have corner (u : Set ℕ) : mask u * T * mask u = mask u * T := by
      rw [mul_assoc, mask_comm hT, ← mul_assoc, mask_sq]
    rw [corner, corner, ← add_mul, mask_add_compl, one_mul]
  have h := hφ.2 _ _ (corner_state hψ s htpos ht) (corner_state hψ sᶜ hupos hu) t htpos
    (by linarith) eqn (mask s) (mask_diag s)
  rw [← hext _ (mask_diag s)] at h
  simp [mask_sq, ht, htc] at h
  exact Or.inr (by simpa [ht] using h.symm)

private def positiveState {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ) : Op →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ψ fun x hx => by
    refine AddSubmonoid.closure_induction (motive := fun x _ => 0 ≤ ψ x) ?_ ?_ ?_
      ((StarOrderedRing.nonneg_iff).1 hx)
    · rintro _ ⟨a, rfl⟩
      exact hψ.2 a
    · simp
    · intro a b _ _ ha hb
      simpa only [map_add] using add_nonneg ha hb

private lemma state_bound {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ) (T : Op) : ‖ψ T‖ ≤ ‖T‖ := by
  let f : Op →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass (positiveState hψ)
  have h := f.ofReal_opNorm_eq_map_one
  change (‖f.toContinuousLinearMap‖ : ℂ) = ψ 1 at h
  rw [hψ.1] at h
  have h1 : ‖f.toContinuousLinearMap‖ = 1 := by exact_mod_cast h
  change ‖f.toContinuousLinearMap T‖ ≤ ‖T‖
  simpa only [h1, one_mul] using f.toContinuousLinearMap.le_opNorm T

private lemma null_products {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) {p : A} (hp : star p = p) (hp2 : p * p = p) (h0 : f p = 0) (a : A) :
    f (a * p) = 0 ∧ f (p * a) = 0 := by
  have hr := PositiveLinearMap.norm_map_mul_star_sq_le f a p
  have hl := PositiveLinearMap.norm_map_star_mul_sq_le f p a
  rw [hp, hp2, h0, norm_zero, mul_zero] at hr
  rw [hp, hp2, h0, norm_zero, zero_mul] at hl
  constructor <;> apply norm_eq_zero.mp <;> nlinarith only [hr, hl, norm_nonneg (f (a * p)),
    norm_nonneg (f (p * a))]

/-- Cauchy–Schwarz kills both cross terms when the complementary projection has mass zero. -/
private lemma state_corner {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ) {s : Set ℕ}
    (hs : ψ (mask s) = 1) (T : Op) : ψ (mask s * T * mask s) = ψ T := by
  have hs' : ψ (mask sᶜ) = 0 := by
    have h := congrArg ψ (mask_add_compl s)
    simpa [map_add, hs, hψ.1] using h
  have null (X : Op) : ψ (X * mask sᶜ) = 0 ∧ ψ (mask sᶜ * X) = 0 :=
    null_products (positiveState hψ) (mask_star _) (mask_sq _) hs' X
  have right (X : Op) : ψ (X * mask s) = ψ X := by
    have h := congrArg (fun a => ψ (X * a)) (mask_add_compl s)
    simpa [mul_add, (null X).1] using h
  rw [right]
  have h := congrArg (fun a => ψ (a * T)) (mask_add_compl s)
  simpa [add_mul, (null T).2] using h

private lemma chosen_color {φ : Op → ℂ} (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ}
    (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = φ T) {r : ℕ} (c : ℕ → Fin r) :
    ∃ j, ψ (mask {i | c i = j}) = 1 := by
  classical
  by_contra! hn
  have hzero (j : Fin r) := (pure_mask hφ hψ hext {i | c i = j}).resolve_right (hn j)
  have hsum : ∑ j, mask {i | c i = j} = 1 := by
    ext x i
    simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply]
    simp [mask_apply]
  have h := congrArg ψ hsum
  simp [map_sum, hzero, hψ.1] at h

open scoped Matrix Matrix.Norms.L2Operator

private abbrev Euc (n : ℕ) := EuclideanSpace ℂ (Fin n)

private lemma restrict_bound (n : ℕ) (x : Ell2) :
    ‖WithLp.toLp 2 (fun i : Fin n => x (i : ℕ))‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖x i‖ ^ 2) n]
  simpa using lp.sum_rpow_le_norm_rpow (by norm_num) x (Finset.range n)

private def restrictOp (n : ℕ) : Ell2 →L[ℂ] Euc n :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin n => x (i : ℕ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by rw [one_mul]; exact restrict_bound n x

private lemma restrict_coord (n : ℕ) (x : Ell2) (i : Fin n) : restrictOp n x i = x (i : ℕ) := rfl

private lemma restrict_norm (n : ℕ) : ‖restrictOp n‖ ≤ 1 :=
  (restrictOp n).opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact restrict_bound n x)

private lemma embed_norm (n : ℕ) : ‖(restrictOp n).adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact restrict_norm n

private lemma restrict_basis (n i : ℕ) : restrictOp n (basisVec i) =
    if h : i < n then EuclideanSpace.single (⟨i, h⟩ : Fin n) 1 else 0 := by
  ext k
  rw [restrict_coord]
  split_ifs with h
  · simp [basisVec, lp.single_apply, Pi.single_apply, PiLp.single_apply, Fin.ext_iff]
  · have hk : (k : ℕ) ≠ i := by omega
    simp [basisVec, lp.single_apply, Pi.single_eq_of_ne hk]

private lemma embed_coord {n : ℕ} (y : Euc n) (i : ℕ) :
    (restrictOp n).adjoint y i = if h : i < n then y ⟨i, h⟩ else 0 := by
  rw [← coord, ContinuousLinearMap.adjoint_inner_right, restrict_basis]
  split_ifs <;> simp [EuclideanSpace.inner_single_left]

private lemma embed_single {n : ℕ} (j : Fin n) :
    (restrictOp n).adjoint (EuclideanSpace.single j 1) = basisVec j := by
  ext i
  rw [embed_coord]
  by_cases h : i < n
  · simp [h, basisVec, PiLp.single_apply, lp.single_apply, Pi.single_apply, Fin.ext_iff]
  · have hi : i ≠ (j : ℕ) := by omega
    simp [h, basisVec, lp.single_apply, Pi.single_eq_of_ne hi]

private abbrev matrixOp (n : ℕ) := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)

/-- Compress to the first `n` coordinates and express the result in their standard basis. -/
private def sectionMatrix (n : ℕ) (H : Op) : Matrix (Fin n) (Fin n) ℂ :=
  (matrixOp n).symm (restrictOp n ∘L H ∘L (restrictOp n).adjoint)

private lemma section_entry (n : ℕ) (H : Op) (i j : Fin n) :
    sectionMatrix n H i j = H (basisVec j) i := by
  let A := sectionMatrix n H
  have he : (matrixOp n) A = restrictOp n ∘L H ∘L (restrictOp n).adjoint :=
    (matrixOp n).apply_symm_apply _
  have h := congrArg (fun L : Euc n →L[ℂ] Euc n => L (EuclideanSpace.single j 1) i) he
  change (A *ᵥ Pi.single j 1) i = H ((restrictOp n).adjoint (EuclideanSpace.single j 1)) i at h
  simpa [Matrix.mulVec_single_one, embed_single] using h

private lemma section_norm (n : ℕ) (H : Op) : ‖sectionMatrix n H‖ ≤ ‖H‖ := by
  rw [Matrix.cstar_norm_def, sectionMatrix, StarAlgEquiv.apply_symm_apply]
  calc
    _ ≤ ‖restrictOp n‖ * (‖H‖ * ‖(restrictOp n).adjoint‖) :=
      ((restrictOp n).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (H.opNorm_comp_le _) (norm_nonneg _))
    _ ≤ 1 * (‖H‖ * 1) := by gcongr <;> first | exact restrict_norm n | exact embed_norm n
    _ = _ := by ring

private lemma section_hermitian (n : ℕ) {H : Op} (hH : IsSelfAdjoint H) :
    (sectionMatrix n H).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [section_entry, section_entry, ← coord (j : ℕ), ← coord (i : ℕ)]
  change (starRingEnd ℂ) (inner ℂ (basisVec j) (H (basisVec i))) = _
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hH.adjoint_eq]

private def liftMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Op :=
  (restrictOp n).adjoint ∘L (matrixOp n) A ∘L restrictOp n

private lemma lift_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ‖liftMatrix A‖ ≤ ‖A‖ := by
  unfold liftMatrix
  calc
    _ ≤ ‖(restrictOp n).adjoint‖ * (‖(matrixOp n) A‖ * ‖restrictOp n‖) :=
      ((restrictOp n).adjoint.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (((matrixOp n) A).opNorm_comp_le _) (norm_nonneg _))
    _ ≤ 1 * (‖(matrixOp n) A‖ * 1) := by
      gcongr <;> first | exact embed_norm n | exact restrict_norm n
    _ = _ := by rw [one_mul, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

private lemma lift_corner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (H : Op) :
    liftMatrix A * H * liftMatrix A = liftMatrix (A * sectionMatrix n H * A) := by
  ext1 x
  simp [liftMatrix, sectionMatrix, map_mul, mul_apply_eq_comp]

open Filter Topology

/-- Coordinatewise stabilization of masks implies strong convergence of their projections. -/
private lemma mask_tendsto {s : ℕ → Set ℕ} {u : Set ℕ}
    (hs : ∀ i, ∀ᶠ k in atTop, i ∈ s k ↔ i ∈ u) (x : Ell2) :
    Tendsto (fun k => mask (s k) x) atTop (𝓝 (mask u x)) := by
  classical
  let d (k : ℕ) := mask (s k) x - mask u x
  have hsum : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  have hsquare (v : Ell2) : ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num) v
  have hz : Tendsto (fun k => ‖d k‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsquare]
    rw [← tsum_zero (β := ℕ) (α := ℝ)]
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [hs i] with k hk
      by_cases hi : i ∈ u <;> simp [d, mask_apply, hk, hi]
    · apply Eventually.of_forall
      intro k i
      by_cases hi : i ∈ s k <;> by_cases hj : i ∈ u <;> simp [d, mask_apply, hi, hj]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hz

private lemma corner_norm_limit {s : ℕ → Set ℕ} {u : Set ℕ} {H : Op} {ε : ℝ}
    (hε : 0 ≤ ε) (hs : ∀ i, ∀ᶠ k in atTop, i ∈ s k ↔ i ∈ u)
    (hn : ∀ k, ‖mask (s k) * H * mask (s k)‖ ≤ ε) : ‖mask u * H * mask u‖ ≤ ε := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  have hlim := H.continuous.continuousAt.tendsto.comp (mask_tendsto hs x)
  apply lp.norm_le_of_tendsto (l := atTop) (F := fun k => mask (s k) (H (mask (s k) x)))
    (Eventually.of_forall fun k => ((mask (s k) * H * mask (s k)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hn k) (norm_nonneg x)))
  apply tendsto_pi_nhds.mpr
  intro i
  have hi := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).continuous.continuousAt.tendsto.comp hlim
  change Tendsto (fun k => H (mask (s k) x) i) atTop (𝓝 (H (mask u x) i)) at hi
  change Tendsto (fun k => mask (s k) (H (mask (s k) x)) i) atTop (𝓝 (mask u (H (mask u x)) i))
  rw [mask_apply]
  by_cases hu : i ∈ u
  · rw [ite_eq_left hu]
    apply hi.congr'
    filter_upwards [hs i] with k hk
    simp [mask_apply, hk.mpr hu]
  · rw [ite_eq_right hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [hs i] with k hk
    simp [mask_apply, mt hk.mp hu]

open MathlibExt.Analysis.CStarAlgebra.KadisonSingerWanted

private def finiteCell {n r : ℕ} (c : Fin n → Fin r) (j : Fin r) : Set ℕ :=
  {i | ∃ hi : i < n, c ⟨i, hi⟩ = j}

private lemma lift_pavingProj {n r : ℕ} (c : Fin n → Fin r) (j : Fin r) :
    liftMatrix (pavingProj n r c j) = mask (finiteCell c j) := by
  classical
  ext x i
  change (restrictOp n).adjoint ((matrixOp n) (pavingProj n r c j) (restrictOp n x)) i = _
  rw [embed_coord, mask_apply]
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    change ((Matrix.diagonal fun k => if c k = j then (1 : ℂ) else 0) *ᵥ
      (fun k : Fin n => x (k : ℕ))) ⟨i, hi⟩ = _
    rw [Matrix.mulVec_diagonal]
    by_cases hj : c ⟨i, hi⟩ = j <;> simp [finiteCell, hi, hj]
  · simp [hi, finiteCell]

/-- Apply uniform finite paving to the initial sections, then pass to a convergent
subsequence in the compact space of colorings. -/
private lemma infinite_paving {H : Op} (hH : IsSelfAdjoint H) (hd : ∀ i, H (basisVec i) i = 0)
    (hn : ‖H‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (c : ℕ → Fin r), ∀ j, ‖mask {i | c i = j} * H * mask {i | c i = j}‖ ≤ ε := by
  classical
  obtain ⟨r, hr, hp⟩ := kadison_singer_paving ε hε
  choose c hc using fun n => hp n (sectionMatrix n H) (section_hermitian n hH)
    (fun i => (section_entry n H i i).trans (hd i)) ((section_norm n H).trans hn)
  let C (n i : ℕ) : Fin r := if hi : i < n then c n ⟨i, hi⟩ else ⟨0, hr⟩
  obtain ⟨v, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq C
  refine ⟨r, v, fun j => corner_norm_limit (s := fun k => finiteCell (c (σ k)) j) hε.le ?_ ?_⟩
  · intro i
    have h : ∀ᶠ k in atTop, C (σ k) i = v i :=
      (tendsto_pi_nhds.mp hlim i).eventually (p := fun a => a = v i) (mem_nhds_discrete.mpr rfl)
    filter_upwards [h, hσ.tendsto_atTop.eventually_gt_atTop i] with k hk hi
    change C (σ k) i = v i at hk
    simp only [C, dite_eq_left hi] at hk
    simp [finiteCell, hi, hk]
  · intro k
    rw [← lift_pavingProj, lift_corner]
    exact (lift_norm _).trans (hc (σ k) j)

private lemma exp_selfAdjoint {T : Op} (hT : IsSelfAdjoint T) : IsSelfAdjoint (expectation T) := by
  apply (isSelfAdjoint_diagonalCLM_iff _ _).2
  intro i
  rw [← coord i (T (basisVec i))]
  change (starRingEnd ℂ) (inner ℂ (basisVec i) (T (basisVec i))) = _
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

private lemma zero_of_paving {φ : Op → ℂ} (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ}
    (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = φ T) {H : Op}
    (hH : IsSelfAdjoint H) (hd : ∀ i, H (basisVec i) i = 0) : ψ H = 0 := by
  by_cases hz : H = 0
  · simp [hz]
  let z : ℂ := (‖H‖ : ℂ)⁻¹
  have hn : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hz' : z ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  let K := z • H
  have hK : IsSelfAdjoint K := by
    change star (z • H) = z • H
    simp [star_smul, z, hH.star_eq]
  have hk : ‖K‖ ≤ 1 := by simp [K, norm_smul, z, hn]
  have hdk (i : ℕ) : K (basisVec i) i = 0 := by simp [K, lp_smul_apply, hd]
  suffices h : ψ K = 0 by
    change ψ (z • H) = 0 at h
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hz'
  by_contra h0
  have hpos : 0 < ‖ψ K‖ := norm_pos_iff.mpr h0
  obtain ⟨r, c, hc⟩ := infinite_paving hK hdk hk (half_pos hpos)
  obtain ⟨j, hj⟩ := chosen_color hφ hψ hext c
  have hle : ‖ψ K‖ ≤ ‖ψ K‖ / 2 := calc
    _ = ‖ψ (mask {i | c i = j} * K * mask {i | c i = j})‖ :=
      congrArg norm (state_corner hψ hj K).symm
    _ ≤ _ := (state_bound hψ _).trans (hc j)
  linarith

private lemma selfAdjoint_value {φ : Op → ℂ} (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ}
    (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = φ T) {T : Op} (hT : IsSelfAdjoint T) :
    ψ T = φ (expectation T) := by
  have hd (i : ℕ) : (T - expectation T) (basisVec i) i = 0 := by
    simp [exp_apply, basisVec, lp.single_apply]
  have hsa : IsSelfAdjoint (T - expectation T) := by
    change ContinuousLinearMap.adjoint (T - expectation T) = _
    rw [map_sub, hT.adjoint_eq, (exp_selfAdjoint hT).adjoint_eq]
  have h := zero_of_paving hφ hψ hext hsa hd
  rwa [map_sub, hext _ (exp_diagonal T), sub_eq_zero] at h

/--
Resolved true: Marcus, Spielman and Srivastava proved Weaver's `KS₂` conjecture and Anderson's
paving conjecture, each known to imply that every pure state on the diagonal operators of `B(ℓ²)`
has a unique extension to a state on `B(ℓ²)` (Kadison-Singer). Source: workshop introduction, in
Operator Algebras and Representation Theory: Frames, Wavelets and Fractals, Oberwolfach Reports 8
(2011), no. 1 (Report 17/2011), p. 902, DOI 10.4171/OWR/2011/17; resolution: A. W. Marcus, D. A.
Spielman and N. Srivastava, Interlacing families II: Mixed characteristic polynomials and the
Kadison-Singer problem, Ann. of Math. (2) 182 (2015), 327-350, proof of Weaver's KS2 conjecture and
of Anderson's paving conjecture, each known to imply that every pure state on the diagonal masa of
B(ℓ²) has a unique state extension, https://doi.org/10.4007/annals.2015.182.1.8.
-/
theorem pureStateUniqueExtension_holds : pureStateUniqueExtension := by
  intro φ hφ
  obtain ⟨ψ, hψ, he⟩ := extension_exists hφ.1
  refine ⟨ψ, hψ, he, ?_⟩
  intro ψ' hψ' he'
  have agree (T : selfAdjoint Op) : ψ' T = ψ T :=
    (selfAdjoint_value hφ hψ' he' T.2).trans (selfAdjoint_value hφ hψ he T.2).symm
  apply LinearMap.ext
  intro T
  rw [← realPart_add_I_smul_imaginaryPart T, map_add, map_add, map_smul, map_smul,
    agree (realPart T), agree (imaginaryPart T)]

end

end MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted
