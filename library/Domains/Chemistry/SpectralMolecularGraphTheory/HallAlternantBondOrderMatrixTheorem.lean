/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Matrix.PosDef
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
public import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

/-!
# Hall's alternant bond-order matrix theorem

For an alternant hydrocarbon, the Hückel charge–bond-order matrix of the neutral molecule is the
identity plus the sign of the adjacency matrix, and without nonbonding orbitals it is given by
inverse square roots.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

section Helpers

private theorem orthogonal_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ) : U * Uᵀ = 1 := by
  have hStar : star U = Uᵀ := by ext; simp
  simpa [hStar] using hU.2

private theorem transpose_mul_orthogonal {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ) : Uᵀ * U = 1 := by
  have hStar : star U = Uᵀ := by ext; simp
  simpa [hStar] using hU.1

private theorem spectralCalculus_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (μ : V → ℝ) (f : ℝ → ℝ) : (spectralCalculus U μ f).IsSymm := by
  dsimp [spectralCalculus, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private theorem spectralCalculus_congr {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (μ : V → ℝ) {f g : ℝ → ℝ} (h : ∀ i, f (μ i) = g (μ i)) :
    spectralCalculus U μ f = spectralCalculus U μ g := by
  simp only [spectralCalculus, funext h]

private theorem spectralCalculus_add {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (μ : V → ℝ) (f g : ℝ → ℝ) :
    spectralCalculus U μ (fun t => f t + g t) =
      spectralCalculus U μ f + spectralCalculus U μ g := by
  have hdiag : Matrix.diagonal (fun i => f (μ i) + g (μ i)) =
      Matrix.diagonal (fun i => f (μ i)) + Matrix.diagonal (fun i => g (μ i)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [spectralCalculus, hdiag, Matrix.mul_add, Matrix.add_mul]

private theorem spectralCalculus_smul {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (μ : V → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    spectralCalculus U μ (fun t => c * f t) = c • spectralCalculus U μ f := by
  have hdiag : Matrix.diagonal (fun i => c * f (μ i)) =
      c • Matrix.diagonal (fun i => f (μ i)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [spectralCalculus, hdiag, mul_smul_comm, smul_mul_assoc]

private theorem spectralCalculus_one {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ) (μ : V → ℝ) :
    spectralCalculus U μ (fun _ => 1) = 1 := by
  simp [spectralCalculus, orthogonal_mul_transpose hU]

private theorem spectralCalculus_mul {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ)
    (μ : V → ℝ) (f g : ℝ → ℝ) :
    spectralCalculus U μ f * spectralCalculus U μ g =
      spectralCalculus U μ (fun t => f t * g t) := by
  have hUtU : Uᵀ * U = 1 := transpose_mul_orthogonal hU
  simp only [spectralCalculus]
  calc
    (U * diagonal (fun i => f (μ i)) * Uᵀ) * (U * diagonal (fun i => g (μ i)) * Uᵀ) =
        U * diagonal (fun i => f (μ i)) * (Uᵀ * U) * diagonal (fun i => g (μ i)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => f (μ i)) * diagonal (fun i => g (μ i))) * Uᵀ := by
      simp [hUtU, Matrix.mul_assoc]
    _ = U * diagonal (fun i => f (μ i) * g (μ i)) * Uᵀ := by
      rw [Matrix.diagonal_mul_diagonal]

private theorem spectralCalculus_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ)
    {μ : V → ℝ} {f : ℝ → ℝ}
    (hf : ∀ i, 0 < f (μ i)) : (spectralCalculus U μ f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact spectralCalculus_isSymm U μ f
  · let y : V → ℝ := Uᵀ *ᵥ x
    have hUU : U * Uᵀ = 1 := orthogonal_mul_transpose hU
    have hy0 : y ≠ 0 := by
      intro h
      apply hx
      calc
        x = (1 : Matrix V V ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (U * Uᵀ) *ᵥ x := by rw [hUU]
        _ = U *ᵥ y := (Matrix.mulVec_mulVec x U Uᵀ).symm
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    have hQuad : star x ⬝ᵥ (spectralCalculus U μ f *ᵥ x) =
        ∑ i : V, f (μ i) * (y i * y i) := by
      have hStar : star x = x := by ext; simp
      rw [hStar]
      dsimp [spectralCalculus]
      calc
        x ⬝ᵥ ((U * diagonal (fun i => f (μ i)) * Uᵀ) *ᵥ x) =
            x ⬝ᵥ (U *ᵥ (diagonal (fun i => f (μ i)) *ᵥ y)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Uᵀ *ᵥ x) ⬝ᵥ (diagonal (fun i => f (μ i)) *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ i : V, y i * (f (μ i) * y i) := by
          simp [y, dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ i : V, f (μ i) * (y i * y i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
    rw [hQuad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (mul_self_nonneg (y i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) ?_⟩
    exact mul_self_pos.mpr hi₀

private theorem pow_eq_spectralCalculus {V : Type*} [Fintype V] [DecidableEq V]
    {M U : Matrix V V ℝ} {ν : V → ℝ}
    (hM : IsOrthonormalEigendecomposition M U ν) (k : ℕ) :
    M ^ k = spectralCalculus U ν (fun t => t ^ k) := by
  induction k with
  | zero => simp [spectralCalculus_one hM.1]
  | succ k ih =>
    rw [pow_succ, ih, hM.2]
    have hId : U * diagonal ν * Uᵀ = spectralCalculus U ν id := rfl
    rw [hId, spectralCalculus_mul hM.1]
    refine spectralCalculus_congr U ν fun i => ?_
    simp [pow_succ]

private theorem aeval_eq_spectralCalculus {V : Type*} [Fintype V] [DecidableEq V]
    {M U : Matrix V V ℝ} {ν : V → ℝ}
    (hM : IsOrthonormalEigendecomposition M U ν)
    (Q : Polynomial ℝ) : Polynomial.aeval M Q = spectralCalculus U ν (fun t => Q.eval t) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← spectralCalculus_add]
    exact spectralCalculus_congr U ν fun _ => by simp
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      pow_eq_spectralCalculus hM k, ← spectralCalculus_smul]
    exact spectralCalculus_congr U ν fun _ => by simp

private noncomputable def interpPoly (s : Finset ℝ) (f : ℝ → ℝ) : Polynomial ℝ :=
  ∑ a ∈ s, Polynomial.C (f a) *
    ∏ b ∈ s.erase a, Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)

private theorem interpPoly_eval {s : Finset ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ s) :
    (interpPoly s f).eval x = f x := by
  rw [interpPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single x]
  · have hProd : ∏ b ∈ s.erase x, (x - b)⁻¹ * (x - b) = 1 := by
      refine Finset.prod_eq_one fun b hb => ?_
      have hne : x - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
      exact inv_mul_cancel₀ hne
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hProd, mul_one]
  · intro a ha hne
    have hProd : ∏ b ∈ s.erase a, (a - b)⁻¹ * (x - b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hx⟩) (by simp)
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hProd, mul_zero]
  · intro hnx
    exact absurd hx hnx

private theorem conj_pow_eq_pow {W : Type*} [Fintype W] [DecidableEq W]
    {D M N : Matrix W W ℝ} (hDD : D * D = 1) (hDM : D * M * D = N) (k : ℕ) :
    D * M ^ k * D = N ^ k := by
  induction k with
  | zero => simp [hDD]
  | succ k ih =>
    calc
      D * M ^ (k + 1) * D = D * (M ^ k * M) * D := by rw [pow_succ]
      _ = D * M ^ k * (D * D) * M * D := by simp [hDD, Matrix.mul_assoc]
      _ = (D * M ^ k * D) * (D * M * D) := by simp [Matrix.mul_assoc]
      _ = N ^ (k + 1) := by rw [ih, hDM, pow_succ]

private theorem conj_aeval_eq_aeval {W : Type*} [Fintype W] [DecidableEq W]
    {D M N : Matrix W W ℝ} (hDD : D * D = 1) (hDM : D * M * D = N) (Q : Polynomial ℝ) :
    D * Polynomial.aeval M Q * D = Polynomial.aeval N Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, conj_pow_eq_pow hDD hDM k]

private theorem eig_of_isHermitian {W : Type*} [Fintype W] [DecidableEq W]
    {T : Matrix W W ℝ} (hT : T.IsHermitian) :
    IsOrthonormalEigendecomposition T (hT.eigenvectorUnitary : Matrix W W ℝ) hT.eigenvalues := by
  refine ⟨?_, ?_⟩
  · exact SetLike.coe_mem hT.eigenvectorUnitary
  · have hSpec := hT.spectral_theorem
    have hStar : star (hT.eigenvectorUnitary : Matrix W W ℝ) =
        (hT.eigenvectorUnitary : Matrix W W ℝ)ᵀ := by ext; simp
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, hStar, Matrix.mul_assoc] using hSpec

private theorem eq_of_posDef_sq_mul_eq_one {W : Type*} [Fintype W] [DecidableEq W]
    {T₁ T₂ M : Matrix W W ℝ} (hT₁ : T₁.PosDef) (hT₂ : T₂.PosDef)
    (h₁ : T₁ * T₁ * M = 1) (h₂ : T₂ * T₂ * M = 1) : T₁ = T₂ := by
  let U₁ : Matrix W W ℝ := hT₁.isHermitian.eigenvectorUnitary
  let τ₁ := hT₁.isHermitian.eigenvalues
  have hE₁ := eig_of_isHermitian hT₁.isHermitian
  have hτ₁ : ∀ i, 0 < τ₁ i := hT₁.eigenvalues_pos
  let U₂ : Matrix W W ℝ := hT₂.isHermitian.eigenvectorUnitary
  let τ₂ := hT₂.isHermitian.eigenvalues
  have hE₂ := eig_of_isHermitian hT₂.isHermitian
  have hτ₂ : ∀ j, 0 < τ₂ j := hT₂.eigenvalues_pos
  have hM₁ : M = spectralCalculus U₁ τ₁ (fun t => (t ^ 2)⁻¹) := by
    have hInv : spectralCalculus U₁ τ₁ (fun t => (t ^ 2)⁻¹) * (T₁ * T₁) = 1 := by
      have hT₁def : T₁ = spectralCalculus U₁ τ₁ id := hE₁.2
      conv_lhs => rhs; rw [hT₁def]
      rw [spectralCalculus_mul hE₁.1, spectralCalculus_mul hE₁.1]
      calc
        spectralCalculus U₁ τ₁ (fun t => (t ^ 2)⁻¹ * (id t * id t)) =
            spectralCalculus U₁ τ₁ (fun _ => 1) := by
          refine spectralCalculus_congr U₁ τ₁ fun i => ?_
          have hne : τ₁ i ≠ 0 := (hτ₁ i).ne'
          dsimp
          field_simp [hne]
        _ = 1 := spectralCalculus_one hE₁.1 τ₁
    calc
      M = 1 * M := (Matrix.one_mul M).symm
      _ = (spectralCalculus U₁ τ₁ (fun t => (t ^ 2)⁻¹) * (T₁ * T₁)) * M := by rw [hInv]
      _ = spectralCalculus U₁ τ₁ (fun t => (t ^ 2)⁻¹) * (T₁ * T₁ * M) := by
        simp only [Matrix.mul_assoc]
      _ = spectralCalculus U₁ τ₁ (fun t => (t ^ 2)⁻¹) := by rw [h₁, Matrix.mul_one]
  have hM₂ : M = spectralCalculus U₂ τ₂ (fun t => (t ^ 2)⁻¹) := by
    have hInv : spectralCalculus U₂ τ₂ (fun t => (t ^ 2)⁻¹) * (T₂ * T₂) = 1 := by
      have hT₂def : T₂ = spectralCalculus U₂ τ₂ id := hE₂.2
      conv_lhs => rhs; rw [hT₂def]
      rw [spectralCalculus_mul hE₂.1, spectralCalculus_mul hE₂.1]
      calc
        spectralCalculus U₂ τ₂ (fun t => (t ^ 2)⁻¹ * (id t * id t)) =
            spectralCalculus U₂ τ₂ (fun _ => 1) := by
          refine spectralCalculus_congr U₂ τ₂ fun j => ?_
          have hne : τ₂ j ≠ 0 := (hτ₂ j).ne'
          dsimp
          field_simp [hne]
        _ = 1 := spectralCalculus_one hE₂.1 τ₂
    calc
      M = 1 * M := (Matrix.one_mul M).symm
      _ = (spectralCalculus U₂ τ₂ (fun t => (t ^ 2)⁻¹) * (T₂ * T₂)) * M := by rw [hInv]
      _ = spectralCalculus U₂ τ₂ (fun t => (t ^ 2)⁻¹) * (T₂ * T₂ * M) := by
        simp only [Matrix.mul_assoc]
      _ = spectralCalculus U₂ τ₂ (fun t => (t ^ 2)⁻¹) := by rw [h₂, Matrix.mul_one]
  let ν₁ : W → ℝ := fun i => (τ₁ i ^ 2)⁻¹
  let ν₂ : W → ℝ := fun j => (τ₂ j ^ 2)⁻¹
  have hEigM₁ : IsOrthonormalEigendecomposition M U₁ ν₁ := ⟨hE₁.1, hM₁⟩
  have hEigM₂ : IsOrthonormalEigendecomposition M U₂ ν₂ := ⟨hE₂.1, hM₂⟩
  let s : Finset ℝ := Finset.univ.image ν₁ ∪ Finset.univ.image ν₂
  let Q := interpPoly s (fun x => (Real.sqrt x)⁻¹)
  have hEval₁ : ∀ i, Q.eval (ν₁ i) = τ₁ i := fun i => by
    have hmem : ν₁ i ∈ s :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [interpPoly_eval hmem]
    dsimp only [ν₁]
    rw [← inv_pow, Real.sqrt_sq (inv_pos.mpr (hτ₁ i)).le, inv_inv]
  have hEval₂ : ∀ j, Q.eval (ν₂ j) = τ₂ j := fun j => by
    have hmem : ν₂ j ∈ s :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [interpPoly_eval hmem]
    dsimp only [ν₂]
    rw [← inv_pow, Real.sqrt_sq (inv_pos.mpr (hτ₂ j)).le, inv_inv]
  have hQ₁ : Polynomial.aeval M Q = T₁ := by
    rw [aeval_eq_spectralCalculus hEigM₁ Q, hE₁.2]
    dsimp [spectralCalculus]
    exact congrArg (fun d => U₁ * d * U₁ᵀ) (congrArg Matrix.diagonal (funext hEval₁))
  have hQ₂ : Polynomial.aeval M Q = T₂ := by
    rw [aeval_eq_spectralCalculus hEigM₂ Q, hE₂.2]
    dsimp [spectralCalculus]
    exact congrArg (fun d => U₂ * d * U₂ᵀ) (congrArg Matrix.diagonal (funext hEval₂))
  exact hQ₁.symm.trans hQ₂

private theorem sum_subtype_of_zero {V : Type*} [Fintype V] (Q : V → Prop)
    [Fintype {v // Q v}] (g : V → ℝ) (hg : ∀ v, ¬ Q v → g v = 0) :
    ∑ v : V, g v = ∑ v : {v // Q v}, g v.1 := by
  classical
  have h2 : ∑ v : {v // ¬ Q v}, g ((Equiv.sumCompl Q) (Sum.inr v)) = 0 :=
    Finset.sum_eq_zero fun v _ => hg v.1 v.2
  calc
    ∑ v : V, g v =
        (∑ v : {v // Q v}, g ((Equiv.sumCompl Q) (Sum.inl v))) +
          ∑ v : {v // ¬ Q v}, g ((Equiv.sumCompl Q) (Sum.inr v)) := by
      rw [← (Equiv.sumCompl Q).sum_comp, Fintype.sum_sum_type]
    _ = ∑ v : {v // Q v}, g ((Equiv.sumCompl Q) (Sum.inl v)) := by rw [h2, add_zero]
    _ = ∑ v : {v // Q v}, g v.1 :=
      Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl

private theorem mulVec_submatrix_injective {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : Function.Injective A.mulVec)
    (P Q : V → Prop) [Fintype {v // Q v}]
    (hPQ : ∀ v, P v ↔ ¬ Q v) (hzero : ∀ r s, Q r → Q s → A r s = 0) :
    Function.Injective
      (A.submatrix (Subtype.val : {v // P v} → V) (Subtype.val : {v // Q v} → V)).mulVec := by
  classical
  intro x y hxy
  let B := A.submatrix (Subtype.val : {v // P v} → V) (Subtype.val : {v // Q v} → V)
  have hBxy : B *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let z : V → ℝ := fun v => if hv : Q v then x ⟨v, hv⟩ - y ⟨v, hv⟩ else 0
  have hAz : A *ᵥ z = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hr : Q r
    · refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : Q s
      · simp [hzero r s hr hs]
      · simp [z, hs]
    · have hrP : P r := (hPQ r).mpr hr
      have hsub := congrFun hBxy ⟨r, hrP⟩
      simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hsub
      rw [sum_subtype_of_zero Q (fun s => A r s * z s) fun s hs => by simp [z, hs]]
      calc
        ∑ s : {v // Q v}, A r s.1 * z s.1 =
            ∑ s : {v // Q v}, A r s.1 * (x s - y s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [z, s.2]
        _ = 0 := hsub
  have hz : z = 0 := hA (hAz.trans (Matrix.mulVec_zero A).symm)
  ext ⟨s, hs⟩
  have hzs := congrFun hz s
  simp only [z, dite_eq_left_of_eq_true (eq_true hs), Pi.zero_apply, sub_eq_zero] at hzs
  exact hzs

end Helpers

/-- **Hall's alternant bond-order matrix theorem.** Let $G$ be a finite simple graph that is
bipartite with parts $S$ and its complement, with adjacency matrix $A$, and let $U$ be real
orthogonal and $\mu$ real with $A = U \operatorname{diag}(\mu) U^{\top}$. Let
$P = U \operatorname{diag}(n_i) U^{\top}$, where $n_i$ is $2$, $1$ or $0$ as $\mu_i$ is positive,
zero or negative: the charge–bond-order matrix $2P_+ + P_0$ of the neutral molecule, with $P_+$
and $P_0$ the orthogonal projections onto the sums of the eigenspaces with positive and with zero
eigenvalue. Let
$\operatorname{sgn}(A) = U \operatorname{diag}(\operatorname{sgn} \mu_i) U^{\top}$, where
$\operatorname{sgn} 0 = 0$. Then:

* $P = I + \operatorname{sgn}(A)$;
* $P$ is symmetric, $P_{rr} = 1$ for every vertex $r$, and $P_{rs} = 0$ for distinct vertices
  $r$ and $s$ in the same part;
* if $\det A \ne 0$, then the two parts have the same size, $(P/2)^2 = P/2$, there is a positive
  definite matrix $T$ with $T^2 A^2 = I$, and $P = I + AT$ for every such $T$;
* if $\det A \ne 0$ and $B$ is the block of $A$ with rows indexed by $S$ and columns by its
  complement, there is a positive definite matrix $T$ indexed by $S$ with $T^2 B B^{\top} = I$,
  and every such $T$ has $P_{rs} = (TB)_{rs}$ for all $r \in S$ and $s \notin S$.

A positive definite $T$ with $T^2 M = I$ is the inverse square root $M^{-1/2}$, so the last two
items say that $P = I + A (A^2)^{-1/2}$ and that the bond orders between the two parts are the
entries of $(B B^{\top})^{-1/2} B$.

Sources: [V. Gineityte, *Quasi-classical alternatives in quantum chemistry*, arXiv:1402.6268v1, 2014 (§12, Eqs. (12.1)–(12.2), pp. 54–55)](https://arxiv.org/pdf/1402.6268v1#page=54),
crediting G. G. Hall (Proc. R. Soc. Lond. A 229, 1955), where the charge–bond-order matrix of
an alternant hydrocarbon has diagonal blocks $I$ and off-diagonal blocks $RB$ and $B^{\top} R$
with $R = (B B^{\top})^{-1/2}$;
[E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (pp. 4–5)](https://arxiv.org/pdf/cond-mat/9304015v1#page=4),
for $P_{rr} = 1$, and $P_{rs} = 0$ for distinct $r$ and $s$ in the same part, also when $A$ is
singular; the cited sources do not prove the identity $P = I + \operatorname{sgn}(A)$. -/
public theorem hall_bondOrderMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (U : Matrix V V ℝ) (μ : V → ℝ) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
      chargeBondOrderMatrix U μ = 1 + spectralCalculus U μ realSign ∧
      (chargeBondOrderMatrix U μ).IsSymm ∧
      (∀ r : V, chargeBondOrderMatrix U μ r r = 1) ∧
      (∀ r s : V, r ≠ s → (r ∈ S ↔ s ∈ S) → chargeBondOrderMatrix U μ r s = 0) ∧
      ((G.adjMatrix ℝ).det ≠ 0 →
        S.card = Sᶜ.card ∧
        (∃ T : Matrix V V ℝ, T.PosDef ∧ T * T * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1) ∧
        (∃ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef ∧
          T * T * ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1) *
            ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1))ᵀ) = 1) ∧
        ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) *
          ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) =
          (1 / 2 : ℝ) • chargeBondOrderMatrix U μ ∧
        (∀ T : Matrix V V ℝ, T.PosDef → T * T * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1 →
          chargeBondOrderMatrix U μ = 1 + G.adjMatrix ℝ * T) ∧
        ∀ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef →
          T * T * ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1) *
            ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1))ᵀ) = 1 →
          ∀ (r : {v // v ∈ S}) (s : {v // v ∉ S}),
            chargeBondOrderMatrix U μ r.1 s.1 =
              (T * (G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
                (fun v : {v // v ∉ S} => v.1)) r s) := by
  intro hbip hEig
  set A : Matrix V V ℝ := G.adjMatrix ℝ
  set P : Matrix V V ℝ := chargeBondOrderMatrix U μ
  have hOcc : ∀ t : ℝ, huckelOccupation t = 1 + realSign t := by
    intro t
    by_cases h1 : 0 < t <;> by_cases h2 : t < 0 <;>
      simp [huckelOccupation, realSign, h1, h2] <;> linarith
  have hP_eq : P = 1 + spectralCalculus U μ realSign := by
    calc
      P = spectralCalculus U μ (fun t => 1 + realSign t) :=
        spectralCalculus_congr U μ fun i => hOcc (μ i)
      _ = spectralCalculus U μ (fun _ => 1) + spectralCalculus U μ realSign :=
        spectralCalculus_add U μ _ _
      _ = 1 + spectralCalculus U μ realSign := by rw [spectralCalculus_one hEig.1]
  have hP_symm : P.IsSymm := spectralCalculus_isSymm U μ huckelOccupation
  let D : Matrix V V ℝ := Matrix.diagonal (partSign (S : Set V))
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := V) (α := ℝ) using 2
    funext r
    dsimp [partSign]
    split_ifs <;> norm_num
  have hBip_same : ∀ r s : V, (r ∈ S ↔ s ∈ S) → A r s = 0 := by
    intro r s hrs
    by_contra hne
    have hadj : G.Adj r s := by
      by_contra hna
      exact hne (by simp [A, SimpleGraph.adjMatrix_apply, hna])
    by_cases hr : r ∈ S
    · have hs : s ∈ S := hrs.mp hr
      exact hbip.mem_of_mem_adj hr hadj hs
    · have hs : s ∉ S := fun h => hr (hrs.mpr h)
      exact hr (hbip.mem_of_mem_adj' hs hadj)
  have hDAD : D * A * D = -A := by
    ext r s
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases hr : r ∈ S <;> by_cases hs : s ∈ S
    · have h0 := hBip_same r s (by simp [hr, hs])
      simp [h0]
    · simp [partSign, hr, hs]
    · simp [partSign, hr, hs]
    · have h0 := hBip_same r s (by simp [hr, hs])
      simp [h0]
  have hNegSign : ∀ t : ℝ, realSign (-t) = -realSign t := by
    intro t
    by_cases h1 : 0 < t
    · simp [realSign, h1, show ¬ (0 : ℝ) < -t by linarith, show -t < 0 by linarith]
    · by_cases h2 : t < 0
      · simp [realSign, h1, h2, show (0 : ℝ) < -t by linarith]
      · have h0 : t = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [realSign, h0]
  have hEigNeg : IsOrthonormalEigendecomposition (-A) U (fun i => -μ i) := by
    refine ⟨hEig.1, ?_⟩
    have hneg : Matrix.diagonal (fun i => -μ i) = -Matrix.diagonal μ := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hEig.2, hneg, Matrix.mul_neg, Matrix.neg_mul]
  let s₁ : Finset ℝ := Finset.univ.image μ ∪ Finset.univ.image (fun i => -μ i)
  let Q₁ := interpPoly s₁ realSign
  have hQ₁_pos : Polynomial.aeval A Q₁ = spectralCalculus U μ realSign := by
    rw [aeval_eq_spectralCalculus hEig Q₁]
    refine spectralCalculus_congr U μ fun i => ?_
    exact interpPoly_eval (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hQ₁_neg : Polynomial.aeval (-A) Q₁ = -spectralCalculus U μ realSign := by
    rw [aeval_eq_spectralCalculus hEigNeg Q₁,
      ← neg_one_smul ℝ (spectralCalculus U μ realSign),
      ← spectralCalculus_smul]
    dsimp [spectralCalculus]
    refine congrArg (fun d => U * d * Uᵀ) (congrArg Matrix.diagonal (funext fun i => ?_))
    have hmem : -μ i ∈ s₁ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [interpPoly_eval hmem, hNegSign]
    ring
  have hD_sgn : D * spectralCalculus U μ realSign * D = -spectralCalculus U μ realSign := by
    have hConj := conj_aeval_eq_aeval hDD hDAD Q₁
    rwa [hQ₁_pos, hQ₁_neg] at hConj
  have hsgn_same : ∀ r s : V,
      (r ∈ S ↔ s ∈ S) → spectralCalculus U μ realSign r s = 0 := by
    intro r s hrs
    have hentry := congrFun (congrFun hD_sgn r) s
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at hentry
    by_cases hr : r ∈ S
    · have hs : s ∈ S := hrs.mp hr
      simp [partSign, hr, hs] at hentry
      linarith
    · have hs : s ∉ S := fun h => hr (hrs.mpr h)
      simp [partSign, hr, hs] at hentry
      linarith
  have hP_diag : ∀ r : V, P r r = 1 := fun r => by
    rw [hP_eq, Matrix.add_apply, Matrix.one_apply_eq, hsgn_same r r Iff.rfl, add_zero]
  have hP_same : ∀ r s : V,
      r ≠ s → (r ∈ S ↔ s ∈ S) → P r s = 0 := fun r s hne hrs => by
    rw [hP_eq, Matrix.add_apply, Matrix.one_apply_ne hne, hsgn_same r s hrs, zero_add]
  refine ⟨hP_eq, hP_symm, hP_diag, hP_same, fun hdet => ?_⟩
  have hμ_ne : ∀ i : V, μ i ≠ 0 := by
    intro i hi
    apply hdet
    rw [hEig.2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : ∏ j : V, μ j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hprod]
  have hA_inj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit)
  let B : Matrix {v // v ∈ S} {v // v ∉ S} ℝ :=
    A.submatrix (fun v : {v // v ∈ S} => v.1) (fun v : {v // v ∉ S} => v.1)
  have hB_inj : Function.Injective B.mulVec :=
    mulVec_submatrix_injective hA_inj (· ∈ S) (· ∉ S) (fun _ => not_not.symm)
      fun r s hr hs => hBip_same r s (by simp [hr, hs])
  have hBt_inj : Function.Injective
      (A.submatrix (fun v : {v // v ∉ S} => v.1) (fun v : {v // v ∈ S} => v.1)).mulVec :=
    mulVec_submatrix_injective hA_inj (· ∉ S) (· ∈ S) (fun _ => Iff.rfl)
      fun r s hr hs => hBip_same r s (by simp [hr, hs])
  have hcard_le₁ : Fintype.card {v // v ∉ S} ≤ Fintype.card {v // v ∈ S} := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin B) hB_inj
  have hcard_le₂ : Fintype.card {v // v ∈ S} ≤ Fintype.card {v // v ∉ S} := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective
        (f := Matrix.mulVecLin
          (A.submatrix (fun v : {v // v ∉ S} => v.1) (fun v : {v // v ∈ S} => v.1)))
        hBt_inj
  have hcard : S.card = Sᶜ.card := by
    have h1 : Fintype.card {v // v ∈ S} = S.card := Fintype.card_coe S
    have h2 : Fintype.card {v // v ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe Sᶜ]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm)
    omega
  let T₀ : Matrix V V ℝ := spectralCalculus U μ (fun t => |t|⁻¹)
  have hT₀_pos : T₀.PosDef :=
    spectralCalculus_posDef hEig.1 fun i => inv_pos.mpr (abs_pos.mpr (hμ_ne i))
  have hA_def : A = spectralCalculus U μ id := hEig.2
  have hT₀_sq : T₀ * T₀ * (A * A) = 1 := by
    conv_lhs => rhs; rw [hA_def]
    rw [spectralCalculus_mul hEig.1, spectralCalculus_mul hEig.1, spectralCalculus_mul hEig.1]
    calc
      spectralCalculus U μ (fun t => |t|⁻¹ * |t|⁻¹ * (id t * id t)) =
          spectralCalculus U μ (fun _ => 1) := by
        refine spectralCalculus_congr U μ fun i => ?_
        calc
          |μ i|⁻¹ * |μ i|⁻¹ * (id (μ i) * id (μ i)) =
              (|μ i| * |μ i|)⁻¹ * (μ i * μ i) := by rw [id_eq, mul_inv]
          _ = (μ i * μ i)⁻¹ * (μ i * μ i) := by rw [← sq, sq_abs, sq]
          _ = 1 := inv_mul_cancel₀ (mul_ne_zero (hμ_ne i) (hμ_ne i))
      _ = 1 := spectralCalculus_one hEig.1 μ
  have hMul_abs : ∀ t : ℝ, t ≠ 0 → t * |t|⁻¹ = realSign t := fun t ht => by
    by_cases h1 : 0 < t
    · rw [abs_of_pos h1, mul_inv_cancel₀ h1.ne']
      simp [realSign, h1]
    · have h2 : t < 0 := lt_of_le_of_ne (not_lt.mp h1) ht
      rw [abs_of_neg h2, show realSign t = -1 by simp [realSign, h1, h2], inv_neg, mul_neg,
        mul_inv_cancel₀ h2.ne]
  have hAT₀ : A * T₀ = spectralCalculus U μ realSign := by
    rw [hA_def, spectralCalculus_mul hEig.1]
    exact spectralCalculus_congr U μ fun i => hMul_abs (μ i) (hμ_ne i)
  have hT₀A : T₀ * A = spectralCalculus U μ realSign := by
    rw [hA_def, spectralCalculus_mul hEig.1]
    refine spectralCalculus_congr U μ fun i => ?_
    rw [mul_comm]
    exact hMul_abs (μ i) (hμ_ne i)
  have hIdemp : ((1 / 2 : ℝ) • P) * ((1 / 2 : ℝ) • P) = (1 / 2 : ℝ) • P := by
    have hHalf : (1 / 2 : ℝ) • P =
        spectralCalculus U μ (fun t => (1 / 2) * huckelOccupation t) :=
      (spectralCalculus_smul U μ (1 / 2) huckelOccupation).symm
    rw [hHalf, spectralCalculus_mul hEig.1]
    refine spectralCalculus_congr U μ fun i => ?_
    by_cases h1 : 0 < μ i
    · simp [huckelOccupation, h1]
    · simp [huckelOccupation, h1, hμ_ne i]
  have hUniqV : ∀ T : Matrix V V ℝ, T.PosDef → T * T * (A * A) = 1 → P = 1 + A * T := by
    intro T hT hTA
    have hEq : T = T₀ := eq_of_posDef_sq_mul_eq_one hT hT₀_pos hTA hT₀_sq
    rw [hEq, hAT₀, ← hP_eq]
  have hDAA : D * (A * A) * D = A * A := by
    calc
      D * (A * A) * D = D * A * (D * D) * A * D := by simp [hDD, Matrix.mul_assoc]
      _ = (D * A * D) * (D * A * D) := by simp [Matrix.mul_assoc]
      _ = (-A) * (-A) := by rw [hDAD]
      _ = A * A := by simp
  have hEigAA : IsOrthonormalEigendecomposition (A * A) U (fun i => μ i ^ 2) := by
    refine ⟨hEig.1, ?_⟩
    rw [← sq, pow_eq_spectralCalculus hEig 2]
    rfl
  let s₂ : Finset ℝ := Finset.univ.image (fun i => μ i ^ 2)
  let Q₂ := interpPoly s₂ (fun x => (Real.sqrt x)⁻¹)
  have hQ₂_AA : Polynomial.aeval (A * A) Q₂ = T₀ := by
    rw [aeval_eq_spectralCalculus hEigAA Q₂]
    dsimp [spectralCalculus, T₀]
    refine congrArg (fun d => U * d * Uᵀ) (congrArg Matrix.diagonal (funext fun i => ?_))
    have hmem : μ i ^ 2 ∈ s₂ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [interpPoly_eval hmem, Real.sqrt_sq_eq_abs]
  have hDT₀D : D * T₀ * D = T₀ := by
    have hConj := conj_aeval_eq_aeval hDD hDAA Q₂
    rwa [hQ₂_AA] at hConj
  have hT₀_off : ∀ r s : V, ¬ (r ∈ S ↔ s ∈ S) → T₀ r s = 0 := by
    intro r s hns
    have hentry := congrFun (congrFun hDT₀D r) s
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    by_cases hr : r ∈ S
    · have hs : s ∉ S := fun h => hns (by simp [hr, h])
      simp [partSign, hr, hs] at hentry
      linarith
    · have hs : s ∈ S := by_contra fun h => hns (by simp [hr, h])
      simp [partSign, hr, hs] at hentry
      linarith
  let T_S : Matrix {v // v ∈ S} {v // v ∈ S} ℝ :=
    T₀.submatrix (fun v : {v // v ∈ S} => v.1) (fun v : {v // v ∈ S} => v.1)
  have hT_S_pos : T_S.PosDef := hT₀_pos.submatrix Subtype.val_injective
  have hAA_sub : ∀ r₁ r₂ : {v // v ∈ S}, (B * Bᵀ) r₁ r₂ = (A * A) r₁.1 r₂.1 := by
    intro r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.submatrix_apply]
    symm
    rw [sum_subtype_of_zero (fun k => k ∉ S) (fun k => A r₁.1 k * A k r₂.1) fun k hk => by
      have hks : k ∈ S := not_not.mp hk
      rw [hBip_same r₁.1 k (by simp [r₁.2, hks]), zero_mul]]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hT₀T₀_zero :
      ∀ r₁ : {v // v ∈ S}, ∀ k : V, k ∉ S → (T₀ * T₀) r₁.1 k = 0 := by
    intro r₁ k hk
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [hT₀_off j k (by simp [hj, hk]), mul_zero]
    · rw [hT₀_off r₁.1 j (by simp [r₁.2, hj]), zero_mul]
  have hT₀T₀_sub :
      ∀ r₁ r₂ : {v // v ∈ S}, (T_S * T_S) r₁ r₂ = (T₀ * T₀) r₁.1 r₂.1 := by
    intro r₁ r₂
    simp only [Matrix.mul_apply, T_S, Matrix.submatrix_apply]
    symm
    refine sum_subtype_of_zero (fun j => j ∈ S) (fun j => T₀ r₁.1 j * T₀ j r₂.1)
      fun j hj => ?_
    rw [hT₀_off r₁.1 j (by simp [r₁.2, hj]), zero_mul]
  have hT_S_sq : T_S * T_S * (B * Bᵀ) = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply]
    calc
      ∑ k : {v // v ∈ S}, (T_S * T_S) r₁ k * (B * Bᵀ) k r₂ =
          ∑ k : {v // v ∈ S}, (T₀ * T₀) r₁.1 k.1 * (A * A) k.1 r₂.1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hT₀T₀_sub r₁ k, hAA_sub k r₂]
      _ = ∑ k : V, (T₀ * T₀) r₁.1 k * (A * A) k r₂.1 := by
        symm
        exact sum_subtype_of_zero (fun k => k ∈ S)
          (fun k => (T₀ * T₀) r₁.1 k * (A * A) k r₂.1) fun k hk => by
          rw [hT₀T₀_zero r₁ k hk, zero_mul]
      _ = (T₀ * T₀ * (A * A)) r₁.1 r₂.1 := rfl
      _ = (1 : Matrix V V ℝ) r₁.1 r₂.1 := by rw [hT₀_sq]
      _ = (1 : Matrix {v // v ∈ S} {v // v ∈ S} ℝ) r₁ r₂ := by
        by_cases h : r₁ = r₂
        · subst h
          simp
        · have hne : r₁.1 ≠ r₂.1 := fun hv => h (Subtype.ext hv)
          simp [h, hne]
  have hUniqS : ∀ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef →
      T * T * (B * Bᵀ) = 1 →
      ∀ (r : {v // v ∈ S}) (s : {v // v ∉ S}), P r.1 s.1 = (T * B) r s := by
    intro T hT hTB r s
    have hEq : T = T_S := eq_of_posDef_sq_mul_eq_one hT hT_S_pos hTB hT_S_sq
    have hne : r.1 ≠ s.1 := fun h => s.2 (h ▸ r.2)
    rw [hEq, hP_eq, ← hT₀A, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    simp only [Matrix.mul_apply, T_S, B, Matrix.submatrix_apply]
    exact sum_subtype_of_zero (fun k => k ∈ S) (fun k => T₀ r.1 k * A k s.1) fun k hk => by
      rw [hT₀_off r.1 k (by simp [r.2, hk]), zero_mul]
  exact ⟨hcard, ⟨T₀, hT₀_pos, hT₀_sq⟩, ⟨T_S, hT_S_pos, hT_S_sq⟩,
    hIdemp, hUniqV, hUniqS⟩

end WantedExt.Chemistry.SpectralMolecularGraphTheory
