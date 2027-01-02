/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Entanglement

/-!
# Quantum Fisher information as the convex roof of variance

## i. A lower bound for all ensembles

An operator whose Hermitian part is the generator has the same real expectation. Its second
moment bounds the squared mean in each pure state by Cauchy–Schwarz.

## ii. An ensemble attaining the bound

On the support, the operator intertwines the square-root columns of the density matrix with
Yu's Hermitian matrix. Diagonalizing that matrix gives a finite ensemble attaining equality.
The generator itself is not compressed when computing the second moment or the Fisher information.
-/

noncomputable section
open Matrix Ensemble
open scoped Matrix ComplexOrder MatrixOrder NNReal
namespace PhyslibExt.QuantumInfo.FisherVarianceRoof

variable {d : Type} [Fintype d] [DecidableEq d]
/-- A pure-state quadratic form, including its imaginary part. -/
private def quad (A : Matrix d d ℂ) (x : d → ℂ) : ℂ := star x ⬝ᵥ (A *ᵥ x)
omit [DecidableEq d] in
private lemma positive_residual (A : Matrix d d ℂ) (ψ : Ket d) :
    (quad A ψ.vec).re ^ 2 ≤ (quad (Aᴴ * A) ψ.vec).re := by
  let x := WithLp.toLp 2 ψ.vec
  let y := WithLp.toLp 2 (A *ᵥ ψ.vec)
  have h := norm_inner_le_norm x y (𝕜 := ℂ)
  have normx : ‖x‖ ^ 2 = 1 := by simpa [x, EuclideanSpace.norm_sq_eq] using ψ.normalized'
  have normy : ‖y‖ ^ 2 = (quad (Aᴴ * A) ψ.vec).re := by
    rw [EuclideanSpace.norm_sq_eq]; unfold quad; rw [← mulVec_mulVec, dotProduct_mulVec]
    rw [← star_mulVec]; simp only [dotProduct, Pi.star_apply, Complex.re_sum, y]
    apply Finset.sum_congr rfl; intro i _
    simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have he : inner ℂ x y = quad A ψ.vec := by change _ ⬝ᵥ _ = _; exact dotProduct_comm ..
  rw [he, show ‖x‖ = 1 by nlinarith [norm_nonneg x], one_mul] at h
  rw [← normy]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr
    ((Complex.abs_re_le_norm _).trans h)) |> fun h ↦ by simpa using h
omit [DecidableEq d] in
private lemma quad_adjoint (A : Matrix d d ℂ) (v : d → ℂ) :
    quad Aᴴ v = star (quad A v) := by
  unfold quad; rw [dotProduct_mulVec (star v) Aᴴ, ← star_mulVec]; rw [← star_dotProduct]
private lemma pure_trace (A : Matrix d d ℂ) (ψ : Ket d) :
    (A * (MState.pure ψ).m).trace = quad A ψ.vec := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply, quad, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change _ * (_ * (starRingEnd ℂ) _) = (starRingEnd ℂ) _ * (_ * _)
  simp only [Ket.apply]; ring

/-- **Pure-state variance.** For the pure projector $P$, the variance is
$\operatorname{tr}(H^2P)-\operatorname{tr}(HP)^2$. It depends only on the ray.

Source: Sixia Yu, *Quantum Fisher Information as the Convex Roof of Variance*,
[arXiv:1302.5311v1, Eq. (2), p. 1](https://arxiv.org/pdf/1302.5311v1#page=1). -/
@[expose] public def variance (H : HermitianMat d ℂ) (ψ : KetUpToPhase d) : ℝ≥0 :=
  Real.toNNReal (((H.mat * H.mat) * (MState.pureQ ψ).m).trace.re -
    (H.mat * (MState.pureQ ψ).m).trace.re ^ 2)
private lemma variance_mk (H : HermitianMat d ℂ) (ψ : Ket d) :
    (variance H (KetUpToPhase.mk ψ) : ℝ) =
      (quad (H.mat * H.mat) ψ.vec).re - (quad H.mat ψ.vec).re ^ 2 := by
  rw [variance, show MState.pureQ (KetUpToPhase.mk ψ) = MState.pure ψ by rfl,
    pure_trace, pure_trace, Real.coe_toNNReal _ (sub_nonneg.mpr ?_)]
  simpa only [H.H.eq] using positive_residual H.mat ψ
private lemma avg_formula {a : Type} [Fintype a] (H : HermitianMat d ℂ) (e : PEnsemble d a) :
    (pure_average_NNReal (variance H ∘ KetUpToPhase.mk) e : ℝ) =
      ∑ k, (e.distr k : ℝ) * ((quad (H.mat * H.mat) (e.states k).vec).re -
        (quad H.mat (e.states k).vec).re ^ 2) := by
  change (∑ k, (e.distr k : ℝ) * (variance H (KetUpToPhase.mk (e.states k)) : ℝ)) = _
  simp_rw [variance_mk]
private lemma sum_quad {a : Type} [Fintype a] (A : Matrix d d ℂ) (e : PEnsemble d a) :
    ∑ k, (e.distr k : ℝ) * (quad A (e.states k).vec).re =
      (A * (mix (toMEnsemble e)).m).trace.re := by
  rw [mix_of, Matrix.mul_sum, trace_sum, Complex.re_sum]; apply Finset.sum_congr rfl; intro k _
  change _ = (A * ((e.distr k : ℝ) • (MState.pure (e.states k)).m)).trace.re
  rw [Matrix.mul_smul, trace_smul, pure_trace]; simp [Complex.real_smul, Complex.mul_re]
omit [DecidableEq d] in
private lemma mean_eq (H : HermitianMat d ℂ) (B : Matrix d d ℂ)
    (hB : B + Bᴴ = H.mat + H.mat) (x : d → ℂ) :
    (quad H.mat x).re = (quad B x).re := by
  have h := congrArg (fun A ↦ (quad A x).re) hB
  simp only [quad, add_mulVec, dotProduct_add, Complex.add_re] at h
  change (quad B x).re + (quad Bᴴ x).re = _ at h; rw [quad_adjoint] at h
  change (quad B x).re + (quad B x).re = (quad H.mat x).re + (quad H.mat x).re at h; linarith
private lemma lower_bound {a : Type} [Fintype a] (H : HermitianMat d ℂ) (B : Matrix d d ℂ)
    (hB : B + Bᴴ = H.mat + H.mat) (e : PEnsemble d a) :
    ((H.mat * H.mat) * (mix (toMEnsemble e)).m).trace.re -
      ((Bᴴ * B) * (mix (toMEnsemble e)).m).trace.re ≤
      pure_average_NNReal (variance H ∘ KetUpToPhase.mk) e := by
  rw [avg_formula, ← sum_quad, ← sum_quad, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro k _
  rw [mul_sub, mean_eq H B hB]
  linarith [mul_le_mul_of_nonneg_left (positive_residual B (e.states k)) (e.distr k).2.1]
private lemma equality_of_eigenvectors {a : Type} [Fintype a] (H : HermitianMat d ℂ)
    (B : Matrix d d ℂ)
    (hB : B + Bᴴ = H.mat + H.mat) (e : PEnsemble d a) (v : a → ℝ)
    (hv : ∀ i, B *ᵥ (e.states i).vec = (v i : ℂ) • (e.states i).vec) :
    ((H.mat * H.mat) * (mix (toMEnsemble e)).m).trace.re -
      ((Bᴴ * B) * (mix (toMEnsemble e)).m).trace.re =
      pure_average_NNReal (variance H ∘ KetUpToPhase.mk) e := by
  rw [avg_formula, ← sum_quad, ← sum_quad, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  let x := (e.states i).vec
  have norm : star x ⬝ᵥ x = 1 := by
    change ∑ j, star (x j) * x j = 1
    simp only [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum]; exact_mod_cast (e.states i).normalized'
  rw [mean_eq H B hB]
  simp only [quad, ← mulVec_mulVec, dotProduct_mulVec (star _) Bᴴ, ← star_mulVec,
    hv, star_smul, dotProduct_smul, smul_dotProduct]
  change _ - _ * _ = _ * (_ - _)
  simp [x, norm] at *; ring

/-- Spectral weight of a matrix entry in the real-expectation certificate. -/
private def weight (a b : ℝ) := if a + b = 0 then 1 else 2 * a / (a + b)
private lemma weight_swap (a b : ℝ) : weight a b + weight b a = 2 := by
  by_cases h : a + b = 0 <;> simp [weight, add_comm b a, h] <;> field_simp; ring
private lemma pair_identity (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b * (1 - weight a b ^ 2) + a * (1 - weight b a ^ 2)) = (a - b) ^ 2 / (a + b) := by
  by_cases h : a + b = 0
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [a0, b0, weight]
  · simp [weight, add_comm b a, h]; field_simp; ring
/-- The spectral sum for a generator expressed in the state's eigenbasis. -/
private def spectral (l : d → ℝ) (h : Matrix d d ℂ) :=
  2 * ∑ i, ∑ j, (l i - l j) ^ 2 / (l i + l j) * ‖h i j‖ ^ 2
/-- **Unitary-family quantum Fisher information.** With $h$ the generator in an orthonormal
state eigenbasis, sum $2(λ_i-λ_j)^2 |h_{ij}|^2/(λ_i+λ_j)$ over all ordered eigenvalue pairs.
Pairs of two zero eigenvalues contribute zero; a pair with just one zero remains in the sum.

Source: Sixia Yu, *Quantum Fisher Information as the Convex Roof of Variance*,
[arXiv:1302.5311v1, Eq. (1), p. 1](https://arxiv.org/pdf/1302.5311v1#page=1). -/
public def fisherInformation (ρ : MState d) (H : HermitianMat d ℂ) : ℝ :=
  let U := ρ.Hermitian.eigenvectorUnitary.val
  spectral ρ.Hermitian.eigenvalues (Uᴴ * H.mat * U)

/-- Real diagonal matrix in spectral coordinates. -/
private abbrev D (l : d → ℝ) : Matrix d d ℂ := diagonal (fun i ↦ (l i : ℂ))
/-- The possibly non-Hermitian certificate, whose Hermitian part is `h` when `h` is Hermitian. -/
private def cert (l : d → ℝ) (h : Matrix d d ℂ) := of fun i j ↦ (weight (l i) (l j) : ℂ) * h i j
omit [Fintype d] [DecidableEq d] in
private lemma cert_real (l : d → ℝ) (h : Matrix d d ℂ) (hh : h.IsHermitian) :
    cert l h + (cert l h)ᴴ = h + h := by
  ext i j; simp only [Matrix.add_apply, cert, of_apply, conjTranspose_apply, star_mul']
  have he := congrFun₂ hh.eq i j; change star (h j i) = h i j at he
  rw [he]; simp only [RCLike.star_def, Complex.conj_ofReal]
  have w := congrArg Complex.ofReal (weight_swap (l i) (l j)); push_cast at w
  linear_combination (h i j) * w
private lemma trace_energy (l : d → ℝ) (A : Matrix d d ℂ) :
    (Aᴴ * A * D l).trace.re = ∑ j, ∑ i, l j * ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul, Complex.re_sum, RCLike.star_def, Complex.conj_mul']
  apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
  simp [← Complex.ofReal_pow, Complex.mul_re, mul_comm]
-- Symmetrizing over the two orders of an eigenvalue pair recovers the SLD coefficient.
private lemma difference (l : d → ℝ) (hl : ∀ i, 0 ≤ l i) (h : Matrix d d ℂ) (hh : h.IsHermitian) :
    (h * h * D l).trace.re - ((cert l h)ᴴ * cert l h * D l).trace.re = spectral l h / 4 := by
  have th := trace_energy l h; rw [hh.eq] at th; rw [th, trace_energy]
  let u i j := l j * (1 - (weight (l i) (l j)) ^ 2) * ‖h i j‖ ^ 2
  have su : ∑ j, ∑ i, l j * ‖h i j‖ ^ 2 - ∑ j, ∑ i, l j * ‖cert l h i j‖ ^ 2 = ∑ i, ∑ j, u i j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_comm (f := u)]; apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
    simp [u, cert, mul_pow, sq_abs]; ring
  rw [su]
  have symm : (∑ i, ∑ j, u i j) + (∑ i, ∑ j, u i j) =
      ∑ i, ∑ j, (l i - l j) ^ 2 / (l i + l j) * ‖h i j‖ ^ 2 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
    have hn : ‖h j i‖ = ‖h i j‖ := by
      simpa only [conjTranspose_apply, norm_star] using congrArg norm (congrFun₂ hh.eq i j)
    simp only [u, hn, ← add_mul, pair_identity _ _ (hl i) (hl j)]
  dsimp only [spectral]; linarith

/-- Indices with strictly positive population. -/
private abbrev Supp (l : d → ℝ) := {i // 0 < l i}
/-- Square-root columns in the eigenbasis, without zero columns. -/
private def roots (l : d → ℝ) : Matrix d (Supp l) ℂ :=
  of fun i j ↦ if i = j.val then (Real.sqrt (l i) : ℂ) else 0
private lemma roots_gram (l : d → ℝ) (hl : ∀ i, 0 ≤ l i) : roots l * (roots l)ᴴ = D l := by
  ext i j; by_cases hi : 0 < l i
  · let a : Supp l := ⟨i, hi⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single a _ (by simp)]
    · by_cases e : i = j
      · subst j; simp [roots, D, a, ← Complex.ofReal_mul, Real.mul_self_sqrt (hl i)]
      · simp [roots, D, a, e, Ne.symm e]
    · intro b _ hn; have ne : i ≠ b.val := fun e ↦ hn (Subtype.ext e.symm); simp [roots, ne]
  · have z : l i = 0 := le_antisymm (le_of_not_gt hi) (hl i)
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun a _ ↦ ?_)]; swap
    · have ne : i ≠ a.val := by rintro rfl; exact hi a.property
      simp [roots, ne]
    by_cases e : i = j
    · subst j; simp [D, z]
    · simp [D, e]
/-- Yu's Hermitian matrix on the support, where every factor under a square root is positive. -/
private def Y (l : d → ℝ) (h : Matrix d d ℂ) : Matrix (Supp l) (Supp l) ℂ := of fun i j ↦
  ((2 * Real.sqrt (l i) * Real.sqrt (l j) / (l i + l j) : ℝ) : ℂ) * h i j
omit [Fintype d] [DecidableEq d] in
private lemma yherm (l : d → ℝ) (h : Matrix d d ℂ) (hh : h.IsHermitian) : (Y l h).IsHermitian := by
  ext i j; simp only [Y, conjTranspose_apply, of_apply, star_mul']
  have e := congrFun₂ hh.eq i.val j.val; change star (h j i) = h i j at e
  rw [e, add_comm (l j)]
  simp only [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
private lemma intertwine (l : d → ℝ) (hl : ∀ i, 0 ≤ l i) (h : Matrix d d ℂ) :
    cert l h * roots l = roots l * Y l h := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j.val _ (by simp)]
  · simp only [roots, of_apply, ite_true]; rw [Matrix.mul_apply]
    by_cases hi : 0 < l i
    · let a : Supp l := ⟨i, hi⟩; rw [Finset.sum_eq_single a _ (by simp)]
      · have den : l i + l j ≠ 0 := ne_of_gt (add_pos hi j.property)
        have he : weight (l i) (l j) * Real.sqrt (l j) =
            Real.sqrt (l i) * (2 * Real.sqrt (l i) * Real.sqrt (l j) / (l i + l j)) := by
          simp only [weight, den, ite_false]; field_simp
          linear_combination -Real.sqrt (l j) * (Real.sq_sqrt (hl i))
        have hc := congrArg Complex.ofReal he; push_cast at hc
        simp only [cert, Y, of_apply, a, ite_true]; push_cast; linear_combination (h i j) * hc
      · intro b _ hn; have ne : i ≠ b.val := fun e ↦ hn (Subtype.ext e.symm); simp [ne]
    · have z : l i = 0 := le_antisymm (le_of_not_gt hi) (hl i)
      simp [cert, weight, z, j.property.ne']
  · intro b _ hn; simp [roots, hn]

private lemma nonzero_roots (l : d → ℝ) (x : Supp l → ℂ) (h : roots l *ᵥ x = 0) : x = 0 := by
  funext i; have eq := congrFun h i.val
  change ∑ j, roots l i.val j * x j = 0 at eq
  rw [Finset.sum_eq_single i _ (by simp)] at eq
  · have ne : (Real.sqrt (l i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr i.property).ne'
    simpa [roots, ne] using eq
  · intro b _ hn; have ne : i.val ≠ b.val := fun e ↦ hn (Subtype.ext e.symm); simp [roots, ne]

/-- Normalizing the nonzero columns of a factor of a state recovers a finite pure ensemble. -/
private lemma ensemble_of_factor {a : Type} [Fintype a] (ρ : MState d) (Z : Matrix d a ℂ)
    (hZ : Z * Zᴴ = ρ.m) (hn : ∀ j, Z.col j ≠ 0) :
    ∃ e : PEnsemble d a, mix (toMEnsemble e) = ρ ∧ ∀ j, 0 < (e.distr j : ℝ) ∧
      Z.col j = (Real.sqrt (e.distr j : ℝ) : ℂ) • (e.states j).vec := by
  classical
  let p (i : a) := ∑ j, ‖Z j i‖ ^ 2
  have ne (i : a) : ∃ j, Z j i ≠ 0 := by by_contra! z; exact hn i (funext z)
  have hp (i : a) : 0 < p i := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) (by
    obtain ⟨j, hj⟩ := ne i; exact ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩)
  let ψ (i : a) := Ket.normalize (Z.col i) (ne i)
  have he (i : a) : Z.col i = (Real.sqrt (p i) : ℂ) • (ψ i).vec := by
    ext j; change Z j i = (Real.sqrt (p i) : ℂ) * (Z j i / (Real.sqrt (p i) : ℂ))
    field_simp [show (Real.sqrt (p i) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne']
  -- The rank-one projectors with these squared column norms reconstruct the original state.
  have m : Z * Zᴴ = ∑ i, p i • (MState.pure (ψ i)).m := by
    ext j k
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      MState.pure_apply, Complex.real_smul]
    apply Finset.sum_congr rfl; intro i _
    have eq (j) := congrFun (he i) j; change ∀ j, Z j i = (Real.sqrt (p i) : ℂ) * (ψ i).vec j at eq
    rw [eq j, eq k]; simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, Ket.apply]
    have sq := congrArg Complex.ofReal (Real.sq_sqrt (hp i).le); push_cast at sq
    linear_combination ((ψ i).vec j * (starRingEnd ℂ) ((ψ i).vec k)) * sq
  have sum : ∑ i, p i = 1 := by
    have t := congrArg (fun X : Matrix d d ℂ ↦ X.trace.re) (m.symm.trans hZ)
    simpa only [trace_sum, Complex.re_sum, trace_smul, MState.tr', Complex.real_smul,
      mul_one, Complex.ofReal_re, Complex.one_re] using t
  let e : PEnsemble d a := ⟨ψ, ProbDistribution.mk' p (fun i ↦ (hp i).le) sum⟩
  exact ⟨e, MState.ext_m ((mix_of _).trans (m.symm.trans hZ)), fun j ↦ ⟨hp j, he j⟩⟩

-- An auxiliary operator B has Hermitian part H and satisfies BZ = Z diag(v).
-- Its quadratic bound is exact on the nonzero columns of Z.
private lemma minimum_of_basis [Nonempty d] (ρ : MState d) (H : HermitianMat d ℂ)
    (U : unitaryGroup d ℂ)
    (l : d → ℝ) (hl : ∀ i, 0 ≤ l i) (de : ρ.m = U.val * D l * U.valᴴ) :
    let F := spectral l (U.valᴴ * H.mat * U.val)
    (convex_roof (variance H) ρ : ℝ) = F / 4 ∧ ∃ e : PEnsemble d (Fin (Fintype.card (Supp l))),
      mix (toMEnsemble e) = ρ ∧ (∀ k, 0 < (e.distr k : ℝ)) ∧
      (pure_average_NNReal (variance H ∘ KetUpToPhase.mk) e : ℝ) = F / 4 := by
  classical
  intro F; let h := U.valᴴ * H.mat * U.val; let A := cert l h; let B := U.val * A * U.valᴴ
  have uu : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.2
  have ui : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.2
  have hh : h.IsHermitian := isHermitian_conjTranspose_mul_mul U.val H.H
  have hu : U.val * h * U.valᴴ = H.mat := by
    dsimp only [h]
    rw [← Matrix.mul_assoc U.val (U.valᴴ * H.mat), ← Matrix.mul_assoc U.val U.valᴴ,
      uu, one_mul, Matrix.mul_assoc, uu, Matrix.mul_one]
  -- In the physical basis the real expectation of B equals that of H on every ket.
  have hb : B + Bᴴ = H.mat + H.mat := by
    rw [← hu]; dsimp only [B]; simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc U.val Aᴴ, ← Matrix.add_mul, ← Matrix.mul_add,
      cert_real _ _ hh, Matrix.mul_add, Matrix.add_mul]
  have traceTransport (X : Matrix d d ℂ) :
      ((U.val * X * U.valᴴ)ᴴ * (U.val * X * U.valᴴ) * ρ.m).trace = (Xᴴ * X * D l).trace := by
    rw [de]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.valᴴ U.val, ui, one_mul]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc, ui, Matrix.mul_one]
  have value : ((H.mat * H.mat) * ρ.m).trace.re - ((Bᴴ * B) * ρ.m).trace.re = F / 4 := by
    have th := traceTransport h; rw [hu, H.H.eq, hh.eq] at th
    rw [th, traceTransport A]; exact difference l hl h hh
  -- Diagonalize on the support, not on the full space where zero weights can occur.
  let V := (yherm l h hh).eigenvectorUnitary
  let v := (yherm l h hh).eigenvalues
  have vv : V.val * V.valᴴ = 1 := mem_unitaryGroup_iff.mp V.2
  have vi : V.valᴴ * V.val = 1 := mem_unitaryGroup_iff'.mp V.2
  let Z := U.val * roots l * V.val
  have fact : Z * Zᴴ = ρ.m := by
    dsimp only [Z]; rw [de]
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.val V.valᴴ,
      vv, Matrix.one_mul, ← Matrix.mul_assoc (roots l) (roots l)ᴴ, roots_gram l hl]
  have bn : B * Z = Z * D v := by
    have eg : Y l h * V.val = V.val * D v := by
      have t := (yherm l h hh).spectral_theorem; change Y l h = V.val * D v * V.valᴴ at t
      rw [t, Matrix.mul_assoc, vi, Matrix.mul_one]
    dsimp only [B, Z, A]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, ui,
      ← Matrix.mul_assoc (cert l h) (roots l), intertwine l hl h, Matrix.one_mul, eg]
  have hn (j : Supp l) : Z.col j ≠ 0 := by
    intro z; change (U.val * roots l * V.val).col j = 0 at z
    simp only [Matrix.col_mul_eq_mulVec_col, ← mulVec_mulVec] at z
    have zero := congrArg (U.valᴴ *ᵥ ·) z; rw [mulVec_mulVec, ui, one_mulVec, mulVec_zero] at zero
    have q := nonzero_roots l _ zero
    have s := congrFun₂ vi j j; rw [Matrix.one_apply_eq] at s
    change star (V.val.col j) ⬝ᵥ V.val.col j = 1 at s
    simp [q] at s
  obtain ⟨e, hm, hpos⟩ := ensemble_of_factor ρ Z fact hn
  have eig (j) : B *ᵥ (e.states j).vec = (v j : ℂ) • (e.states j).vec := by
    have col := congrArg (fun X : Matrix d (Supp l) ℂ ↦ X.col j) bn
    have col' : B *ᵥ Z.col j = (v j : ℂ) • Z.col j := by
      rw [← Matrix.col_mul_eq_mulVec_col, col]; funext i
      simp [D, Matrix.mul_diagonal, mul_comm]
    rw [(hpos j).2, Matrix.mulVec_smul, smul_comm] at col'
    exact (smul_right_injective _ (show (Real.sqrt (e.distr j : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast (Real.sqrt_pos.mpr (hpos j).1).ne')) col'
  -- Reindex the rank-sized ensemble for the two PhysLib convex-roof inequalities.
  let f := Fintype.equivFin (Supp l); let E := congrPEnsemble f e
  have hm' : mix (toMEnsemble E) = ρ := (mix_congrPEnsemble_eq_mix f e).trans hm
  have hpos' (j) : 0 < (E.distr j : ℝ) := (hpos (f.symm j)).1
  have eig' (j) : B *ᵥ (E.states j).vec = (v (f.symm j) : ℂ) • (E.states j).vec := eig _
  have eq := equality_of_eigenvectors H B hb E _ eig'; rw [hm', value] at eq
  have pos : 0 < Fintype.card (Supp l) := by
    by_contra! hn
    let _ : IsEmpty (Fin (Fintype.card (Supp l))) :=
      Fin.isEmpty_iff.mpr (Nat.eq_zero_of_le_zero hn)
    simpa using E.distr.normalized
  let c := pure_average_NNReal (variance H ∘ KetUpToPhase.mk) E
  have min : convex_roof (variance H) ρ = c :=
    le_antisymm (convex_roof_le _ _ ⟨_, pos, E, hm', le_rfl⟩)
      (le_convex_roof _ _ (by
        intro n _ e hE; have t := lower_bound H B hb e; rw [hE, value, eq] at t; exact_mod_cast t))
  exact ⟨by rw [min]; exact eq.symm, E, hm', hpos', eq.symm⟩

/-- **Quantum Fisher information is four times the convex roof of variance.** Every finite pure
ensemble mixing to the given state has average variance at least $F/4$, and an ensemble of as
many strictly positive weights as there are nonzero eigenvalues attains that value.
The state may have any rank, and the
generator need not have zero diagonal in its eigenbasis.

Source: Sixia Yu, *Quantum Fisher Information as the Convex Roof of Variance*, arXiv:1302.5311v1,
[(1)–(4), (6)–(10), p. 1](https://arxiv.org/pdf/1302.5311v1#page=1),
[(11)–(12), p. 2](https://arxiv.org/pdf/1302.5311v1#page=2).
Yu states attainment for arbitrary states and observables,
with an ensemble indexed by the nonzero spectrum. -/
public theorem convex_roof_variance [Nonempty d] (ρ : MState d) (H : HermitianMat d ℂ) :
    (convex_roof (variance H) ρ : ℝ) = fisherInformation ρ H / 4 ∧
      ∃ e : PEnsemble d (Fin (Fintype.card {i // 0 < ρ.Hermitian.eigenvalues i})),
        mix (toMEnsemble e) = ρ ∧ (∀ k, 0 < (e.distr k : ℝ)) ∧
        (pure_average_NNReal (variance H ∘ KetUpToPhase.mk) e : ℝ) = fisherInformation ρ H / 4 := by
  exact minimum_of_basis ρ H ρ.Hermitian.eigenvectorUnitary _ ρ.eigenvalue_nonneg
    ρ.Hermitian.spectral_theorem

/-- **Spectral formula in any state eigenbasis.** Changing the basis inside a repeated-eigenvalue
subspace does not change the result. The generator's entries between the support and the kernel
are included, even though no positive-weight ensemble ket has a component in the kernel.

Source: Sixia Yu, *Quantum Fisher Information as the Convex Roof of Variance*,
[arXiv:1302.5311v1, (1), p. 1](https://arxiv.org/pdf/1302.5311v1#page=1). -/
public lemma fisherInformation_of_diagonalization [Nonempty d] (ρ : MState d) (H : HermitianMat d ℂ)
    (U : unitaryGroup d ℂ) (l : d → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hρ : ρ.m = U.val * diagonal (fun i ↦ (l i : ℂ)) * U.valᴴ) : fisherInformation ρ H =
      2 * ∑ i, ∑ j, (l i - l j) ^ 2 / (l i + l j) * ‖(U.valᴴ * H.mat * U.val) i j‖ ^ 2 := by
  have h := (minimum_of_basis ρ H U l hl hρ).1; rw [(convex_roof_variance ρ H).1] at h
  dsimp only [spectral] at h; linarith

end PhyslibExt.QuantumInfo.FisherVarianceRoof
