/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.WignerMatrixReal
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.GaussianBetaEnsemble
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.Rev
import MathlibExt.Analysis.Calculus.Jacobian
import MathlibExt.Probability.Distributions.Dirichlet
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.MeasureTheory.Function.JacobianOneDim
import MathlibExt.Analysis.Calculus.LocalInverseBridge
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Cholesky
import MathlibExt.LinearAlgebra.Matrix.QR
import Mathlib.Tactic

/-!
# Joint eigenvalue density of the GOE and GUE

The Gaussian ensembles are normalized so that their limiting spectra fill `[-2, 2]`.
The ordered eigenvalue density is supported on the strict Weyl chamber. Its normalizer
is the Gaussian Selberg integral divided by `N! `.

The proof works with real Jacobi matrices for both ensembles. At each step a measurable
orthogonal or unitary transformation aligns the part of the active block's first column below
the diagonal with the first coordinate axis. The Jacobi coefficients are independent, with
normal diagonal entries and scaled chi subdiagonal entries `χ_{β(N−k)} / √(βN)` for
`1 ≤ k < N`.

For the change of variables, the moments at the first basis vector give common local
coordinates for Jacobi coefficients and for spectral nodes and weights. The Krylov determinant
and a confluent Vandermonde determinant give the Jacobian; orthogonalizing weighted polynomials
gives the global inverse. Integrating out the spectral weights leaves a Dirichlet integral.

The tridiagonal model and its spectral change of variables follow I. Dumitriu and A. Edelman,
*Matrix Models for Beta Ensembles*, J. Math. Phys. 43 (2002), §II, Theorem 2.12,
https://doi.org/10.1063/1.1507823.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.WignerMatrixMomentsWanted
open MathlibExt.Probability.BenArousGuionnetWanted

namespace MathlibExt.Probability.GaussianEigenvalueDensityWanted

/-- The eigenvalues in increasing order, with multiplicities, obtained by reversing
Mathlib's decreasing enumeration. -/
noncomputable def increasingEigenvalues {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (i : Fin N) : ℝ :=
  hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i.rev)

/-- Reversing the decreasing enumeration gives an increasing enumeration. -/
lemma increasingEigenvalues_monotone {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : Monotone (increasingEigenvalues hH) := by
  intro i j hij
  apply hH.eigenvalues₀_antitone
  simpa using (Fin.rev_le_rev.mpr hij)

/-- The strict Weyl chamber `λ₀ < ⋯ < λₙ₋₁`. -/
def strictWeylChamber (N : ℕ) : Set (Fin N → ℝ) := {x | StrictMono x}

/-- The Gamma-product expression used as the normalizer in
`joint_eigenvalue_density_gaussian`: the rescaled Gaussian Selberg product, including the
scaling from `exp(-∑ xᵢ² / 2)` to `exp(-(β N / 4) ∑ xᵢ²)` and the factor `1 / N! `.
Under that theorem's hypotheses (`N ≥ 1`, `β ∈ {1, 2}`) this equals the chamber integral
of `betaEnsembleWeight` and is positive; for other parameters it is just this real-valued
formula. -/
noncomputable def gaussianEigenvalueNormalizer (β : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi) ^ ((N : ℝ) / 2) *
    (2 / (β * N)) ^ ((N : ℝ) / 2 + β * N * ((N : ℝ) - 1) / 4) *
    (∏ j : Fin N, Real.Gamma (1 + ((j : ℕ) + 1 : ℝ) * β / 2) /
      Real.Gamma (1 + β / 2)) / (N.factorial : ℝ)

/-- Let `Z` be `gaussianEigenvalueNormalizer β N`. Off the strict Weyl chamber the function is zero.
On the chamber it is `betaEnsembleWeight β N` times the reciprocal of `max(Z, 0)` in the extended
nonnegative reals, where the reciprocal of zero is infinity and zero times infinity is zero. Under
the hypotheses of `joint_eigenvalue_density_gaussian` (`N ≥ 1`, `β ∈ {1, 2}`) this is the normalized
ordered eigenvalue density; for other parameters it is just this chamber-supported function. -/
noncomputable def gaussianEigenvalueDensity (β : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  (strictWeylChamber N).indicator
    (fun y => (ENNReal.ofReal (gaussianEigenvalueNormalizer β N))⁻¹ *
      betaEnsembleWeight β N y) x

/-- The real coordinates of a Hermitian matrix: diagonal entries, together with both
real and imaginary parts of strict upper-triangular entries. -/
def gueCoordinate {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) :
    (Fin N ⊕ ({p : Fin N × Fin N // p.1 < p.2} × Bool)) → Ω → ℝ
  | .inl i, ω => (H ω i i).re
  | .inr (p, b), ω => if b then (H ω p.1.1 p.1.2).im else (H ω p.1.1 p.1.2).re

private lemma normalizer_pos {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    0 < gaussianEigenvalueNormalizer β N := by
  unfold gaussianEigenvalueNormalizer
  apply div_pos _ (by positivity)
  apply mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _))
  apply Finset.prod_pos
  intro j _
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

private lemma chamber_measurable (N : ℕ) : MeasurableSet (strictWeylChamber N) := by
  have heq : strictWeylChamber N = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i < j),
      {x : Fin N → ℝ | x i < x j} := by
    ext x
    simp [strictWeylChamber, StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun (_ : i < j) => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private lemma weight_measurable (β : ℝ) (N : ℕ) : Measurable (betaEnsembleWeight β N) := by
  unfold betaEnsembleWeight
  fun_prop

private lemma density_inside {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    {x : Fin N → ℝ} (hx : x ∈ strictWeylChamber N) : gaussianEigenvalueDensity β N x =
      ENNReal.ofReal (((∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), (x j - x i) ^ β) *
        Real.exp (-(β * N / 4) * ∑ i, x i ^ 2)) / gaussianEigenvalueNormalizer β N) := by
  rw [gaussianEigenvalueDensity, Set.indicator_of_mem hx, betaEnsembleWeight,
    ENNReal.ofReal_div_of_pos (normalizer_pos hN hβ), div_eq_mul_inv, mul_comm]
  congr 2
  apply congrArg₂ (· * ·) _ rfl
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  rw [abs_of_nonpos (sub_nonpos.mpr (hx (Finset.mem_filter.mp hj).2).le), neg_sub]

private lemma law_ae_chamber {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ} {N : ℕ}
    {eigs : Ω → Fin N → ℝ} (hlaw : HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N))
      P) :
    ∀ᵐ ω ∂P, eigs ω ∈ strictWeylChamber N := by
  have hc := chamber_measurable N
  rw [ae_iff]
  change P (eigs ⁻¹' (strictWeylChamber N)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hc.compl, hlaw.map_eq,
    withDensity_apply _ hc.compl]
  apply setLIntegral_eq_zero hc.compl
  intro x hx
  exact Set.indicator_of_notMem hx _

private lemma law_chamber_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    {eigs : Ω → Fin N → ℝ} (hlaw : HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N))
      P) :
    (∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x) =
      ENNReal.ofReal (gaussianEigenvalueNormalizer β N) := by
  let z := ENNReal.ofReal (gaussianEigenvalueNormalizer β N)
  have hz : z ≠ 0 := (ENNReal.ofReal_pos.mpr (normalizer_pos hN hβ)).ne'
  have hmass := congrArg (fun μ : Measure (Fin N → ℝ) => μ Set.univ) hlaw.map_eq
  rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmass
  change 1 = ∫⁻ x, (strictWeylChamber N).indicator
    (fun y => z⁻¹ * betaEnsembleWeight β N y) x at hmass
  rw [lintegral_indicator (chamber_measurable N),
    lintegral_const_mul _ (weight_measurable β N)] at hmass
  calc
    _ = z * (z⁻¹ * ∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hz ENNReal.ofReal_ne_top, one_mul]
    _ = z := by rw [← hmass, mul_one]

private lemma chamber_one : strictWeylChamber 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x i j hij
  exact (hij.ne (Subsingleton.elim i j)).elim

private lemma normalizer_one {β : ℝ} (hβ : 0 < β) :
    gaussianEigenvalueNormalizer β 1 = Real.sqrt (2 * Real.pi * (2 / β)) := by
  have hg : Real.Gamma (1 + β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.sqrt_mul (by positivity)]
  simp [gaussianEigenvalueNormalizer, hg, Real.sqrt_eq_rpow]

private lemma eigenvalue_one {H : Matrix (Fin 1) (Fin 1) ℂ} (hH : H.IsHermitian)
    (i : Fin 1) : increasingEigenvalues hH i = (H 0 0).re := by
  have he : increasingEigenvalues hH i = hH.eigenvalues 0 := by
    apply congrArg hH.eigenvalues₀
    have : Subsingleton (Fin (Fintype.card (Fin 1))) := by
      simp only [Fintype.card_unique]
      infer_instance
    exact Subsingleton.elim _ _
  rw [he]
  have htr := congrArg Complex.re hH.trace_eq_sum_eigenvalues
  simpa [Matrix.trace] using htr.symm

private lemma density_one (β : ℝ) (hβ : 0 < β) (x : Fin 1 → ℝ) :
    gaussianEigenvalueDensity β 1 x = gaussianPDF 0 (2 / β.toNNReal) (x 0) := by
  rw [density_inside (by decide) hβ (chamber_one ▸ Set.mem_univ x), normalizer_one hβ]
  apply congrArg ENNReal.ofReal
  have hlt (i j : Fin 1) : ¬ i < j := by rw [Subsingleton.elim i j]; exact lt_irrefl _
  simp [gaussianPDFReal, hlt, Real.toNNReal_of_nonneg hβ.le, div_eq_mul_inv]
  ring_nf

private noncomputable def triangle {N : ℕ} (f : Fin N → Fin N → ℝ) :=
  ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), f i j

private lemma triangle_sq {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f j i = f i j) :
    triangle f ^ 2 = ∏ i, ∏ j, if i = j then 1 else f i j := by
  classical
  simp only [triangle, Finset.prod_filter, sq]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt, hf i j]

private lemma triangle_perm {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f j i = f i j)
    (hpos : ∀ i j, 0 ≤ f i j) (σ : Equiv.Perm (Fin N)) :
    triangle (fun i j => f (σ i) (σ j)) = triangle f := by
  have hn (g : Fin N → Fin N → ℝ) (hg : ∀ i j, 0 ≤ g i j) : 0 ≤ triangle g :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hg i j
  apply (sq_eq_sq₀ (hn _ fun _ _ => hpos _ _) (hn _ hpos)).mp
  rw [triangle_sq _ (fun i j => hf (σ i) (σ j)), triangle_sq _ hf]
  calc
    _ = ∏ i, ∏ j, if σ i = σ j then 1 else f (σ i) (σ j) := by simp only [σ.injective.eq_iff]
    _ = _ := (Equiv.prod_comp σ fun i => ∏ j, if i = σ j then 1 else f i (σ j)).trans
      (Finset.prod_congr rfl fun i _ => Equiv.prod_comp σ fun j => if i = j then 1 else f i j)

private lemma weight_perm {N : ℕ} (β : ℝ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    betaEnsembleWeight β N (x ∘ σ) = betaEnsembleWeight β N x := by
  let f (i j : Fin N) := |x i - x j| ^ β
  have he := triangle_perm f (fun i j => by simp only [f, abs_sub_comm (x j) (x i)])
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) σ
  have hs := Equiv.sum_comp σ (fun i => x i ^ 2)
  unfold betaEnsembleWeight
  change ENNReal.ofReal (triangle (fun i j => f (σ i) (σ j)) * Real.exp (_ * ∑ i, x (σ i) ^ 2)) = _
  rw [he, hs]
  rfl

private lemma weight_tie {N : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin N → ℝ}
    (hx : ¬ Function.Injective x) : betaEnsembleWeight β N x = 0 := by
  classical
  obtain ⟨i, j, heq, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by simpa [Function.Injective] using hx
  wlog hlt : i < j generalizing i j
  · exact this j i heq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  unfold betaEnsembleWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by simp [heq, Real.zero_rpow hβ.ne'])),
    zero_mul, ENNReal.ofReal_zero]

private lemma sorted_chamber_iff {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin N)) : x ∘ σ ∈ strictWeylChamber N ↔ σ = Tuple.sort x := by
  rw [Tuple.eq_sort_iff]
  constructor
  · intro h
    exact ⟨h.monotone, fun _ _ _ he => (hx he).le⟩
  · intro h
    exact fun i j hij => (h.1 hij.le).lt_of_ne ((hx.comp σ.injective).ne hij.ne)

private lemma full_mass {N : ℕ} {β : ℝ} (hβ : 0 < β) :
    (∫⁻ x, betaEnsembleWeight β N x) =
      (N.factorial : ℝ≥0∞) * ∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x := by
  classical
  let g := (strictWeylChamber N).indicator (betaEnsembleWeight β N)
  have hg : Measurable g := (weight_measurable β N).indicator (chamber_measurable N)
  have hpoint (x : Fin N → ℝ) : (∑ σ : Equiv.Perm (Fin N), g (x ∘ σ)) = betaEnsembleWeight β N x :=
      by
    by_cases hi : Function.Injective x
    · simp only [g, Set.indicator_apply, sorted_chamber_iff hi, weight_perm, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · simp [g, Set.indicator_apply, weight_perm, weight_tie hβ hi]
  have heach (σ : Equiv.Perm (Fin N)) : (∫⁻ x, g (x ∘ σ)) = ∫⁻ x, g x := by
    have hp : MeasurePreserving (fun x : Fin N → ℝ => x ∘ σ) volume volume := by
      convert volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm using 1
      funext x i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_apply]
    exact hp.lintegral_comp hg
  calc
    _ = ∫⁻ x, ∑ σ : Equiv.Perm (Fin N), g (x ∘ σ) := lintegral_congr fun x => (hpoint x).symm
    _ = ∑ σ : Equiv.Perm (Fin N), ∫⁻ x, g (x ∘ σ) := by
      apply lintegral_finsetSum
      intro σ _
      exact hg.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i))
    _ = _ := by simp [heach, g, lintegral_indicator (chamber_measurable N), nsmul_eq_mul,
      Fintype.card_perm]

private lemma law_restrict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {eigs : Ω → Fin N → ℝ}
    (hlaw : HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N)) P) :
    P.map eigs = (N.factorial : ℝ≥0∞) • (betaEnsemble β hβ N).restrict (strictWeylChamber N) := by
  let z := ENNReal.ofReal (gaussianEigenvalueNormalizer β N)
  let k := (N.factorial : ℝ≥0∞)
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hkt : k ≠ ⊤ := by simp [k]
  have hcoeff : k * (k * z)⁻¹ = z⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hk) (Or.inl hkt), ← mul_assoc, ENNReal.mul_inv_cancel hk hkt,
      one_mul]
  rw [hlaw.map_eq, betaEnsemble, full_mass hβ, law_chamber_mass hN hβ hlaw, Measure.restrict_smul,
    smul_smul]
  change _ = (k * (k * z)⁻¹) • _
  rw [hcoeff, ← Measure.restrict_smul, ← withDensity_smul _ (weight_measurable β N)]
  change volume.withDensity ((strictWeylChamber N).indicator _) = _
  rw [withDensity_indicator (chamber_measurable N), restrict_withDensity (chamber_measurable N)]
  rfl

private lemma law_one_of_diagonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}
    (hβ : 0 < β) {H : Ω → Matrix (Fin 1) (Fin 1) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hd : HasLaw (fun ω => (H ω 0 0).re) (gaussianReal 0 (2 / β.toNNReal)) P) :
    HasLaw (fun ω => increasingEigenvalues (hH ω)) (volume.withDensity (gaussianEigenvalueDensity β
      1)) P := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hv : (2 / β.toNNReal : ℝ≥0) ≠ 0 := by positivity
  have hp : MeasurePreserving e.symm volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm e
  have hmap : HasLaw (⇑e.symm) (volume.withDensity (gaussianEigenvalueDensity β 1))
      (gaussianReal 0 (2 / β.toNNReal)) := by
    refine ⟨e.symm.measurable.aemeasurable, ?_⟩
    rw [gaussianReal_of_var_ne_zero _ hv, MetaMathlibExt.map_withDensity_measurableEquiv, hp.map_eq]
    exact congrArg (Measure.withDensity volume) (funext fun x => (density_one β hβ x).symm)
  have he : (fun ω => increasingEigenvalues (hH ω)) = e.symm ∘ (fun ω => (H ω 0 0).re) := by
    funext ω i
    exact eigenvalue_one (hH ω) i
  rw [he]
  exact hmap.comp hd

open Matrix in
private lemma krylov_zero {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : ∀ i j, j.val + 1 < i.val → T i j = 0) (m : ℕ) (i : Fin (n + 1))
    (hm : m < i.val) : (T ^ m) i 0 = 0 := by
  induction m generalizing i with
  | zero =>
    have hi : i ≠ 0 := by intro h; subst i; simp at hm
    simp [hi]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : m < j.val
    · rw [ih j hj, mul_zero]
    · rw [hT i j (by omega), zero_mul]

open Matrix in
private lemma krylov_diagonal {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : ∀ i j, j.val + 1 < i.val → T i j = 0) (b : ℕ → ℝ)
    (hb : ∀ j : Fin n, T j.succ j.castSucc = b j.val) (i : Fin (n + 1)) :
    (T ^ i.val) i 0 = ∏ j ∈ Finset.range i.val, b j := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    simp only [Fin.val_succ, pow_succ', Matrix.mul_apply, Finset.prod_range_succ]
    simp only [Fin.val_castSucc] at ih
    rw [Finset.sum_eq_single i.castSucc, hb, ih, mul_comm]
    · intro j _ hji
      by_cases hj : i.val < j.val
      · rw [krylov_zero T hT _ _ hj, mul_zero]
      · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        rw [hT i.succ j (by simp only [Fin.val_succ]; omega), zero_mul]
    · simp

private noncomputable def krylov {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => (T ^ j.val) i 0

private lemma krylov_det {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : ∀ i j, j.val + 1 < i.val → T i j = 0) (b : ℕ → ℝ)
    (hb : ∀ j : Fin n, T j.succ j.castSucc = b j.val) :
    (krylov T).det = ∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun i _ => krylov_diagonal T hT b hb i
  · intro i j hij
    exact krylov_zero T hT _ _ hij

open Matrix in
private lemma krylov_spectral {n : ℕ} (T Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ev : Fin (n + 1) → ℝ) (hQ : Q * T = diagonal ev * Q) :
    Q * krylov T = diagonal (fun i => Q i 0) * vandermonde ev := by
  have hw (m : ℕ) : Q * T ^ m = (diagonal ev) ^ m * Q := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc,
        ← pow_succ]
  ext i j
  change (Q * T ^ j.val) i 0 = _
  rw [hw, diagonal_pow, diagonal_mul, diagonal_mul]
  simp [vandermonde, mul_comm]

private lemma jacobi_vandermonde {n : ℕ} (T Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : ∀ i j, j.val + 1 < i.val → T i j = 0) (b : ℕ → ℝ)
    (hb : ∀ j : Fin n, T j.succ j.castSucc = b j.val) (ev : Fin (n + 1) → ℝ)
    (hQ : Q * T = Matrix.diagonal ev * Q) (hd : |Q.det| = 1) :
    |∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j| =
      |∏ i, Q i 0| * |∏ i, ∏ j ∈ Finset.Ioi i, (ev j - ev i)| := by
  have h := congrArg (fun M => |Matrix.det M|) (krylov_spectral T Q ev hQ)
  simpa only [Matrix.det_mul, abs_mul, hd, one_mul, Matrix.det_diagonal, Matrix.det_vandermonde,
    krylov_det T hT b hb] using h

private lemma prefix_product {n : ℕ} (b : ℕ → ℝ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j) =
      ∏ j : Fin (n + 1), (b j.val) ^ (n - j.val) := by
  have hprefix (i : Fin (n + 1)) : (∏ j ∈ Finset.Iio i, b j.val) = ∏ j ∈ Finset.range i.val, b j :=
      by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map]
    rfl
  simp_rw [← hprefix]
  calc
    _ = ∏ j : Fin (n + 1), ∏ _i ∈ Finset.Ioi j, b j.val := Finset.prod_comm' fun i j => by simp
    _ = _ := by simp

open Matrix in
private lemma jacobi_spectral_data {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ht : T.IsHermitian) (hT : ∀ i j, j.val + 1 < i.val → T i j = 0) (b : ℕ → ℝ)
    (hb : ∀ j : Fin n, T j.succ j.castSucc = b j.val) (hbpos : ∀ j < n, 0 < b j) :
    Function.Injective ht.eigenvalues ∧ ∀ i, (ht.eigenvectorUnitary : Matrix (Fin (n + 1))
      (Fin (n + 1)) ℝ) 0 i ≠ 0 := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := ht.eigenvectorUnitary
  have hu : star U * U = 1 := Unitary.coe_star_mul_self ht.eigenvectorUnitary
  have hdet : (star U).det = U.det := by change Uᴴ.det = U.det; simp
  have hunit : |(star U).det| = 1 := by
    have h := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.det_one, hdet] at h
    rw [hdet]
    rcases mul_self_eq_one_iff.mp h with he | he <;> simp [he]
  have hq : star U * T = diagonal ht.eigenvalues * star U := by
    have hdecomp := ht.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hdecomp
    change T = U * diagonal ht.eigenvalues * star U at hdecomp
    calc
      star U * T = star U * (U * diagonal ht.eigenvalues * star U) := congrArg _ hdecomp
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, one_mul]
  have he := jacobi_vandermonde T (star U) hT b hb ht.eigenvalues hq hunit
  have hpos : 0 < ∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      hbpos j (by have := Finset.mem_range.mp hj; omega)
  have hne := (abs_pos.mpr hpos.ne').ne'
  rw [he] at hne
  have hp := (mul_ne_zero_iff.mp hne)
  constructor
  · intro i j hij
    by_contra h
    have aux (k l : Fin (n + 1)) (hkl : k < l) (hval : ht.eigenvalues k = ht.eigenvalues l) :
        (∏ a, ∏ c ∈ Finset.Ioi a, (ht.eigenvalues c - ht.eigenvalues a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hkl)
        (by rw [hval, sub_self]))
    rcases lt_or_gt_of_ne h with hlt | hlt
    · exact hp.2 (by rw [aux _ _ hlt hij, abs_zero])
    · exact hp.2 (by rw [aux _ _ hlt hij.symm, abs_zero])
  · intro i hi
    have h0 : star U i 0 = 0 := by change star (U 0 i) = 0; simpa [U] using hi
    exact hp.1 (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, abs_zero])

private lemma gamma_product_cancel {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (∏ j : Fin N, Real.Gamma (1 + ((j : ℕ) + 1 : ℝ) * β / 2) /
      Real.Gamma (1 + β / 2)) / (N.factorial : ℝ) =
      ∏ j : Fin N, Real.Gamma (((j : ℕ) + 1 : ℝ) * β / 2) / Real.Gamma (β / 2) := by
  have hfact (n : ℕ) : (∏ j : Fin n, ((j : ℝ) + 1)) = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => simp [Fin.prod_univ_castSucc, ih, Nat.factorial_succ, mul_comm]
  have hb : β / 2 ≠ 0 := by positivity
  have hg : Real.Gamma (β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have he (j : Fin N) : Real.Gamma (1 + ((j : ℝ) + 1) * β / 2) / Real.Gamma (1 + β / 2) =
      ((j : ℝ) + 1) * (Real.Gamma (((j : ℝ) + 1) * β / 2) / Real.Gamma (β / 2)) := by
    have hj : ((j : ℝ) + 1) * β / 2 ≠ 0 := by positivity
    rw [add_comm 1 (_ / _), Real.Gamma_add_one hj, add_comm 1 (_ / _), Real.Gamma_add_one hb]
    field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib, hfact, mul_div_cancel_left₀ _ (by positivity)]

private theorem conclusions_of_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (β : ℝ) (hβ : β = 1 ∨ β = 2) (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ ω, (H ω).IsHermitian)
    (hlaw : HasLaw (fun ω => increasingEigenvalues (hH ω))
      (volume.withDensity (gaussianEigenvalueDensity β N)) P) :
    let eigs := fun ω => increasingEigenvalues (hH ω)
    (∀ᵐ ω ∂P, Function.Injective (eigs ω)) ∧
    (∀ᵐ ω ∂P, eigs ω ∈ strictWeylChamber N) ∧
    HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N)) P ∧
    (∀ x ∈ strictWeylChamber N, gaussianEigenvalueDensity β N x =
      ENNReal.ofReal (((∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) ^ β) * Real.exp (-(β * N / 4) * ∑ i, x i ^ 2)) /
          gaussianEigenvalueNormalizer β N)) ∧
    (∀ x ∉ strictWeylChamber N, gaussianEigenvalueDensity β N x = 0) ∧
    0 < gaussianEigenvalueNormalizer β N ∧
    (∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x) =
      ENNReal.ofReal (gaussianEigenvalueNormalizer β N) ∧
    P.map eigs = (N.factorial : ℝ≥0∞) •
      (betaEnsemble β (by rcases hβ with h | h <;> simp [h]) N).restrict
        (strictWeylChamber N) := by
  have hb : 0 < β := by rcases hβ with h | h <;> simp [h]
  have hc := law_ae_chamber hlaw
  exact ⟨hc.mono fun _ hx => StrictMono.injective hx, hc, hlaw,
    fun _ hx => density_inside hN hb hx, fun _ hx => Set.indicator_of_notMem hx _,
    normalizer_pos hN hb, law_chamber_mass hN hb hlaw, law_restrict hN hb hlaw⟩

private theorem conclusions_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (β : ℝ) (hβ : β = 1 ∨ β = 2) (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ ω, (H ω).IsHermitian)
    (hone : N = 1)
    (hensemble :
      (β = 1 ∧ ∃ Z : ℕ → ℕ → Ω → ℝ,
        (∀ ω i j, H ω i j = (wignerMatrixReal Z N ω i j : ℂ)) ∧
        iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} =>
          Z p.1.1 p.1.2) P ∧
        (∀ p : {p : Fin N × Fin N // p.1 ≤ p.2},
          HasLaw (Z p.1.1 p.1.2)
            (gaussianReal 0 (if p.1.1 = p.1.2 then 2 else 1)) P)) ∨
      (β = 2 ∧ iIndepFun (gueCoordinate H) P ∧
        ∀ q, HasLaw (gueCoordinate H q)
          (gaussianReal 0 (match q with
            | .inl _ => 1 / (N : ℝ≥0)
            | .inr _ => 1 / (2 * (N : ℝ≥0)))) P)) :
    let eigs := fun ω => increasingEigenvalues (hH ω)
    (∀ᵐ ω ∂P, Function.Injective (eigs ω)) ∧
    (∀ᵐ ω ∂P, eigs ω ∈ strictWeylChamber N) ∧
    HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N)) P ∧
    (∀ x ∈ strictWeylChamber N, gaussianEigenvalueDensity β N x =
      ENNReal.ofReal (((∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) ^ β) * Real.exp (-(β * N / 4) * ∑ i, x i ^ 2)) /
          gaussianEigenvalueNormalizer β N)) ∧
    (∀ x ∉ strictWeylChamber N, gaussianEigenvalueDensity β N x = 0) ∧
    0 < gaussianEigenvalueNormalizer β N ∧
    (∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x) =
      ENNReal.ofReal (gaussianEigenvalueNormalizer β N) ∧
    P.map eigs = (N.factorial : ℝ≥0∞) •
      (betaEnsemble β (by rcases hβ with h | h <;> simp [h]) N).restrict
        (strictWeylChamber N) := by
  subst N
  apply conclusions_of_law P hN β hβ H hH
  apply law_one_of_diagonal (by rcases hβ with h | h <;> simp [h]) hH
  rcases hensemble with ⟨rfl, Z, hZ, _, hL⟩ | ⟨rfl, _, hL⟩
  · simpa [hZ, wignerMatrixReal] using hL ⟨(0, 0), le_rfl⟩
  · have hd := hL (.inl 0)
    have hc : gueCoordinate H (.inl (0 : Fin 1)) = (fun ω => (H ω 0 0).re) := by
      funext ω
      rfl
    rw [hc] at hd
    simpa using hd

private lemma pow_telescope {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Matrix ι ι ℝ) (r : ℕ) :
    S ^ r - T ^ r = ∑ k ∈ Finset.range r, S ^ k * (S - T) * T ^ (r - 1 - k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = (S ^ r - T ^ r) * T + S ^ r * (S - T) := by rw [pow_succ, pow_succ]; noncomm_ring
      _ = _ := by
        rw [ih, Finset.sum_mul, Finset.sum_range_succ]
        simp only [Nat.add_one_sub_one, Nat.sub_self, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Matrix.mul_assoc _ (T ^ _) T, ← pow_succ]
        have h : r - 1 - k + 1 = r - k := by have := Finset.mem_range.mp hk; omega
        rw [h]

private lemma pow_entry_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T B : Matrix ι ι ℝ) (r : ℕ) (i j : ι) :
    Differentiable ℝ (fun t : ℝ => ((T + t • B) ^ r) i j) := by
  induction r generalizing i j with
  | zero => simp
  | succ r ih =>
    simp only [pow_succ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    intro t
    refine DifferentiableAt.fun_sum fun l _ => ?_
    refine (ih i l t).mul ?_
    fun_prop

private lemma moment_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T B : Matrix ι ι ℝ) (r : ℕ) (i j : ι) :
    HasDerivAt (fun t : ℝ => ((T + t • B) ^ r) i j)
      (∑ k ∈ Finset.range r, (T ^ k * B * T ^ (r - 1 - k)) i j) 0 := by
  let G := fun t : ℝ => ∑ k ∈ Finset.range r, ((T + t • B) ^ k * B * T ^ (r - 1 - k)) i j
  have hfun : (fun t : ℝ => ((T + t • B) ^ r) i j) = fun t => (T ^ r) i j + t * G t := by
    funext t
    have h := congrArg (fun A : Matrix ι ι ℝ => A i j) (pow_telescope (T + t • B) T r)
    simp only [add_sub_cancel_left, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
    rw [← Finset.mul_sum] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hG : Differentiable ℝ G := by
    dsimp [G]
    simp only [Matrix.mul_apply]
    intro t
    refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ?_
    apply DifferentiableAt.mul_const
    exact DifferentiableAt.fun_sum fun m _ => (pow_entry_differentiable T B k i m t).mul_const _
  rw [hfun]
  convert ((hasDerivAt_id (0 : ℝ)).mul (hG 0).hasDerivAt).const_add ((T ^ r) i j) using 1 <;>
    simp [G]

private lemma moment_kernel_early {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ht : T.IsSymm) (hT : ∀ i j, j.val + 1 < i.val → T i j = 0)
    (p q : Fin (n + 1)) (r : ℕ) (hr : r ≤ p.val + q.val + 1) :
    (∑ k ∈ Finset.range r, (T ^ k) 0 p * (T ^ (r - 1 - k)) q 0) =
      if r = p.val + q.val + 1 then (T ^ p.val) p 0 * (T ^ q.val) q 0 else 0 := by
  have hsym (k : ℕ) : (T ^ k) 0 p = (T ^ k) p 0 := (ht.pow k).apply p 0
  simp_rw [hsym]
  split_ifs with he
  · rw [Finset.sum_eq_single p.val]
    · have e : r - 1 - p.val = q.val := by omega
      rw [e]
    · intro k hk hkne
      have := Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · rw [krylov_zero T hT _ _ hlt, zero_mul]
      · rw [krylov_zero T hT _ _ (by omega : r - 1 - k < q.val), mul_zero]
    · simp [he]
  · apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    by_cases hlt : k < p.val
    · rw [krylov_zero T hT _ _ hlt, zero_mul]
    · rw [krylov_zero T hT _ _ (by omega : r - 1 - k < q.val), mul_zero]

private abbrev JP (n : ℕ) := Fin (2 * n + 1)

private def lo {n : ℕ} (j : JP n) : Fin (n + 1) := ⟨j.val / 2, by have := j.isLt; omega⟩
private def hi {n : ℕ} (j : JP n) : Fin (n + 1) := ⟨(j.val + 1) / 2, by have := j.isLt; omega⟩

private noncomputable def jacobi {n : ℕ} (x : JP n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then
    x ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ else 0

private lemma jacobi_symm {n : ℕ} (x : JP n → ℝ) : (jacobi x).IsSymm := by
  ext i j
  simp [jacobi, and_comm, add_comm]

private lemma jacobi_band {n : ℕ} (x : JP n → ℝ) (i j : Fin (n + 1))
    (h : j.val + 1 < i.val) : jacobi x i j = 0 := by simp [jacobi, h.not_ge]

private noncomputable def dir {ι : Type*} [DecidableEq ι] (p q : ι) : Matrix ι ι ℝ :=
  if p = q then Matrix.single p q 1 else Matrix.single p q 1 + Matrix.single q p 1

private lemma jacobi_line {n : ℕ} (x : JP n → ℝ) (j : JP n) (t : ℝ) :
    jacobi (x + t • Pi.single j 1) = jacobi x + t • dir (lo j) (hi j) := by
  classical
  ext u v
  simp only [jacobi, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, dir, Matrix.single, Pi.single_apply]
  split_ifs <;> simp_all only [Fin.ext_iff, lo, hi, mul_one, Matrix.of_apply, mul_ite, mul_zero,
    add_right_inj,
    left_eq_ite_iff, not_and, Matrix.add_apply, add_zero, left_eq_add, ite_eq_right_iff, and_imp,
    mul_eq_zero, zero_add, zero_eq_mul, right_eq_ite_iff]
  all_goals (try split_ifs) <;> (try norm_num at *) <;> (try intros) <;> exfalso <;> omega

private noncomputable def moments {n : ℕ} (x : JP n → ℝ) (r : JP n) : ℝ :=
  ((jacobi x) ^ (r.val + 1)) 0 0

private lemma single_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (p q i j : ι) :
    (A * (Matrix.single p q 1 : Matrix ι ι ℝ) * B) i j = A i p * B q j := by
  classical
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]

private lemma dir_kernel {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ht : T.IsSymm) (hT : ∀ i j, j.val + 1 < i.val → T i j = 0)
    (p q : Fin (n + 1)) (r : ℕ) (hr : r ≤ p.val + q.val + 1) :
    (∑ k ∈ Finset.range r, (T ^ k * dir p q * T ^ (r - 1 - k)) 0 0) =
      if r = p.val + q.val + 1 then
        (if p = q then 1 else 2) * (T ^ p.val) p 0 * (T ^ q.val) q 0 else 0 := by
  classical
  by_cases he : p = q
  · subst q
    simpa [dir, single_sandwich] using moment_kernel_early T ht hT p p r hr
  · simp only [dir, ite_eq_right he, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      single_sandwich,
      Finset.sum_add_distrib, moment_kernel_early T ht hT p q r hr,
      moment_kernel_early T ht hT q p r (by omega)]
    rw [Nat.add_comm q.val p.val]
    split_ifs <;> ring

private lemma moment_jacobian_entry {n : ℕ} (x : JP n → ℝ) (r j : JP n) (hr : r ≤ j) :
    MetaMathlibExt.jacobianMatrix moments x r j = if r = j then
      (if lo j = hi j then 1 else 2) * ((jacobi x) ^ (lo j).val) (lo j) 0 *
        ((jacobi x) ^ (hi j).val) (hi j) 0 else 0 := by
  rw [MetaMathlibExt.jacobianMatrix_apply]
  simp only [moments, jacobi_line]
  rw [(moment_derivative (jacobi x) (dir (lo j) (hi j)) (r.val + 1) 0 0).deriv]
  have hs : (lo j).val + (hi j).val = j.val := by simp only [lo, hi]; omega
  have hle : r.val + 1 ≤ (lo j).val + (hi j).val + 1 := by
    rw [hs]
    exact Nat.add_le_add_right hr 1
  rw [dir_kernel _ (jacobi_symm x) (jacobi_band x) _ _ _ hle, hs]
  simp [Fin.ext_iff]

private lemma moment_jacobian_det {n : ℕ} (x : JP n → ℝ) :
    (MetaMathlibExt.jacobianMatrix moments x).det = ∏ j : JP n,
      (if lo j = hi j then 1 else 2) * ((jacobi x) ^ (lo j).val) (lo j) 0 *
        ((jacobi x) ^ (hi j).val) (hi j) 0 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_congr rfl
    intro j _
    simp [moment_jacobian_entry x j j le_rfl]
  · intro i j hij
    change MetaMathlibExt.jacobianMatrix moments x j i = 0
    change j < i at hij
    rw [moment_jacobian_entry x j i hij.le, ite_eq_right hij.ne]

section RankOne
open Matrix
variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]

/- A unitary differing from the identity by a matrix of rank at most one, taking `x` to `y`
of the same norm. For real vectors this is the usual reflection. Over the complex numbers its
coefficient need not be real. -/
private noncomputable def align (x y : ι → K) : Matrix ι ι K :=
  1 - (star (x - y) ⬝ᵥ x)⁻¹ • vecMulVec (x - y) (star (x - y))

private lemma align_property (x y : ι → K) (hxy : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    (align x y)ᴴ * align x y = 1 ∧ align x y *ᵥ x = y := by
  classical
  let w := x - y
  let d := star w ⬝ᵥ x
  let A := vecMulVec w (star w)
  have hstar (a b : ι → K) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
    simp [dotProduct, mul_comm]
  have hd : d + star d = star w ⬝ᵥ w := by
    simp only [d, hstar, w, star_sub, sub_dotProduct, dotProduct_sub, hxy]
    ring
  by_cases hz : w = 0
  · have e := sub_eq_zero.mp hz
    subst y
    simp [align]
  have hd0 : d ≠ 0 := by
    intro he
    rw [he, star_zero, zero_add, dotProduct_comm] at hd
    have h : inner K (WithLp.toLp 2 w) (WithLp.toLp 2 w) = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp] using hd.symm
    exact hz ((WithLp.toLp_eq_zero 2).mp (inner_self_eq_zero.mp h))
  have hds : star d ≠ 0 := by simpa using hd0
  have ha : Aᴴ = A := by ext i j; simp [A, conjTranspose_apply, vecMulVec_apply, mul_comm]
  have ha2 : A * A = (d + star d) • A := by
    rw [hd]
    change vecMulVec w (star w) * vecMulVec w (star w) = _
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp [A, vecMulVec_apply, mul_comm, mul_assoc]
  change (1 - d⁻¹ • A)ᴴ * (1 - d⁻¹ • A) = 1 ∧ (1 - d⁻¹ • A) *ᵥ x = y
  constructor
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, ha, sub_mul, one_mul, mul_sub,
      mul_one, smul_mul_smul_comm, ha2, smul_smul]
    have hcancel : star d⁻¹ * d⁻¹ * (d + star d) = star d⁻¹ + d⁻¹ := by
      rw [star_inv₀]
      field_simp
    rw [hcancel, add_smul]
    abel
  · rw [sub_mulVec, one_mulVec, smul_mulVec]
    change x - d⁻¹ • (vecMulVec w (star w) *ᵥ x) = y
    rw [vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    change x - (d⁻¹ * d) • w = y
    simp [hd0, w]

private lemma align_measurable [MeasurableSpace K] [BorelSpace K] :
    Measurable (fun z : (ι → K) × (ι → K) => align z.1 z.2) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [align, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Pi.star_apply, Pi.sub_apply, dotProduct]
  fun_prop

private noncomputable def radialTarget (i : ι) (x : ι → K) : ι → K :=
  Pi.single i (‖WithLp.toLp 2 x‖ : K)

private lemma radialTarget_length (i : ι) (x : ι → K) :
    star x ⬝ᵥ x = star (radialTarget i x) ⬝ᵥ radialTarget i x := by
  have hn (z : ι → K) : star z ⬝ᵥ z = (‖WithLp.toLp 2 z‖ ^ 2 : ℝ) := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := K) (WithLp.toLp 2 z),
      EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  rw [hn, hn]
  simp [radialTarget, PiLp.toLp_single, PiLp.norm_single]

private lemma radialTarget_measurable [MeasurableSpace K] [BorelSpace K] (i : ι) :
    Measurable (radialTarget (K := K) i) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [radialTarget, Pi.single_eq_same]
    fun_prop
  · simp [radialTarget, Pi.single_eq_of_ne h]

end RankOne

private lemma spectral_weight_integral (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ x in {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1},
      ENNReal.ofReal (∏ i : Fin (n + 1), (simplexCompletion x i) ^ (β / 2 - 1)) =
        ENNReal.ofReal ((Real.Gamma (β / 2)) ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * (β / 2))) := by
  have h := lintegral_dirichletDensity (n := n) (α := fun _ => β / 2) (fun _ => by positivity)
  rw [← lintegral_indicator (measurableSet_cornerSimplex n)]
  convert h using 1
  · apply lintegral_congr
    intro x
    simp [Set.indicator_apply, dirichletDensity, Fin.prod_univ_castSucc, simplexCompletion]
  · simp [multiBeta, nsmul_eq_mul]

section Confluence
open Polynomial

private noncomputable def newtonPair (a : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => newtonPair a k * (X - C (a (k / 2)))

private lemma newtonPair_monic (a : ℕ → ℝ) (k : ℕ) : (newtonPair a k).Monic := by
  induction k with
  | zero => exact monic_one
  | succ k ih => exact ih.mul (monic_X_sub_C _)

private lemma newtonPair_degree (a : ℕ → ℝ) (k : ℕ) : (newtonPair a k).natDegree = k := by
  induction k with
  | zero => simp [newtonPair]
  | succ k ih => rw [newtonPair, natDegree_mul (newtonPair_monic a k).ne_zero
      (monic_X_sub_C _).ne_zero, ih, natDegree_X_sub_C]

private lemma newtonPair_eval_zero (a : ℕ → ℝ) (i k : ℕ) (h : 2 * i < k) :
    (newtonPair a k).eval (a i) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [newtonPair, eval_mul]
    by_cases he : 2 * i = k
    · subst k; simp
    · rw [ih (by omega), zero_mul]

private lemma newtonPair_deriv_zero (a : ℕ → ℝ) (i k : ℕ) (h : 2 * i + 1 < k) :
    (newtonPair a k).derivative.eval (a i) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [newtonPair, derivative_mul, eval_add, eval_mul, newtonPair_eval_zero a i k
      (by omega),
      zero_mul, add_zero, eval_sub, eval_X, eval_C]
    by_cases he : 2 * i + 1 = k
    · rw [show k / 2 = i by omega, sub_self, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma newtonPair_even (a : ℕ → ℝ) (i : ℕ) (z : ℝ) :
    (newtonPair a (2 * i)).eval z = ∏ l ∈ Finset.range i, (z - a l) ^ 2 := by
  induction i with
  | zero => simp [newtonPair]
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, newtonPair, eval_mul, newtonPair, eval_mul,
      ih, Finset.prod_range_succ, show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
    simp [sq, mul_assoc]

private noncomputable def jet (a : ℕ → ℝ) (j : ℕ) (P : ℝ[X]) :=
  if j % 2 = 0 then P.eval (a (j / 2)) else P.derivative.eval (a (j / 2))

private lemma jet_zero (a : ℕ → ℝ) {i k : ℕ} (h : i < k) : jet a i (newtonPair a k) = 0 := by
  unfold jet
  split_ifs with he
  · exact newtonPair_eval_zero a _ _ (by omega)
  · exact newtonPair_deriv_zero a _ _ (by omega)

private lemma jet_diag (a : ℕ → ℝ) (i : ℕ) : jet a i (newtonPair a i) =
    ∏ l ∈ Finset.range (i / 2), (a (i / 2) - a l) ^ 2 := by
  unfold jet
  split_ifs with he
  · set j := i / 2
    rw [show i = 2 * j by dsimp [j]; omega, newtonPair_even]
  · set j := i / 2
    have hij : i = 2 * j + 1 := by dsimp [j]; omega
    rw [hij, newtonPair]
    simp [derivative_mul, newtonPair_even, show 2 * j / 2 = j by omega]

private lemma jet_expand (a : ℕ → ℝ) (P : ℝ[X]) (i m : ℕ) (hm : P.natDegree < m) :
    (∑ l : Fin m, jet a i (X ^ l.val) * P.coeff l.val) = jet a i P := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => jet a i (X ^ l) * P.coeff l) m]
  have he := P.as_sum_range' m hm
  conv_rhs => rw [he]
  unfold jet
  split_ifs
  · simp [eval_finsetSum, eval_monomial, mul_comm]
  · simp only [← C_mul_X_pow_eq_monomial, derivative_sum, derivative_C_mul,
      eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private noncomputable def confluentMatrix (a : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => jet a i (X ^ j.val)

private lemma confluent_det (a : ℕ → ℝ) (m : ℕ) :
    (confluentMatrix a m).det = ∏ i : Fin m, ∏ l ∈ Finset.range (i.val / 2),
      (a (i.val / 2) - a l) ^ 2 := by
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun l j => (newtonPair a j).coeff l
  have hC : C.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      change (newtonPair a i).coeff i = 1
      simpa only [newtonPair_degree] using (newtonPair_monic a i.val).coeff_natDegree
    · intro i j hij
      apply coeff_eq_zero_of_natDegree_lt
      rwa [newtonPair_degree]
  have hmul (i j : Fin m) : (confluentMatrix a m * C) i j = jet a i (newtonPair a j) :=
    jet_expand a _ _ _ (by rw [newtonPair_degree]; exact j.isLt)
  rw [← mul_one (confluentMatrix a m).det, ← hC, ← Matrix.det_mul, ← Matrix.det_transpose,
    Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun i _ => (hmul i i).trans (jet_diag a i)
  · intro i j hij
    exact (hmul j i).trans (jet_zero a hij)

end Confluence

private noncomputable def pairFactor (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j / 2 = (j + 1) / 2 then 1 else 2) * p (j / 2) * p ((j + 1) / 2)

private lemma pair_product (p : ℕ → ℝ) (hp : p 0 = 1) (n : ℕ) :
    (∏ j ∈ Finset.range (2 * n + 1), pairFactor p j) * p n =
      2 ^ n * (∏ k ∈ Finset.range (n + 1), p k) ^ 4 := by
  induction n with
  | zero => simp [pairFactor, hp]
  | succ n ih =>
    let m := 2 * n + 1
    have ho : pairFactor p m = 2 * p n * p (n + 1) := by
      simp [pairFactor, m, show (2 * n + 1) / 2 = n by omega,
        show (2 * n + 1 + 1) / 2 = n + 1 by omega]
    have he : pairFactor p (m + 1) = p (n + 1) * p (n + 1) := by
      simp [pairFactor, m, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
        show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega]
    rw [show 2 * (n + 1) + 1 = m + 1 + 1 by dsimp [m]; omega, Finset.prod_range_succ,
      Finset.prod_range_succ (f := pairFactor p), he, ho, Finset.prod_range_succ (f := p),
        pow_succ 2]
    change (∏ j ∈ Finset.range m, pairFactor p j) * p n = _ at ih
    linear_combination 2 * (p (n + 1)) ^ 4 * ih

private lemma moment_det_product {n : ℕ} (x : JP n → ℝ) (b : ℕ → ℝ)
    (hb : ∀ j : Fin n, jacobi x j.succ j.castSucc = b j.val) :
    (MetaMathlibExt.jacobianMatrix moments x).det * (∏ j ∈ Finset.range n, b j) =
      2 ^ n * (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j) ^ 4 := by
  let p := fun k => ∏ j ∈ Finset.range k, b j
  rw [moment_jacobian_det]
  simp_rw [krylov_diagonal (jacobi x) (jacobi_band x) b hb]
  simp only [Fin.ext_iff, lo, hi]
  change (∏ j : JP n, pairFactor p j.val) * p n = 2 ^ n * (∏ i : Fin (n + 1), p i.val) ^ 4
  rw [Fin.prod_univ_eq_prod_range (pairFactor p), Fin.prod_univ_eq_prod_range p]
  exact pair_product p (by simp [p]) n

private lemma confluent_vandermonde (a : ℕ → ℝ) (n : ℕ) :
    (confluentMatrix a (2 * n)).det =
      (∏ i ∈ Finset.range n, ∏ l ∈ Finset.range i, (a i - a l)) ^ 4 := by
  rw [confluent_det, Fin.prod_univ_eq_prod_range
    (fun i => ∏ l ∈ Finset.range (i / 2), (a (i / 2) - a l) ^ 2)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ _ (2 * n), ih, Finset.prod_range_succ _ n]
    simp only [show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega]
    simp only [Finset.prod_pow]
    ring

private noncomputable def chiDensity (a r : ℝ) : ℝ → ℝ≥0∞ :=
  (Set.Ioi 0).indicator (fun b => ENNReal.ofReal
    (2 / Real.Gamma a * r ^ a * b ^ (2 * a - 1) * Real.exp (-(r * b ^ 2))))

private lemma gamma_map_sqrt (a r : ℝ) :
    (gammaMeasure a r).map Real.sqrt = volume.withDensity (chiDensity a r) := by
  ext s hs
  have hset : MeasurableSet (s ∩ Set.Ici (0 : ℝ)) := hs.inter measurableSet_Ici
  have hm := Real.continuous_sqrt.measurable
  have he : (fun b : ℝ => b ^ 2) '' (s ∩ Set.Ici 0) = (Real.sqrt ⁻¹' s) ∩ Set.Ici 0 := by
    ext t
    constructor
    · rintro ⟨b, ⟨hb, hb0⟩, rfl⟩
      exact ⟨by simpa [Real.sqrt_sq hb0] using hb, sq_nonneg _⟩
    · rintro ⟨ht, ht0⟩
      exact ⟨Real.sqrt t, ⟨ht, Real.sqrt_nonneg _⟩, Real.sq_sqrt ht0⟩
  have hd (b : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * b) b := by
    simpa using hasDerivAt_pow 2 b
  have hi : Set.InjOn (fun b : ℝ => b ^ 2) (s ∩ Set.Ici 0) :=
    fun _ hx _ hy h => (sq_eq_sq₀ hx.2 hy.2).mp h
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul hset
    (fun b _ => (hd b).hasDerivWithinAt) hi (gammaPDF a r)
  rw [he] at hc
  have hrst : (gammaMeasure a r).restrict (Set.Ici 0) = gammaMeasure a r :=
    Measure.restrict_eq_self_of_ae_mem (ae_nonneg_gammaMeasure a r)
  rw [Measure.map_apply hm hs, ← hrst, Measure.restrict_apply (hm hs), gammaMeasure,
    withDensity_apply _ ((hm hs).inter measurableSet_Ici), hc]
  have heq : chiDensity a r = (Set.Ici 0).indicator (fun b : ℝ =>
      ENNReal.ofReal |2 * b| * gammaPDF a r (b ^ 2)) := by
    funext b
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [chiDensity, hb.not_gt, hb.not_ge]
    · simp [chiDensity]
    · rw [chiDensity, Set.indicator_of_mem hb, Set.indicator_of_mem hb.le, abs_of_pos
        (by positivity),
        gammaPDF_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (b ^ 2 : ℝ) = b ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hb.le]
      have he : b ^ (2 * a - 1) = b * b ^ (2 * (a - 1)) := by
        rw [show 2 * a - 1 = 1 + 2 * (a - 1) by ring, Real.rpow_add hb, Real.rpow_one]
      rw [he]
      ring
  rw [heq, withDensity_indicator measurableSet_Ici, withDensity_apply _ hs,
    Measure.restrict_restrict hs]

private lemma radius_law {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Nonempty ι] (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) {c : ℝ} (hc : 0 < c) :
    HasLaw (fun ω => Real.sqrt (c * ∑ i, Z i ω ^ 2))
      (volume.withDensity (chiDensity ((Fintype.card ι : ℝ) / 2) ((1 / 2) / c))) P := by
  have hp := hi.hasLaw_pi hZ
  have hsum : HasLaw (fun z : ι → ℝ => ∑ i, z i ^ 2) (chiSquareMeasure (Fintype.card ι))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) :=
    ⟨(show Measurable (fun z : ι → ℝ => ∑ i, z i ^ 2) by fun_prop).aemeasurable,
      by simpa using (pi_gaussianReal_map_sum_sq (ι := ι) Finset.univ_nonempty)⟩
  have hscale : HasLaw (fun x : ℝ => c * x)
      (gammaMeasure ((Fintype.card ι : ℝ) / 2) ((1 / 2) / c)) (chiSquareMeasure (Fintype.card ι)) :=
    ⟨by fun_prop, gammaMeasure_map_const_mul (by positivity) (by norm_num) hc⟩
  have hsqrt : HasLaw Real.sqrt (volume.withDensity (chiDensity ((Fintype.card ι : ℝ) / 2)
      ((1 / 2) / c))) (gammaMeasure ((Fintype.card ι : ℝ) / 2) ((1 / 2) / c)) :=
    ⟨Real.continuous_sqrt.measurable.aemeasurable, gamma_map_sqrt _ _⟩
  exact hsqrt.comp (hscale.comp (hsum.comp hp))

section SpectralJacobian
open Matrix

/- Eliminate the mass coordinate (zeroth moment) before differentiating in the
independent node weights. The pivot is exactly one. -/
private lemma det_delete_mass {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ha : A 0 0 = 1) : (of (fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ)).det =
      A.det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := of fun i j =>
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j - if i ≠ 0 ∧ j = 0 then A i 0 else 0
  have hl : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp [L]
    · intro i j hij
      change j < i at hij
      have hi : i ≠ 0 := (Fin.zero_le j).trans_lt hij |>.ne'
      simp [L, hi, Matrix.one_apply, hij.ne]
  have hrow (i j : Fin (m + 1)) : (L * A) i j = A i j - if i ≠ 0 then A i 0 * A 0 j else 0 := by
    classical
    rw [Matrix.mul_apply]
    simp only [L, of_apply, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ k, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i k * A k j) = A i j := by
      change ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * A) i j = _
      rw [Matrix.one_mul]
    rw [h1]
    by_cases hi : i = 0 <;> simp [hi, ite_mul]
  have hminor : (L * A).submatrix Fin.succ Fin.succ =
      of (fun i j : Fin m => A i.succ j.succ - A i.succ 0 * A 0 j.succ) := by
    ext i j
    simp [hrow]
  rw [← hminor, ← one_mul A.det, ← hl, ← Matrix.det_mul,
    Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp [hrow, ha]
  · intro i _ hi
    simp [hrow, hi, ha]
  · simp

private noncomputable def spectralRows (a q : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => if (i.val + 1) % 2 = 0 then
    a ((i.val + 1) / 2) ^ (j.val + 1) - a 0 ^ (j.val + 1)
  else q ((i.val + 1) / 2) * ((j.val : ℝ) + 1) * a ((i.val + 1) / 2) ^ j.val

private lemma det_spectral_rows (a q : ℕ → ℝ) (n : ℕ) :
    (spectralRows a q (2 * n + 1)).det =
      (∏ i : JP n, if (i.val + 1) % 2 = 0 then 1 else q ((i.val + 1) / 2)) *
        (∏ i ∈ Finset.range (n + 1), ∏ l ∈ Finset.range i, (a i - a l)) ^ 4 := by
  let A := confluentMatrix a (2 * n + 1 + 1)
  let w (i : JP n) : ℝ := if (i.val + 1) % 2 = 0 then 1 else q ((i.val + 1) / 2)
  have ha : A 0 0 = 1 := by simp [A, confluentMatrix, jet]
  have h := det_delete_mass A ha
  have he : spectralRows a q (2 * n + 1) = diagonal w * of (fun i j : JP n =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ) := by
    ext i j
    rw [diagonal_mul]
    simp only [spectralRows, A, w, confluentMatrix, of_apply, jet, Fin.val_succ, Fin.val_zero,
      Nat.zero_mod, Nat.zero_div, ite_true, pow_zero, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.derivative_X_pow]
    split_ifs <;> simp [mul_assoc]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, h]
  congr 1
  change (confluentMatrix a (2 * n + 1 + 1)).det = _
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, confluent_vandermonde]

end SpectralJacobian

private def nodeKey {n : ℕ} (i : Fin (n + 1)) : JP n := ⟨2 * i.val, by have := i.isLt; omega⟩
private def massKey {n : ℕ} (i : Fin n) : JP n := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/- Local free coordinates about the nodes `a` and masses `q`: moving a free mass adds
that increment to its atom and subtracts it from atom zero. -/
private noncomputable def spectralChart {n : ℕ} (a q : ℕ → ℝ) (v : JP n → ℝ) (r : JP n) : ℝ :=
  (∑ i : Fin (n + 1), q i * (a i + v (nodeKey i)) ^ (r.val + 1)) +
  ∑ i : Fin n, v (massKey i) * ((a i.succ + v (nodeKey i.succ)) ^ (r.val + 1) -
    (a 0 + v (nodeKey 0)) ^ (r.val + 1))

private lemma spectralChart_direction {n : ℕ} (a q : ℕ → ℝ) (d : JP n → ℝ) (r : JP n) :
    HasDerivAt (fun t : ℝ => spectralChart a q (t • d) r)
      ((∑ i : Fin (n + 1), (q i * ((r.val : ℝ) + 1) * a i ^ r.val) * d (nodeKey i)) +
        ∑ i : Fin n, d (massKey i) * (a i.succ ^ (r.val + 1) - a 0 ^ (r.val + 1))) 0 := by
  have hA (i : Fin (n + 1)) : HasDerivAt (fun t : ℝ => (a i + t * d (nodeKey i)) ^ (r.val + 1))
      (((r.val : ℝ) + 1) * a i ^ r.val * d (nodeKey i)) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (d (nodeKey i))).const_add (a i)).fun_pow
      (r.val + 1))
  unfold spectralChart
  refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ => ?_) (HasDerivAt.fun_sum fun i _ => ?_)
  · simpa [mul_assoc] using (hA i).const_mul (q i)
  · simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d (massKey i))).fun_mul ((hA i.succ).fun_sub
      (hA 0)))

private lemma sum_single_key {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (k : ι → κ) (hk : Function.Injective k) (f : ι → ℝ) (i : ι) :
    (∑ l, f l * (Pi.single (k i) 1 : κ → ℝ) (k l)) = f i := by
  classical
  simp [Pi.single_apply, hk.eq_iff, mul_ite]

open Matrix in
private lemma spectralChart_jacobian {n : ℕ} (a q : ℕ → ℝ) :
    (MetaMathlibExt.jacobianMatrix (spectralChart (n := n) a q) 0)ᵀ = spectralRows a q (2 * n +
      1) := by
  classical
  have hninj : Function.Injective (@nodeKey n) := fun i j h => Fin.ext (by
    have e := congrArg Fin.val h; simp only [nodeKey] at e; omega)
  have hminj : Function.Injective (@massKey n) := fun i j h => Fin.ext (by
    have e := congrArg Fin.val h; simp only [massKey] at e; omega)
  have hne (i : Fin (n + 1)) (j : Fin n) : nodeKey i ≠ massKey j := fun h => by
    have e := congrArg Fin.val h; simp only [nodeKey, massKey] at e; omega
  ext j r
  rw [Matrix.transpose_apply, MetaMathlibExt.jacobianMatrix_apply]
  simp only [zero_add, (spectralChart_direction a q (Pi.single j 1) r).deriv]
  by_cases he : j.val % 2 = 0
  · let k : Fin (n + 1) := ⟨j.val / 2, by have := j.isLt; omega⟩
    have ej : j = nodeKey k := Fin.ext (by dsimp [nodeKey, k]; omega)
    rw [ej, sum_single_key _ hninj]
    have ho (i : Fin n) : (Pi.single (nodeKey k) 1 : JP n → ℝ) (massKey i) = 0 :=
      Pi.single_eq_of_ne (hne k i).symm _
    simp only [ho, zero_mul, Finset.sum_const_zero, add_zero]
    simp [spectralRows, nodeKey, show (2 * k.val + 1) % 2 = 1 by omega,
      show (2 * k.val + 1) / 2 = k.val by omega]
  · let k : Fin n := ⟨j.val / 2, by have := j.isLt; omega⟩
    have ej : j = massKey k := Fin.ext (by dsimp [massKey, k]; omega)
    rw [ej]
    have ho (i : Fin (n + 1)) : (Pi.single (massKey k) 1 : JP n → ℝ) (nodeKey i) = 0 :=
      Pi.single_eq_of_ne (hne i k) _
    simp only [ho, mul_zero, Finset.sum_const_zero, zero_add]
    simp_rw [mul_comm ((Pi.single (massKey k) 1 : JP n → ℝ) _)]
    rw [sum_single_key _ hminj]
    simp [spectralRows, massKey, show (2 * k.val + 1 + 1) % 2 = 0 by omega,
      show (2 * k.val + 1 + 1) / 2 = k.val + 1 by omega]

private lemma pair_mass_prod (q : ℕ → ℝ) (n : ℕ) :
    (∏ i : JP n, if (i.val + 1) % 2 = 0 then 1 else q ((i.val + 1) / 2)) =
      ∏ i ∈ Finset.range (n + 1), q i := by
  let f := fun i : ℕ => if (i + 1) % 2 = 0 then 1 else q ((i + 1) / 2)
  change (∏ i : JP n, f i.val) = _
  rw [Fin.prod_univ_eq_prod_range f]
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ f, ih, Finset.prod_range_succ q (n + 1)]
    simp [f, show (2 * n + 1 + 1 + 1) % 2 = 1 by omega,
      show (2 * n + 1 + 1) % 2 = 0 by omega, show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega]

private lemma spectral_det_product (a q : ℕ → ℝ) (n : ℕ) :
    (MetaMathlibExt.jacobianMatrix (spectralChart (n := n) a q) 0).det =
      (∏ i ∈ Finset.range (n + 1), q i) *
      (∏ i ∈ Finset.range (n + 1), ∏ l ∈ Finset.range i, (a i - a l)) ^ 4 := by
  rw [← Matrix.det_transpose, spectralChart_jacobian, det_spectral_rows, pair_mass_prod]

private lemma vand_order (a : ℕ → ℝ) (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) =
      ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (a j - a i) := by
  have h (j : Fin n) : (∏ i ∈ Finset.Iio j, (a j - a i)) = ∏ i ∈ Finset.range j, (a j - a i) := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map]
    rfl
  rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ Finset.range j, (a j - a i)),
    ← Finset.prod_congr rfl (fun j _ => h j)]
  exact Finset.prod_comm' fun i j => by simp

private theorem jacobian_ratio_identity {n : ℕ} (a q b : ℕ → ℝ) (x : JP n → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : |U.det| = 1)
    (he : U * jacobi x = Matrix.diagonal (fun i : Fin (n + 1) => a i) * U)
    (hb : ∀ j : Fin n, jacobi x j.succ j.castSucc = b j.val) (hq : ∀ i : Fin (n + 1), q i =
      U i 0 ^ 2) :
    (MetaMathlibExt.jacobianMatrix (spectralChart (n := n) a q) 0).det *
      (2 ^ n * ∏ i ∈ Finset.range (n + 1), q i) =
    (MetaMathlibExt.jacobianMatrix moments x).det * ∏ j ∈ Finset.range n, b j := by
  have h := jacobi_vandermonde (jacobi x) U (jacobi_band x) b hb _ he hU
  rw [vand_order] at h
  have hq' : (∏ i ∈ Finset.range (n + 1), q i) = (∏ i, U i 0) ^ 2 := by
    rw [← Fin.prod_univ_eq_prod_range q]
    simp_rw [hq]
    rw [Finset.prod_pow]
  rw [spectral_det_product, moment_det_product _ _ hb, hq']
  have h4 := congrArg (fun t : ℝ => (t ^ 2) ^ 2) h
  simp only [mul_pow, sq_abs] at h4
  linear_combination (norm := ring_nf) -(2 : ℝ) ^ n * h4

private lemma jacobi_contDiff_entry {n : ℕ} (i j : Fin (n + 1)) :
    ContDiff ℝ 1 (fun x : JP n → ℝ => jacobi x i j) := by
  simp only [jacobi, Matrix.of_apply]
  split_ifs <;> fun_prop

private lemma jacobi_pow_contDiff {n : ℕ} (k : ℕ) (i j : Fin (n + 1)) :
    ContDiff ℝ 1 (fun x : JP n → ℝ => (jacobi x ^ k) i j) := by
  induction k generalizing i j with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    have hsum (s : Finset (Fin (n + 1))) : ContDiff ℝ 1 (fun x : JP n → ℝ =>
        ∑ l ∈ s, (jacobi x ^ k) i l * jacobi x l j) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact contDiff_const
      | insert l s hl ihs =>
        simp only [Finset.sum_insert hl]
        exact ((ih i l).mul (jacobi_contDiff_entry l j)).add ihs
    exact hsum Finset.univ

private lemma moments_contDiff (n : ℕ) : ContDiff ℝ 1 (@moments n) :=
  contDiff_pi.mpr fun r => jacobi_pow_contDiff (r.val + 1) 0 0

open Matrix in
private lemma spectral_moments_at_origin {n : ℕ} (a q : ℕ → ℝ) (x : JP n → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : Uᵀ * U = 1)
    (he : U * jacobi x = diagonal (fun i : Fin (n + 1) => a i) * U)
    (hq : ∀ i : Fin (n + 1), q i = U i 0 ^ 2) : spectralChart a q 0 = moments x := by
  let D := diagonal (fun i : Fin (n + 1) => a i)
  have hw (r : ℕ) : U * jacobi x ^ r = D ^ r * U := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, he, ← Matrix.mul_assoc,
        pow_succ]
  have hp (r : ℕ) : jacobi x ^ r = Uᵀ * (D ^ r * U) := by rw [← hw, ← Matrix.mul_assoc, hU, one_mul]
  funext r
  change spectralChart a q 0 r = (jacobi x ^ (r.val + 1)) 0 0
  rw [hp, Matrix.mul_apply]
  simp only [spectralChart, Pi.zero_apply, add_zero, Finset.sum_const_zero, zero_mul, D,
    diagonal_pow,
    diagonal_mul, transpose_apply, Pi.pow_apply, hq]
  apply Finset.sum_congr rfl
  intro i _
  ring

open Topology in
private theorem moment_local_coordinates {n : ℕ} (x : JP n → ℝ) (b : ℕ → ℝ)
    (hb : ∀ j : Fin n, jacobi x j.succ j.castSucc = b j.val) (hbpos : ∀ j < n, 0 < b j) :
    ∃ e : OpenPartialHomeomorph (JP n → ℝ) (JP n → ℝ), ⇑e = moments ∧ x ∈ e.source ∧
      ContDiffAt ℝ 1 e.symm (moments x) := by
  let J := MetaMathlibExt.jacobianMatrix moments x
  have hprod : 0 < ∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      hbpos _ (by have := Finset.mem_range.mp hj; omega)
  have hn : J.det ≠ 0 := by
    intro he
    have h := moment_det_product x b hb
    change J.det * _ = _ at h
    rw [he, zero_mul] at h
    exact (ne_of_lt (by positivity : 0 < (2 : ℝ) ^ n * (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val,
      b j) ^ 4)) h
  have hu := (Matrix.isUnit_iff_isUnit_det J).2 hn.isUnit
  have hf := (moments_contDiff n).differentiable (by norm_num) x
  let F := fderiv ℝ moments x
  have hF (v) : J.mulVec v = F v := MetaMathlibExt.jacobianMatrix_mulVec_eq_fderiv moments x hf v
  have hbij : Function.Bijective (⇑F) := by
    rw [← funext hF]
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  let L := (LinearEquiv.ofBijective F.toLinearMap hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt moments (L : (JP n → ℝ) →L[ℝ] (JP n → ℝ)) x := hf.hasFDerivAt
  have hs := (moments_contDiff n).contDiffAt.hasStrictFDerivAt hL (by norm_num)
  let e := hs.toOpenPartialHomeomorph moments
  have hx : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e, rfl, hx, ?_⟩
  change ContDiffAt ℝ 1 e.symm (e x)
  apply e.contDiffAt_symm (e.map_source hx) (f₀' := L)
  · rw [e.left_inv hx]; exact hL
  · exact (moments_contDiff n).contDiffAt

section InverseSpectral
open Matrix MathlibExt.LinearAlgebra.Matrix.QR

private noncomputable def weightedV {n : ℕ} (l q : Fin (n + 1) → ℝ) :=
  diagonal (fun i => Real.sqrt (q i)) * vandermonde l

private lemma weightedV_apply {n : ℕ} (l q : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    weightedV l q i j = Real.sqrt (q i) * l i ^ j.val := by
  simp [weightedV, diagonal_mul, vandermonde]

private lemma weightedV_indep {n : ℕ} (l q : Fin (n + 1) → ℝ) (hl : StrictMono l)
    (hq : ∀ i, 0 < q i) : LinearIndependent ℝ (weightedV l q)ᵀ := by
  have hd : (weightedV l q).det ≠ 0 := by
    rw [weightedV, det_mul, det_diagonal, det_vandermonde]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hq i)).ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        (sub_pos.mpr (hl (Finset.mem_Ioi.mp hj))).ne')
  exact Matrix.linearIndependent_cols_of_det_ne_zero hd

/- The shifted columns of the weighted Vandermonde matrix are obtained by
multiplication by the diagonal node matrix. In QR coordinates, `T R` thus
agrees with the left shift of `R` on all but the last column. -/
private lemma inverse_jacobi_matrix {n : ℕ} (l q : Fin (n + 1) → ℝ) (hl : StrictMono l)
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) :
    ∃ T U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Uᵀ * U = 1 ∧
      U * T = diagonal l * U ∧ (∀ i, U i 0 = Real.sqrt (q i)) ∧ T.IsSymm ∧
      (∀ i j, j.val + 1 < i.val → T i j = 0) ∧ ∀ j : Fin n, 0 < T j.succ j.castSucc := by
  classical
  let V := weightedV l q
  obtain ⟨U, R, hU, hR, hpos, hV⟩ := exists_qr V (weightedV_indep l q hl hq)
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let D := diagonal l
  let T := Uᵀ * D * U
  have huT : U * T = D * U := by
    dsimp only [T]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', one_mul]
  have hts : T.IsSymm := by simp [T, D, IsSymm, Matrix.mul_assoc]
  have hR' : Uᵀ * V = R := by rw [hV, ← Matrix.mul_assoc, hU, one_mul]
  have hshift (i : Fin (n + 1)) (j : Fin n) : (T * R) i j.castSucc = R i j.succ := by
    have e : T * R = Uᵀ * (D * V) := by
      dsimp only [T]; rw [Matrix.mul_assoc, ← hV, Matrix.mul_assoc]
    rw [e, ← hR', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [D, diagonal_mul, V, weightedV_apply, pow_succ, mul_left_comm, mul_comm, mul_assoc]
  have hstep (j : Fin n) :
      (∀ i : Fin (n + 1), j.val + 1 < i.val → T i j.castSucc = 0) ∧
      T j.succ j.castSucc * R j.castSucc j.castSucc = R j.succ j.succ := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hsingle (i : Fin (n + 1)) (hi : j.val < i.val) :
          T i j.castSucc * R j.castSucc j.castSucc = R i j.succ := by
        rw [← hshift, Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
        · intro t _ ht
          rcases lt_or_gt_of_ne ht with h | h
          · let t' : Fin n := ⟨t.val, by have := j.isLt; change t.val < j.val at h; omega⟩
            have hit := (ih t' h).1 i (by dsimp [t']; change t.val < j.val at h; omega)
            change T i t = 0 at hit
            rw [hit, zero_mul]
          · exact mul_eq_zero_of_right _ (hR (i := t) (j := j.castSucc) h)
        · simp
      exact ⟨fun i hi => (mul_eq_zero.mp ((hsingle i (by omega)).trans (hR hi))).resolve_right
        (hpos _).ne', hsingle j.succ (by simp)⟩
  have hfirst (i : Fin (n + 1)) : Real.sqrt (q i) = U i 0 * R 0 0 := by
    have e := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => A i 0) hV
    change weightedV l q i 0 = (U * R) i 0 at e
    have hz (t : Fin n) : R t.succ 0 = 0 := hR (Fin.succ_pos t)
    simpa only [weightedV_apply, Fin.val_zero, pow_zero, mul_one, Matrix.mul_apply,
      Fin.sum_univ_succ, hz, mul_zero, Finset.sum_const_zero, add_zero] using e
  have hnorm := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => A 0 0) hU
  have hnorm' : ∑ i, U i 0 ^ 2 = 1 := by simpa [Matrix.mul_apply, sq] using hnorm
  have hr0 : R 0 0 = 1 := by
    have he : ∑ i, q i = (∑ i, U i 0 ^ 2) * (R 0 0) ^ 2 := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
      rw [← mul_pow, ← hfirst, Real.sq_sqrt (hq i).le]
    rw [hnorm', hs, one_mul] at he
    nlinarith [hpos 0]
  refine ⟨T, U, hU, huT, fun i => by simpa [hr0] using (hfirst i).symm, hts, ?_, ?_⟩
  · intro i j hij
    let j' : Fin n := ⟨j.val, by have := i.isLt; omega⟩
    exact (hstep j').1 i hij
  · intro j
    exact (mul_pos_iff_of_pos_right (hpos _)).mp (by rw [(hstep j).2]; exact hpos _)

end InverseSpectral

section JacobiParameters
open Matrix MathlibExt.LinearAlgebra.Matrix.QR
private noncomputable def jacobiParams {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : JP n →
    ℝ :=
  fun j => T (lo j) (hi j)

private lemma jacobiParams_jacobi {n : ℕ} (x : JP n → ℝ) : jacobiParams (jacobi x) = x := by
  funext j
  have hl : (lo j).val ≤ (hi j).val + 1 ∧ (hi j).val ≤ (lo j).val + 1 := by dsimp [lo, hi]; omega
  simp only [jacobiParams, jacobi, of_apply, ite_eq_left hl]
  congr 1; apply Fin.ext; dsimp [lo, hi]; omega

private lemma jacobi_jacobiParams {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ht : T.IsSymm) (hb : ∀ i j, j.val + 1 < i.val → T i j = 0) : jacobi (jacobiParams T) = T := by
  ext i j
  by_cases h : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1
  · let k : JP n := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    simp only [jacobi, of_apply, ite_eq_left h, jacobiParams]
    change T (lo k) (hi k) = T i j
    rcases le_total i j with hij | hij
    · have e₁ : lo k = i := Fin.ext (by dsimp [k, lo]; change i.val ≤ j.val at hij; omega)
      have e₂ : hi k = j := Fin.ext (by dsimp [k, hi]; change i.val ≤ j.val at hij; omega)
      rw [e₁, e₂]
    · have e₁ : lo k = j := Fin.ext (by dsimp [k, lo]; change j.val ≤ i.val at hij; omega)
      have e₂ : hi k = i := Fin.ext (by dsimp [k, hi]; change j.val ≤ i.val at hij; omega)
      rw [e₁, e₂, ht.apply]
  · rw [jacobi, of_apply, ite_eq_right h]
    rcases lt_or_ge (j.val + 1) i.val with hi | hi
    · exact (hb _ _ hi).symm
    · rw [← ht.apply i j, hb _ _ (by omega)]

private def posJacobi {n : ℕ} (x : JP n → ℝ) : Prop := ∀ j : Fin n, 0 < jacobi x j.succ j.castSucc
private def spectralRel {n : ℕ} (x : JP n → ℝ) (l q : Fin (n + 1) → ℝ) : Prop :=
  ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Uᵀ * U = 1 ∧
    U * jacobi x = diagonal l * U ∧ ∀ i, U i 0 = Real.sqrt (q i)

private lemma krylov_pos_diag {n : ℕ} {x : JP n → ℝ} (hx : posJacobi x) (i : Fin (n + 1)) :
    0 < krylov (jacobi x) i i := by
  let b (j : ℕ) := if hj : j < n then jacobi x (⟨j, hj⟩ : Fin n).succ (⟨j, hj⟩ :
      Fin n).castSucc else 0
  change 0 < (jacobi x ^ i.val) i 0
  rw [krylov_diagonal (jacobi x) (jacobi_band x) b (fun j => by dsimp only [b]; rw [dite_eq_left
    j.isLt])]
  refine Finset.prod_pos fun j hj => ?_
  have hj' : j < n := by have := Finset.mem_range.mp hj; have := i.isLt; omega
  simpa only [b, dite_eq_left hj'] using hx ⟨j, hj'⟩

private lemma spectralRel_unique_coeffs {n : ℕ} {x y : JP n → ℝ} {l q : Fin (n + 1) → ℝ}
    (hx : posJacobi x) (hy : posJacobi y) (hs : spectralRel x l q) (hs' : spectralRel y l q) : x =
      y := by
  obtain ⟨U, hU, hT, h0⟩ := hs
  obtain ⟨V, hV, hS, h1⟩ := hs'
  have hQR : U * krylov (jacobi x) = V * krylov (jacobi y) := by
    rw [krylov_spectral _ _ _ hT, krylov_spectral _ _ _ hS]; simp_rw [h0, h1]
  have hup (z : JP n → ℝ) : (krylov (jacobi z)).IsUpperTriangular :=
    fun {_ _} h => krylov_zero _ (jacobi_band z) _ _ h
  obtain ⟨rfl, _⟩ := qr_unique hU hV (hup x) (hup y) (krylov_pos_diag hx) (krylov_pos_diag hy) hQR
  have he : jacobi x = jacobi y := by
    have eq := congrArg (fun M => Uᵀ * M) (hT.trans hS.symm)
    simpa only [← Matrix.mul_assoc, hU, one_mul] using eq
  simpa only [jacobiParams_jacobi] using congrArg jacobiParams he

private lemma spectral_existence_unique {n : ℕ} (l q : Fin (n + 1) → ℝ) (hl : StrictMono l)
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) : ∃! x : JP n → ℝ, posJacobi x ∧ spectralRel x l q := by
  obtain ⟨T, U, hU, hT, h0, ht, hb, hp⟩ := inverse_jacobi_matrix l q hl hq hs
  have e := jacobi_jacobiParams T ht hb
  have hx : posJacobi (jacobiParams T) := by simpa only [posJacobi, e] using hp
  have hr : spectralRel (jacobiParams T) l q := ⟨U, hU, by rwa [e], h0⟩
  exact ⟨_, ⟨hx, hr⟩, fun y hy => spectralRel_unique_coeffs hy.1 hx hy.2 hr⟩
end JacobiParameters

section ForwardSpectral
open Matrix
private lemma sorted_eq_of_range {N : ℕ} {f g : Fin N → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i, ∃ j, f i = g j) : f = g := by
  classical
  choose r hr using h
  have hi : Function.Injective r := fun i j hij => hf.injective (by rw [hr i, hr j, hij])
  let σ := Equiv.ofBijective r ⟨hi, Finite.surjective_of_injective hi⟩
  have he : g ∘ σ = f := funext fun i => (hr i).symm
  have hσ : σ = Tuple.sort g := (sorted_chamber_iff hg.injective σ).mp (by rw [he]; exact hf)
  have hid : Equiv.refl _ = Tuple.sort g := (sorted_chamber_iff hg.injective _).mp hg
  rw [hσ, ← hid] at he; exact he.symm

private lemma spectralRel_unique_data {n : ℕ} {x : JP n → ℝ} {l q l' q' : Fin (n + 1) → ℝ}
    (hl : StrictMono l) (hl' : StrictMono l') (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, 0 ≤ q' i)
    (h : spectralRel x l q) (h' : spectralRel x l' q') : l = l' ∧ q = q' := by
  obtain ⟨U, hU, ht, hf⟩ := h
  obtain ⟨V, hV, hs, hg⟩ := h'
  let W := U * Vᵀ
  have hV' := mul_eq_one_comm.mp hV
  have hU' := mul_eq_one_comm.mp hU
  have hw : W * Wᵀ = 1 := by
    dsimp [W]; rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV,
      one_mul, hU']
  have hWV : W * V = U := by dsimp [W]; rw [Matrix.mul_assoc, hV, mul_one]
  have hd : diagonal l * W = W * diagonal l' := by
    calc
      diagonal l * W = U * jacobi x * Vᵀ := by dsimp [W]; rw [← Matrix.mul_assoc, ← ht]
      _ = W * diagonal l' := by
        have he := congrArg Matrix.transpose hs
        simp only [transpose_mul, (jacobi_symm x).eq, diagonal_transpose] at he
        dsimp [W]; rw [Matrix.mul_assoc, he, Matrix.mul_assoc]
  have he (i j) : l i * W i j = W i j * l' j := by
    simpa [diagonal_mul, mul_diagonal] using congrArg (fun A : Matrix _ _ ℝ => A i j) hd
  have hn (i) : ∑ j, W i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun A : Matrix _ _ ℝ => A i i) hw
  have hll : l = l' := by
    apply sorted_eq_of_range hl hl'
    intro i
    by_contra! hall
    have hzero (j) : W i j = 0 := by
      rcases mul_eq_zero.mp (show (l i-l' j) * W i j = 0 by linear_combination he i j) with h | h
      · exact (hall j (sub_eq_zero.mp h)).elim
      · exact h
    simpa [hzero] using hn i
  subst l'
  refine ⟨rfl, funext fun i => ?_⟩
  have hoff (j : Fin (n + 1)) (h : j ≠ i) : W i j = 0 := by
    rcases mul_eq_zero.mp (show (l i-l j) * W i j = 0 by linear_combination he i j) with hz | hz
    · exact (h (hl.injective (sub_eq_zero.mp hz)).symm).elim
    · exact hz
  have hD : W i i ^ 2 = 1 := by
    have eq := hn i
    rwa [Finset.sum_eq_single i (fun j _ hj => by simp [hoff j hj]) (by simp)] at eq
  have hf' : W i i * V i 0 = U i 0 := by
    have eq := congrArg (fun A : Matrix _ _ ℝ => A i 0) hWV
    rwa [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => by rw [hoff j hj, zero_mul])
      (by simp)] at eq
  have eq := congrArg (fun z : ℝ => z ^ 2) hf'
  simpa only [mul_pow, hD, one_mul, hf, hg, Real.sq_sqrt (hq i), Real.sq_sqrt (hq' i)] using eq.symm

private lemma spectralRel_exists_data {n : ℕ} (x : JP n → ℝ) (hx : posJacobi x) :
    ∃ l q : Fin (n + 1) → ℝ, StrictMono l ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧ spectralRel x l q := by
  classical
  let T := jacobi x
  have ht : T.IsHermitian := by simpa [Matrix.IsHermitian] using (jacobi_symm x).eq
  let b (j : ℕ) := if h : j < n then T (⟨j, h⟩ : Fin n).succ (⟨j, h⟩ : Fin n).castSucc else 0
  obtain ⟨hinj, hnz⟩ := jacobi_spectral_data T ht (jacobi_band x) b (fun j =>
    by dsimp only [b]; rw [dite_eq_left j.isLt])
    (fun j hj => by simpa [b, hj] using hx ⟨j, hj⟩)
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := ht.eigenvectorUnitary
  have hv : Vᵀ * V = 1 := Unitary.coe_star_mul_self ht.eigenvectorUnitary
  have hv' := mul_eq_one_comm.mp hv
  have he : Vᵀ * T = diagonal ht.eigenvalues * Vᵀ := by
    have h := ht.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
    change T = V * diagonal ht.eigenvalues * Vᵀ at h
    calc
      Vᵀ * T = Vᵀ * (V * diagonal ht.eigenvalues * Vᵀ) := congrArg _ h
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, one_mul]
  let σ := Tuple.sort ht.eigenvalues
  let l := ht.eigenvalues ∘ σ
  have hl : StrictMono l := (sorted_chamber_iff hinj σ).mpr rfl
  let s (i : Fin (n + 1)) : ℝ := if 0 ≤ V 0 (σ i) then 1 else -1
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := of fun i j => s i * V j (σ i)
  have hU : Uᵀ * U = 1 := by
    ext i j
    have eq := congrArg (fun A : Matrix _ _ ℝ => A i j) hv'
    change ∑ t, (s t * V i (σ t)) * (s t * V j (σ t)) = _
    calc
      _ = ∑ t, V i (σ t) * V j (σ t) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp [s]
        split_ifs <;> ring
      _ = ∑ t, V i t * V j t := Equiv.sum_comp σ (fun t => V i t * V j t)
      _ = _ := eq
  have hUT : U * T = diagonal l * U := by
    ext i j
    have e := congrArg (fun A : Matrix _ _ ℝ => A (σ i) j) he
    rw [diagonal_mul, Matrix.mul_apply] at e ⊢
    simp only [U, of_apply, mul_assoc, ← Finset.mul_sum]
    change s i * (∑ t, Vᵀ (σ i) t * T t j) = _
    rw [e]; dsimp [l]; ring
  let q (i : Fin (n + 1)) := V 0 (σ i) ^ 2
  have hq (i) : 0 < q i := sq_pos_of_ne_zero (hnz (σ i))
  have hs : ∑ i, q i = 1 := by
    change ∑ i, (fun j => V 0 j ^ 2) (σ i) = 1
    rw [Equiv.sum_comp σ (fun j => V 0 j ^ 2)]; simpa [Matrix.mul_apply, sq] using congrArg (fun A :
      Matrix _ _ ℝ => A 0 0) hv'
  refine ⟨l, q, hl, hq, hs, U, hU, hUT, fun i => ?_⟩
  simp only [q, Real.sqrt_sq_eq_abs, U, of_apply, s]; split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]
end ForwardSpectral

section GlobalChart
open Matrix Set
private def freeNodes {n : ℕ} (v : JP n → ℝ) (i : Fin (n + 1)) : ℝ := v (nodeKey i)
private noncomputable def freeWeights {n : ℕ} (v : JP n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ j : Fin n, v (massKey j)) (fun j => v (massKey j))
private lemma freeWeights_sum {n : ℕ} (v : JP n → ℝ) : ∑ i, freeWeights v i = 1 := by
  simp [freeWeights, Fin.sum_univ_succ]
private def specDomain (n : ℕ) : Set (JP n → ℝ) :=
  {v | StrictMono (freeNodes v) ∧ ∀ i, 0 < freeWeights v i}
private noncomputable def joinSpec {n : ℕ} (l q : Fin (n + 1) → ℝ) (j : JP n) : ℝ :=
  if j.val % 2 = 0 then l (lo j) else q (hi j)
private lemma joinSpec_node {n : ℕ} (l q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    joinSpec l q (nodeKey i) = l i := by
  simp [joinSpec, nodeKey, lo]
private lemma joinSpec_mass {n : ℕ} (l q : Fin (n + 1) → ℝ) (i : Fin n) :
    joinSpec l q (massKey i) = q i.succ := by
  simp only [joinSpec, massKey, show (2 * i.val + 1)%2=1 by omega, reduceCtorEq, ite_false, hi]
  congr 1; apply Fin.ext; dsimp; omega
private lemma joinSpec_weights {n : ℕ} (l q : Fin (n + 1) → ℝ) (hq : ∑ i, q i = 1) :
    freeWeights (joinSpec l q) = q := by
  funext i; induction i using Fin.cases with
  | zero =>
    simp only [freeWeights, Fin.cons_zero, joinSpec_mass]
    rw [Fin.sum_univ_succ] at hq
    linarith
  | succ i => exact joinSpec_mass _ _ _
private lemma joinSpec_eta {n : ℕ} (v : JP n → ℝ) : joinSpec (freeNodes v) (freeWeights v) = v := by
  funext j; by_cases h : j.val % 2 = 0
  · have e : j = nodeKey (lo j) := Fin.ext (by dsimp [nodeKey, lo]; omega)
    conv_lhs => rw [e, joinSpec_node]
    exact congrArg v e.symm
  · let k : Fin n := ⟨j.val / 2, by have := j.isLt; omega⟩
    have e : j = massKey k := Fin.ext (by dsimp [massKey, k]; omega)
    conv_lhs => rw [e, joinSpec_mass]
    exact congrArg v e.symm
open Classical in
private noncomputable def specInv {n : ℕ} (v : JP n → ℝ) : JP n → ℝ :=
  if h : v ∈ specDomain n then
    (spectral_existence_unique _ _ h.1 h.2 (freeWeights_sum v)).exists.choose else 0
private lemma specInv_spec {n : ℕ} {v : JP n → ℝ} (hv : v ∈ specDomain n) :
    posJacobi (specInv v) ∧ spectralRel (specInv v) (freeNodes v) (freeWeights v) := by
  simpa only [specInv, dite_eq_left hv] using
    (spectral_existence_unique _ _ hv.1 hv.2 (freeWeights_sum v)).exists.choose_spec
private lemma spectral_bijOn (n : ℕ) : BijOn specInv (specDomain n) {x : JP n → ℝ | posJacobi x} :=
    by
  refine ⟨fun _ hv => (specInv_spec hv).1, ?_, ?_⟩
  · intro v hv w hw he
    have h := (specInv_spec hv).2; rw [he] at h
    obtain ⟨hl, hq⟩ := spectralRel_unique_data hv.1 hw.1 (fun i => (hv.2 i).le) (fun i =>
      (hw.2 i).le) h (specInv_spec hw).2
    rw [← joinSpec_eta v, hl, hq, joinSpec_eta]
  · intro x hx
    obtain ⟨l, q, hl, hq, hs, hr⟩ := spectralRel_exists_data x hx
    let v := joinSpec l q
    have h1 : freeNodes v = l := funext (joinSpec_node l q)
    have h2 : freeWeights v = q := joinSpec_weights _ _ hs
    have hv : v ∈ specDomain n := by change StrictMono _ ∧ _; rw [h1, h2]; exact ⟨hl, hq⟩
    refine ⟨v, hv, spectralRel_unique_coeffs (specInv_spec hv).1 hx ?_ hr⟩
    simpa only [h1, h2] using (specInv_spec hv).2
end GlobalChart

section MomentInverse
open Matrix Set Filter Topology
private lemma all_moments_eq {n : ℕ} {x y : JP n → ℝ} (h : moments x = moments y) (k : ℕ)
    (hk : k ≤ 2 * n + 1) : (jacobi x ^ k) 0 0 = (jacobi y ^ k) 0 0 := by
  cases k with
  | zero => simp
  | succ k => exact congrFun h (⟨k, by omega⟩ : JP n)

private lemma krylov_gram_entry {n : ℕ} (x : JP n → ℝ) (k : ℕ) (i j : Fin (n + 1)) :
    ((krylov (jacobi x))ᵀ * (jacobi x) ^ k * krylov (jacobi x)) i j =
    ((jacobi x) ^ (i.val + k + j.val)) 0 0 := by
  rw [pow_add, pow_add, Matrix.mul_apply, Matrix.mul_apply]; apply Finset.sum_congr rfl; intro t _
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]; apply Finset.sum_congr rfl; intro s _
  rw [transpose_apply]; change (jacobi x ^ i.val) s 0 * _ = _
  rw [((jacobi_symm x).pow i.val).apply]

private lemma moments_injOn (n : ℕ) : InjOn moments {x : JP n → ℝ | posJacobi x} := by
  intro x hx y hy h
  let X := krylov (jacobi x); let Y := krylov (jacobi y)
  have hg (k : ℕ) (hk : k ≤ 1) : Xᵀ * (jacobi x) ^ k * X = Yᵀ * (jacobi y) ^ k * Y := by
    ext i j; dsimp only [X, Y]; rw [krylov_gram_entry, krylov_gram_entry]
    exact all_moments_eq h _ (by have := i.isLt; have := j.isLt; omega)
  have hg0 : Xᵀ * X = Yᵀ * Y := by simpa using hg 0 (by decide)
  have hup (z : JP n → ℝ) : (krylov (jacobi z)).IsUpperTriangular := fun {_ _} h =>
      krylov_zero _ (jacobi_band z) _ _ h
  have hpd := posDef_transpose_mul_of_isUpperTriangular (hup y) (fun i =>
      (krylov_pos_diag hy i).ne')
  obtain ⟨R, -, hr⟩ := (cholesky_factorization _).1 hpd
  have he : X = Y := (hr X ⟨hup x, krylov_pos_diag hx, hg0⟩).trans (hr Y ⟨hup y, krylov_pos_diag hy,
      rfl⟩).symm
  have hm := hg 1 le_rfl
  simp only [pow_one, he] at hm
  have hd : IsUnit Y.det := ((hup y).det_ne_zero_iff.mpr (fun i =>
      (krylov_pos_diag hy i).ne')).isUnit
  have hy' : IsUnit Yᵀ.det := by rwa [det_transpose]
  have hcancel := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => (Yᵀ)⁻¹ * A * Y⁻¹) hm
  have hh : jacobi x = jacobi y := by
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hd, mul_one] at hcancel
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hy', one_mul] using hcancel
  simpa only [jacobiParams_jacobi] using congrArg jacobiParams hh

private noncomputable def spectralMom {n : ℕ} (v : JP n → ℝ) (r : JP n) : ℝ :=
  ∑ i : Fin (n + 1), freeWeights v i * freeNodes v i ^ (r.val + 1)
private def extendN {n : ℕ} (f : Fin (n + 1) → ℝ) (i : ℕ) := if h : i < n + 1 then f ⟨i, h⟩ else 0
private lemma extendN_at {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : extendN f i.val = f i :=
    by
  simp only [extendN, dite_eq_left i.isLt]
private lemma spectralMom_shift {n : ℕ} (v d : JP n → ℝ) : spectralMom (v + d) =
    spectralChart (extendN (freeNodes v)) (extendN (freeWeights v)) d := by
  funext r
  simp only [spectralMom, spectralChart, extendN_at]
  rw [show extendN (freeNodes v) 0 = freeNodes v 0 from extendN_at _ (0 : Fin (n + 1))]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i : Fin (n + 1) => freeWeights v i * _)]
  simp only [freeWeights, Fin.cons_zero, Fin.cons_succ, freeNodes, Pi.add_apply,
    Finset.sum_add_distrib]
  simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring
private lemma spectralMom_eq {n : ℕ} {v : JP n → ℝ} (hv : v ∈ specDomain n) :
    spectralMom v = moments (specInv v) := by
  obtain ⟨U, hu, ht, hq⟩ := (specInv_spec hv).2
  have h := spectral_moments_at_origin (extendN (freeNodes v)) (extendN (freeWeights v))
      (specInv v) U hu
    (by simpa only [extendN_at] using ht) (fun i => by rw [extendN_at, hq,
      Real.sq_sqrt (hv.2 i).le])
  simpa only [← spectralMom_shift, add_zero] using h
private lemma spectralMom_cd {n : ℕ} : ContDiff ℝ 1 (@spectralMom n) := by
  apply contDiff_pi.mpr; intro r; unfold spectralMom
  refine ContDiff.sum fun i _ => ?_
  induction i using Fin.cases with
  | zero => simp only [freeWeights, Fin.cons_zero, freeNodes]; fun_prop
  | succ i => simp only [freeWeights, Fin.cons_succ, freeNodes]; fun_prop
private lemma open_specDomain (n : ℕ) : IsOpen (specDomain n) := by
  have eq : specDomain n = (⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), ⋂ (_ : i < j),
      {v | freeNodes v i < freeNodes v j}) ∩
      ⋂ i : Fin (n + 1), {v | 0 < freeWeights v i} := by ext v; simp [specDomain, StrictMono]
  rw [eq]; apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) (continuous_apply _)
  · refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    induction i using Fin.cases with
    | zero => simp only [freeWeights, Fin.cons_zero]; fun_prop
    | succ i => exact continuous_apply _
private lemma open_posJacobi (n : ℕ) : IsOpen {x : JP n → ℝ | posJacobi x} := by
  have eq : {x : JP n → ℝ | posJacobi x} = ⋂ j : Fin n, {x | 0 < jacobi x j.succ j.castSucc} :=
      by ext x; simp [posJacobi]
  rw [eq]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (jacobi_contDiff_entry
    _ _).continuous
end MomentInverse

section GlobalChange
open Matrix Set Filter Topology
private noncomputable def jacB {n : ℕ} (x : JP n → ℝ) (j : ℕ) :=
  if h : j < n then jacobi x (⟨j, h⟩ : Fin n).succ (⟨j, h⟩ : Fin n).castSucc else 0
private lemma jacB_at {n : ℕ} (x : JP n → ℝ) (j : Fin n) : jacobi x j.succ j.castSucc =
    jacB x j.val := by
  dsimp only [jacB]; rw [dite_eq_left j.isLt]
private lemma jacB_pos {n : ℕ} {x : JP n → ℝ} (hx : posJacobi x) {j : ℕ} (hj : j < n) :
    0 < jacB x j := by
  exact (jacB_at x ⟨j, hj⟩) ▸ hx ⟨j, hj⟩
private lemma specInv_cd {n : ℕ} {v : JP n → ℝ} (hv : v ∈ specDomain n) :
    ContDiffAt ℝ 1 specInv v := by
  let x := specInv v
  have hx := (specInv_spec hv).1
  obtain ⟨e, he, hex, hcd⟩ := moment_local_coordinates x (jacB x) (jacB_at x) (fun _ => jacB_pos hx)
  have hval : spectralMom v = e x := by rw [he]; exact spectralMom_eq hv
  have hinv : e.symm (spectralMom v) = x := by rw [hval, e.left_inv hex]
  have ht : spectralMom v ∈ e.target := hval ▸ e.map_source hex
  have hec : ContDiffAt ℝ 1 e.symm (spectralMom v) := by rwa [spectralMom_eq hv]
  have hcomp := hec.comp v spectralMom_cd.contDiffAt
  apply hcomp.congr_of_eventuallyEq
  have ho : ∀ᶠ w in 𝓝 v, posJacobi (e.symm (spectralMom w)) :=
    hcomp.continuousAt.preimage_mem_nhds ((open_posJacobi n).mem_nhds (by simpa [Function.comp_def,
      hinv] using hx))
  filter_upwards [(open_specDomain n).mem_nhds hv, ho,
    spectralMom_cd.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with w hw
    hp htar
  apply moments_injOn n (specInv_spec hw).1 hp
  rw [← spectralMom_eq hw, ← he]; exact (e.right_inv htar).symm

private lemma specInv_jacobian {n : ℕ} {v : JP n → ℝ} (hv : v ∈ specDomain n) :
    (MetaMathlibExt.jacobianMatrix specInv v).det = (∏ j ∈ Finset.range n, jacB (specInv v) j) /
      (2 ^ n * ∏ i : Fin (n + 1), freeWeights v i) := by
  let x := specInv v; let b := jacB x; let a := extendN (freeNodes v); let q :=
      extendN (freeWeights v)
  obtain ⟨hx, U, hU, ht, hq⟩ := specInv_spec hv
  have hdU : |U.det| = 1 := by
    have h := congrArg Matrix.det hU; rw [det_mul, det_transpose, det_one] at h
    rcases mul_self_eq_one_iff.mp h with e|e <;> simp [e]
  have hr := jacobian_ratio_identity a q b x U hdU (by simpa [a, extendN_at] using ht) (jacB_at x)
    (fun i => by dsimp only [q]; rw [extendN_at, hq, Real.sq_sqrt (hv.2 i).le])
  have hJ : MetaMathlibExt.jacobianMatrix (spectralChart (n := n) a q) 0 =
      MetaMathlibExt.jacobianMatrix spectralMom v := by
    ext i j; simp only [MetaMathlibExt.jacobianMatrix_apply, zero_add, a, q, ← spectralMom_shift]
  have hfun : spectralMom =ᶠ[𝓝 v] moments ∘ specInv := by
    filter_upwards [(open_specDomain n).mem_nhds hv] with w hw using spectralMom_eq hw
  have hf := spectralMom_cd.differentiable (by norm_num) v
  have hi := (specInv_cd hv).differentiableAt (by norm_num)
  have hm := (moments_contDiff n).differentiable (by norm_num) x
  have hJ' : MetaMathlibExt.jacobianMatrix spectralMom v = MetaMathlibExt.jacobianMatrix (moments ∘
      specInv) v := by
    rw [MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _ hf,
      MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _ (hm.comp v hi), hfun.fderiv_eq]
  have hdet := moment_det_product x b (jacB_at x)
  have hpos : 0 < ∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      jacB_pos hx (by have := Finset.mem_range.mp hj; have := i.isLt; omega)
  have hne : (MetaMathlibExt.jacobianMatrix moments x).det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdet
    exact (ne_of_lt (by positivity : 0 < (2 : ℝ) ^ n *
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, b j) ^ 4)) hdet
  rw [hJ, hJ', MetaMathlibExt.jacobianMatrix_comp _ _ _ hi hm, det_mul,
    ← Fin.prod_univ_eq_prod_range q] at hr
  simp only [q, extendN_at] at hr
  apply (eq_div_iff (by exact mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (hv.2 i).ne'))).mpr
  apply mul_left_cancel₀ hne
  simpa only [x, b, mul_assoc] using hr

private lemma spectral_change_of_variables {n : ℕ} (g : (JP n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in {x : JP n → ℝ | posJacobi x}, g x = ∫⁻ v in specDomain n,
      ENNReal.ofReal ((∏ j ∈ Finset.range n, jacB (specInv v) j) / (2 ^ n * ∏ i : Fin (n + 1),
        freeWeights v i)) * g (specInv v) := by
  have he := spectral_bijOn n
  rw [← he.image_eq]
  have hd (v) (hv : v ∈ specDomain n) := (specInv_cd hv).differentiableAt (by norm_num)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (open_specDomain n).measurableSet
    (fun v hv => (hd v hv).hasFDerivAt.hasFDerivWithinAt) he.injOn]
  refine setLIntegral_congr_fun (open_specDomain n).measurableSet fun v hv => ?_
  have h := specInv_jacobian hv
  rw [MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _ (hd _ hv), LinearMap.det_toMatrix'] at h
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ specInv v).toLinearMap| * _ = _
  rw [h, abs_of_nonneg]
  exact div_nonneg (Finset.prod_nonneg (fun j hj => (jacB_pos (specInv_spec hv).1
    (Finset.mem_range.mp hj)).le)) (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ =>
    (hv.2 i).le)))
end GlobalChange

section GaussianCoordinates
open Matrix
private abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
private abbrev GKey (n : ℕ) (δ : Type*) := Fin n ⊕ (Upper n × δ)

private def matrixPairEquiv (n : ℕ) : Fin n × Fin n ≃ GKey n Bool where
  toFun p := if h : p.1 < p.2 then .inr (⟨p, h⟩, false) else
    if h' : p.2 < p.1 then .inr (⟨(p.2, p.1), h'⟩, true) else .inl p.1
  invFun := Sum.elim (fun i => (i, i)) (fun (p, b) => if b then (p.val.2, p.val.1) else p.val)
  left_inv := by rintro ⟨i, j⟩; rcases lt_trichotomy i j with h|rfl|h <;> simp [*, lt_asymm]
  right_inv := by
    rintro (i | ⟨⟨⟨i, j⟩, h⟩, b⟩)
    · simp
    · cases b <;> simp [h, h.not_gt]

private lemma sum_symmetric_entries {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ p : Upper n, f p.val.1 p.val.2 := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => f p.1 p.2),
    ← (matrixPairEquiv n).symm.sum_comp (fun p => f p.1 p.2)]
  simp only [matrixPairEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, Bool.false_eq_true,
    ite_false, ite_true, two_mul, Finset.sum_add_distrib, add_right_inj, add_left_inj]
  exact Finset.sum_congr rfl fun p _ => hf _ _

variable {K δ : Type*} [RCLike K] {n : ℕ}
private noncomputable def packG (e : (δ → ℝ) ≃ₗ[ℝ] K) (x : GKey n δ → ℝ) :
    Matrix (Fin n) (Fin n) K := of fun i j => if h : i < j then
      (Real.sqrt 2)⁻¹ • e (fun t => x (.inr (⟨(i, j), h⟩, t))) else if h' : j < i then
      star ((Real.sqrt 2)⁻¹ • e (fun t => x (.inr (⟨(j, i), h'⟩, t)))) else (x (.inl i) : K)

private noncomputable def unpackG (e : (δ → ℝ) ≃ₗ[ℝ] K) (M : Matrix (Fin n) (Fin n) K) :
    GKey n δ → ℝ := Sum.elim (fun i => RCLike.re (M i i)) (fun (p, t) =>
      Real.sqrt 2 * e.symm (M p.val.1 p.val.2) t)

private lemma packG_hermitian (e : (δ → ℝ) ≃ₗ[ℝ] K) (x : GKey n δ → ℝ) :
    (packG e x).IsHermitian := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h <;> simp [packG, conjTranspose_apply, *, lt_asymm]

private lemma pack_unpackG (e : (δ → ℝ) ≃ₗ[ℝ] K) (M : Matrix (Fin n) (Fin n) K)
    (hM : M.IsHermitian) : packG e (unpackG e M) = M := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hu (p : Upper n) : (Real.sqrt 2)⁻¹ • e (fun t => Real.sqrt 2 * e.symm (M p.val.1 p.val.2) t)
      = M p.val.1 p.val.2 := by
    change (Real.sqrt 2)⁻¹ • e (Real.sqrt 2 • e.symm _) = _
    rw [map_smul, inv_smul_smul₀ hs, e.apply_symm_apply]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [packG, unpackG, hij] using hu ⟨(i, j), hij⟩
  · have hd := hM.apply i i
    simpa [packG, unpackG] using (RCLike.conj_eq_iff_re.mp hd)
  · simpa [packG, unpackG, hji.not_gt, hji, hM.apply] using congrArg star (hu ⟨(j, i), hji⟩)

private lemma gaussian_energy {K : Type*} [RCLike K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    ((Mᴴ * M).trace) = ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : K) := by
  rw [Finset.sum_comm]
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, RCLike.ofReal_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simpa [sq] using RCLike.conj_mul (M j i)

private lemma conjugation_energy (M U : Matrix (Fin n) (Fin n) K) (hU : Uᴴ * U = 1) :
    (∑ i, ∑ j, ‖(U * M * Uᴴ) i j‖ ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := K)
  rw [← gaussian_energy, ← gaussian_energy]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    _ = ((U * (Mᴴ * (Uᴴ * U) * M)) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

private lemma packG_energy [Fintype δ] (e : (δ → ℝ) ≃ₗ[ℝ] K) (he : ∀ v, ‖e v‖ ^ 2 = ∑ t, v t ^ 2)
    (x : GKey n δ → ℝ) : (∑ i, ∑ j, ‖packG e x i j‖ ^ 2) = ∑ k, x k ^ 2 := by
  have hm := packG_hermitian e x
  have hsym (i j : Fin n) : ‖packG e x i j‖ ^ 2 = ‖packG e x j i‖ ^ 2 := by
    conv_lhs => rw [← hm.apply i j, norm_star]
  rw [sum_symmetric_entries _ hsym, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp [packG, sq_abs]
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
    simp only [packG, of_apply, dite_eq_left p.2, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), he]
    ring

end GaussianCoordinates

section GaussianFiber
open Matrix
variable {K δ : Type*} [RCLike K] {n : ℕ}
private noncomputable def packGL (e : (δ → ℝ) ≃ₗ[ℝ] K) :
    (GKey n δ → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) K where
  toFun := packG e
  map_add' x y := by
    ext i j
    rcases lt_trichotomy i j with h|rfl|h <;> simp [packG, *, lt_asymm,
      show ∀ p : Upper n, (fun t => x (.inr (p, t)) + y (.inr (p, t))) =
        (fun t => x (.inr (p, t))) + (fun t => y (.inr (p, t))) from fun _ => rfl, smul_add]
  map_smul' c x := by
    ext i j
    rcases lt_trichotomy i j with h|rfl|h <;> simp [packG, *, lt_asymm,
      show ∀ p : Upper n, (fun t => c * x (.inr (p, t))) = c • (fun t => x (.inr (p,
        t))) from fun _ => rfl,
      smul_eq_mul, mul_left_comm, RCLike.real_smul_eq_coe_mul]

private noncomputable def unpackGL (e : (δ → ℝ) ≃ₗ[ℝ] K) :
    Matrix (Fin n) (Fin n) K →ₗ[ℝ] (GKey n δ → ℝ) where
  toFun := unpackG e
  map_add' x y := by ext (i | ⟨p, t⟩) <;> simp [unpackG, mul_add]
  map_smul' c x := by
    funext k; rcases k with i | ⟨p, t⟩
    · exact (RCLike.reCLM (K := K)).map_smul c (x i i)
    · simp [unpackG, smul_eq_mul, mul_left_comm]

private noncomputable def gaussianBlock [Fintype δ] [MeasurableSpace K] (e : (δ → ℝ) ≃ₗ[ℝ] K) (s :
    ℝ) : Measure (Matrix (Fin n) (Fin n) K) :=
  (stdGaussian (EuclideanSpace ℝ (GKey n δ))).map (fun z => s • packG e z.ofLp)

private theorem gaussianBlock_invariant [Fintype δ] [MeasurableSpace K] [BorelSpace K]
    (e : (δ → ℝ) ≃ₗ[ℝ] K) (he : ∀ v, ‖e v‖ ^ 2 = ∑ t, v t ^ 2) (s : ℝ)
    (U : Matrix (Fin n) (Fin n) K) (hU : Uᴴ * U = 1) :
    MeasurePreserving (fun M => U * M * Uᴴ) (gaussianBlock e s) (gaussianBlock e s) := by
  let A := EuclideanSpace ℝ (GKey n δ)
  let f := WithLp.linearEquiv 2 ℝ (GKey n δ → ℝ)
  let C : Matrix (Fin n) (Fin n) K →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M => U * M * Uᴴ
      map_add' := fun x y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  let L : A →ₗ[ℝ] A := f.symm.toLinearMap.comp ((unpackGL e).comp (C.comp ((packGL e).comp
      f.toLinearMap)))
  have hw (x : A) : packG e (L x).ofLp = U * packG e x.ofLp * Uᴴ := by
    change packG e (unpackG e (U * packG e x.ofLp * Uᴴ)) = _
    apply pack_unpackG
    change (U * packG e x.ofLp * Uᴴ)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, (packG_hermitian e x.ofLp).eq,
      Matrix.mul_assoc]
  have hn (x : A) : ‖L x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (∑ k, ((L x).ofLp k) ^ 2) = ∑ k, (x.ofLp k) ^ 2
    rw [← packG_energy e he, ← packG_energy e he, hw, conjugation_energy _ _ hU]
  let F : A →ₗᵢ[ℝ] A := ⟨L, hn⟩
  let E := LinearIsometryEquiv.ofSurjective F (LinearMap.injective_iff_surjective.mp F.injective)
  let p : A → Matrix (Fin n) (Fin n) K := fun z => s • packG e z.ofLp
  have hp : Measurable p := ((packGL e).continuous_of_finiteDimensional.comp
      f.continuous_of_finiteDimensional).measurable.const_smul s
  have hc : Measurable (fun M : Matrix (Fin n) (Fin n) K => U * M * Uᴴ) :=
      C.continuous_of_finiteDimensional.measurable
  have hcomp : (fun M : Matrix (Fin n) (Fin n) K => U * M * Uᴴ) ∘ p = p ∘ E := by
    funext z
    change U * (s • packG e z.ofLp) * Uᴴ = s • packG e (L z).ofLp
    rw [hw, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hc, ?_⟩
  change ((stdGaussian A).map p).map _ = (stdGaussian A).map p
  rw [Measure.map_map hc hp, hcomp, ← Measure.map_map hp E.continuous.measurable, stdGaussian_map]
end GaussianFiber

section BlockSplit
open Matrix
variable {K δ : Type*} [RCLike K] [Fintype δ] [MeasurableSpace K] [BorelSpace K]
private noncomputable abbrev iidStd (I : Type*) [Fintype I] := Measure.pi (fun _ : I =>
    gaussianReal 0 1)
private def tailKey {n : ℕ} : GKey n δ → GKey (n + 1) δ :=
  Sum.elim (fun i => .inl i.succ) (fun (p, t) => .inr (⟨(p.val.1.succ, p.val.2.succ),
    Fin.succ_lt_succ_iff.mpr p.2⟩, t))
private def rowKey {n : ℕ} (u : Fin n × δ) : GKey (n + 1) δ := .inr (⟨(0, u.1.succ),
    Fin.succ_pos _⟩, u.2)
private noncomputable def splitKey (n : ℕ) (δ : Type*) : ((Unit ⊕ (Fin n × δ)) ⊕ GKey n δ) ≃ GKey (n
    + 1) δ :=
  Equiv.ofBijective (Sum.elim (Sum.elim (fun _ => .inl 0) rowKey) tailKey) (by
    constructor
    · rintro ((u|⟨i, t⟩)|(i|⟨⟨⟨i, j⟩, h⟩, t⟩)) ((v|⟨k, s⟩)|(k|⟨⟨⟨k, l⟩, h'⟩, s⟩)) he <;>
        simp_all [rowKey, tailKey, eq_comm (a := (0 : Fin (n + 1))), Fin.succ_ne_zero]
    · rintro (i|⟨⟨⟨i, j⟩, h⟩, t⟩)
      · induction i using Fin.cases with
        | zero => exact ⟨.inl (.inl ()), rfl⟩
        | succ i => exact ⟨.inr (.inl i), rfl⟩
      · induction j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ h).elim
        | succ j =>
          induction i using Fin.cases with
          | zero => exact ⟨.inl (.inr (j, t)), rfl⟩
          | succ i => exact ⟨.inr (.inr (⟨(i, j), Fin.succ_lt_succ_iff.mp h⟩, t)), rfl⟩)

private lemma peel_iid (n : ℕ) (δ : Type*) [Fintype δ] :
    MeasurePreserving (fun x : GKey (n + 1) δ → ℝ => ((fun _ : Unit => x (.inl 0), fun u =>
      x (rowKey u)), fun u => x (tailKey u)))
      (iidStd _) (((iidStd Unit).prod (iidStd (Fin n × δ))).prod (iidStd (GKey n δ))) := by
  let e := splitKey n δ
  have h₁ := measurePreserving_piCongrLeft (fun _ : (Unit ⊕ (Fin n × δ)) ⊕ GKey n δ =>
      gaussianReal 0 1) e.symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : (Unit ⊕ (Fin n × δ)) ⊕ GKey n δ =>
      gaussianReal 0 1)
  have h₃ := (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ (Fin n × δ) =>
      gaussianReal 0 1)).prod (MeasurePreserving.id (iidStd (GKey n δ)))
  convert h₃.comp (h₂.comp h₁) using 1
  funext x; apply Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext i <;> simp [e, splitKey,
    Function.comp_def, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, Equiv.ofBijective]

private noncomputable def blockDraw {n : ℕ} (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) (z : GKey n δ → ℝ) :=
    s • packG e z
private lemma blockDraw_mp {n : ℕ} (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) :
    MeasurePreserving (@blockDraw K δ _ n e s) (iidStd _) (gaussianBlock e s) := by
  have hm : Measurable (@blockDraw K δ _ n e s) :=
      (packGL e).continuous_of_finiteDimensional.measurable.const_smul s
  refine ⟨hm, ?_⟩
  unfold gaussianBlock
  rw [← map_pi_eq_stdGaussian, Measure.map_map _ (by fun_prop)]
  · rfl
  · exact ((packGL e).continuous_of_finiteDimensional.measurable.comp (by fun_prop)).const_smul s
private def principalTail {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
    M.submatrix Fin.succ Fin.succ
private def firstColumn {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin n) := M i.succ 0
private noncomputable def rowDraw {n : ℕ} (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) (z : Fin n × δ → ℝ) (i :
    Fin n) :=
  s • star ((Real.sqrt 2)⁻¹ • e (fun t => z (i, t)))
private noncomputable def frontDraw {n : ℕ} (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) (z : (Unit →
    ℝ) × (Fin n × δ → ℝ)) :=
  (s * z.1 (), rowDraw e s z.2)
private noncomputable def frontLaw {n : ℕ} (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) :=
  ((iidStd Unit).prod (iidStd (Fin n × δ))).map (frontDraw e s)
omit [Fintype δ] in
private lemma frontDraw_measurable [Finite δ] (n : ℕ) (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) :
    Measurable (@frontDraw K δ _ n e s) := by
  let := Fintype.ofFinite δ
  refine Measurable.prodMk (by fun_prop) (measurable_pi_iff.mpr fun i => ?_)
  have h : Continuous (fun z : (Unit → ℝ) × (Fin n × δ → ℝ) => fun t => z.2 (i, t)) := by fun_prop
  exact (((continuous_star.comp ((e.toLinearMap.continuous_of_finiteDimensional.comp h).const_smul
    _)).const_smul _)).measurable
private instance frontFinite (n : ℕ) (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) : IsFiniteMeasure (frontLaw (n :=
    n) e s) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
private instance blockProb (n : ℕ) (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) :
    IsProbabilityMeasure (gaussianBlock (n := n) e s) :=
  (blockDraw_mp (n := n) e s).hasLaw.isProbabilityMeasure_iff.mp inferInstance
private lemma split_gaussianBlock (n : ℕ) (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) :
    MeasurePreserving (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) K =>
      ((RCLike.re (M 0 0), firstColumn M), principalTail M)) (gaussianBlock e s)
      ((frontLaw e s).prod (gaussianBlock e s)) := by
  have hme := frontDraw_measurable n e s
  let g := fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) K => ((RCLike.re (M 0 0), firstColumn M),
      principalTail M)
  have hg : Measurable g := by
    refine Measurable.prodMk (Measurable.prodMk (RCLike.reCLM.continuous.measurable.comp
      (by fun_prop)) ?_) ?_
    · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i.succ)
    · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        (measurable_pi_apply j.succ).comp (measurable_pi_apply i.succ)
  have h := ((show MeasurePreserving _ _ (frontLaw (n := n) e s) from ⟨hme, rfl⟩).prod (blockDraw_mp
      (n := n) e s)).comp (peel_iid n δ)
  have he (z : GKey (n + 1) δ → ℝ) : g (blockDraw e s z) =
      (frontDraw e s (fun _ => z (.inl 0), fun u => z (rowKey u)), blockDraw e s (fun u =>
        z (tailKey u))) := by
    dsimp [g, firstColumn, principalTail, frontDraw, blockDraw, rowDraw, packG, tailKey, rowKey,
      Matrix.submatrix]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [RCLike.real_smul_eq_coe_mul]
    · funext i; simp [firstColumn, rowDraw, Fin.succ_pos, RCLike.real_smul_eq_coe_mul]
    · ext i j; rcases lt_trichotomy i j with h|rfl|h <;> simp [*, lt_asymm]
  refine ⟨hg, ?_⟩
  rw [← (blockDraw_mp (n := n + 1) e s).map_eq, Measure.map_map hg (blockDraw_mp e s).measurable]
  exact (congrArg (fun f => (iidStd (GKey (n + 1) δ)).map f) (funext he)).trans h.map_eq
end BlockSplit

section Reduction
open Matrix
variable {K δ : Type*} [RCLike K] [Fintype δ] [MeasurableSpace K] [BorelSpace K]
private noncomputable def firstRotation {n : ℕ} (v : Fin (n + 1) → K) := align v (radialTarget 0 v)
private lemma firstRotation_mp (n : ℕ) (e : (δ → ℝ) ≃ₗ[ℝ] K) (he : ∀ v, ‖e v‖ ^ 2 = ∑ t, v t ^ 2)
    (s : ℝ) :
    MeasurePreserving (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) K =>
      ((RCLike.re (M 0 0), firstColumn M), firstRotation (firstColumn M) * principalTail M *
        (firstRotation (firstColumn M))ᴴ))
      (gaussianBlock e s) ((frontLaw (n := n + 1) e s).prod (gaussianBlock e s)) := by
  have hm : Measurable (@firstRotation K _ n) := by
    let g := fun x : Fin (n + 1) → K => (x, radialTarget 0 x)
    have hg : Measurable g := measurable_id.prodMk (radialTarget_measurable (K := K) 0)
    exact Measurable.comp (g := fun z : (Fin (n + 1) → K) × (Fin (n + 1) → K) => align z.1 z.2)
      (f := g) align_measurable hg
  let T := fun (p : ℝ × (Fin (n + 1) → K)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =>
      firstRotation p.2 * M * (firstRotation p.2)ᴴ
  have hT : Measurable (Function.uncurry T) := by
    have hmat : Measurable (fun z : (ℝ × (Fin (n + 1) → K)) × Matrix (Fin (n + 1))
        (Fin (n + 1)) K => firstRotation z.1.2) := hm.comp measurable_fst.snd
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    change Measurable (fun z : (ℝ × (Fin (n + 1) → K)) × Matrix (Fin (n + 1)) (Fin (n + 1)) K =>
      (firstRotation z.1.2 * z.2 * (firstRotation z.1.2)ᴴ) i j)
    simp only [Matrix.mul_apply, conjTranspose_apply]
    have hs : Measurable (star : K → K) := continuous_star.measurable
    have he (a b : Fin (n + 1)) := (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hmat)
    fun_prop
  have hfiber (p : ℝ × (Fin (n + 1) → K)) :
      MeasurePreserving (T p) (gaussianBlock e s) (gaussianBlock e s) :=
    gaussianBlock_invariant e he s _ (align_property p.2 _ (radialTarget_length 0 _)).1
  exact ((MeasurePreserving.id (frontLaw (n := n + 1) e s)).skew_product hT
    (ae_of_all _ fun p => (hfiber p).map_eq)).comp (split_gaussianBlock (n + 1) e s)

private noncomputable def reducedBlock {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :=
  firstRotation (firstColumn M) * principalTail M * (firstRotation (firstColumn M))ᴴ
private noncomputable def prependCoeff {n : ℕ} (p : (ℝ × (Fin (n + 1) → K)) × (JP n → ℝ)) :
    JP (n + 1) → ℝ :=
  Fin.cons p.1.1 (Fin.cons ‖WithLp.toLp 2 p.1.2‖ p.2)
private noncomputable def reducCoeffs : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) K → JP n → ℝ
  | 0, M => fun _ => RCLike.re (M 0 0)
  | n + 1, M => prependCoeff ((RCLike.re (M 0 0), firstColumn M), reducCoeffs n (reducedBlock M))
private noncomputable def recurLaw (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) : (n : ℕ) → Measure (JP n → ℝ)
  | 0 => (gaussianBlock e s).map (reducCoeffs (K := K) 0)
  | n + 1 => ((frontLaw e s).prod (recurLaw e s n)).map (prependCoeff (K := K))
private lemma prependCoeff_measurable (n : ℕ) : Measurable (@prependCoeff K _ n) := by
  apply measurable_pi_iff.mpr; intro i
  change (Fin (2 * n + 1 + 1 + 1)) at i
  induction i using Fin.cases with
  | zero => exact measurable_fst.fst
  | succ i =>
    induction i using Fin.cases with
    | zero => change Measurable (fun p : (ℝ × (Fin (n + 1) → K)) × (JP n → ℝ) =>
        ‖WithLp.toLp 2 p.1.2‖); fun_prop
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
private theorem tridiagonal_coefficient_law (e : (δ → ℝ) ≃ₗ[ℝ] K) (he : ∀ v, ‖e v‖ ^ 2 = ∑ t,
    v t ^ 2) (s : ℝ) (n : ℕ) :
    MeasurePreserving (reducCoeffs n) (gaussianBlock e s) (recurLaw e s n) := by
  induction n with
  | zero => refine ⟨?_, rfl⟩; dsimp [reducCoeffs]; fun_prop
  | succ n ih =>
    let _ : IsProbabilityMeasure (recurLaw e s n) := ih.hasLaw.isProbabilityMeasure_iff.mp
        inferInstance
    have h := ((MeasurePreserving.id (frontLaw (n := n + 1) e s)).prod ih).comp (firstRotation_mp n
        e he s)
    exact (show MeasurePreserving _ _ (recurLaw e s (n + 1)) from ⟨prependCoeff_measurable n,
      rfl⟩).comp h
end Reduction

section FrontMarginals
open Matrix
variable {K δ : Type*} [RCLike K] [Fintype δ] [MeasurableSpace K] [BorelSpace K]
private lemma stdCoord_mp (s : ℝ) : MeasurePreserving (fun z : Unit → ℝ => s * z ()) (iidStd Unit)
    (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) := by
  have h := measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
  refine (show MeasurePreserving (fun t : ℝ => s * t) (gaussianReal 0 1) _ from ⟨by fun_prop,
    ?_⟩).comp h
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]; exact congrArg (gaussianReal 0)
    (NNReal.eq rfl)
omit [MeasurableSpace K] [BorelSpace K] in
private lemma rowDraw_law {n : ℕ} [Nonempty (Fin n)] [Nonempty δ] (e : (δ → ℝ) ≃ₗ[ℝ] K)
    (he : ∀ v, ‖e v‖ ^ 2 = ∑ t, v t ^ 2) (s : ℝ) (hs : 0 < s) :
    MeasurePreserving (fun z : Fin n × δ → ℝ => ‖WithLp.toLp 2 (rowDraw e s z)‖) (iidStd _)
      (volume.withDensity (chiDensity ((Fintype.card (Fin n × δ) : ℝ) / 2)
        ((1 / 2) / (s ^ 2 / 2)))) := by
  let I := Fin n × δ
  have hi : iIndepFun (fun i : I => fun z : I → ℝ => z i) (iidStd I) := iIndepFun_pi (X := fun _ =>
      id) fun _ => measurable_id.aemeasurable
  have hl (i : I) : HasLaw (fun z : I → ℝ => z i) (gaussianReal 0 1) (iidStd I) :=
      (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).hasLaw
  have h := radius_law (fun i : I => fun z : I → ℝ => z i) hi hl (c := s ^ 2 / 2) (by positivity)
  have eq : (fun z : I → ℝ => ‖WithLp.toLp 2 (rowDraw e s z)‖) = fun z => Real.sqrt (s ^ 2 / 2 * ∑
      i, z i ^ 2) := by
    funext z; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; congr 1
    dsimp only [I] at z ⊢
    simp only [rowDraw, norm_smul, norm_star, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤2), he, Fintype.sum_prod_type, Finset.mul_sum,
      div_eq_mul_inv, mul_assoc]
  rw [eq]; exact h.measurePreserving (by fun_prop)
private lemma first_pair_law {n : ℕ} [Nonempty (Fin n)] [Nonempty δ] (e : (δ → ℝ) ≃ₗ[ℝ] K)
    (he : ∀ v, ‖e v‖ ^ 2 = ∑ t, v t ^ 2) (s : ℝ) (hs : 0 < s) :
    MeasurePreserving (fun p : ℝ × (Fin n → K) => (p.1, ‖WithLp.toLp 2 p.2‖)) (frontLaw e s)
      ((gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩).prod (volume.withDensity (chiDensity ((Fintype.card
        (Fin n × δ) : ℝ) / 2) ((1 / 2) / (s ^ 2 / 2))))) := by
  have h := (stdCoord_mp s).prod (rowDraw_law (n := n) e he s hs)
  have hm := frontDraw_measurable n e s
  refine ⟨by fun_prop, ?_⟩
  rw [frontLaw, Measure.map_map (by fun_prop) hm]; exact h.map_eq
end FrontMarginals

section EnsembleLaw
open Matrix
variable {K δ : Type*} [RCLike K] [Fintype δ] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
private noncomputable def rawEntry (e : (δ → ℝ) ≃ₗ[ℝ] K) (M : Matrix (Fin n) (Fin n) K) : GKey n δ →
    ℝ :=
  Sum.elim (fun i => RCLike.re (M i i)) (fun (p, t) => e.symm (M p.val.1 p.val.2) t)
private noncomputable def entryScale (s : ℝ) : GKey n δ → ℝ := Sum.elim (fun _ => s) (fun _ =>
    s / Real.sqrt 2)
private theorem blockLaw_of_entries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : (δ → ℝ) ≃ₗ[ℝ] K) (s : ℝ) (hs : 0 < s) (M : Ω → Matrix (Fin n) (Fin n) K) (hM : ∀ ω,
      (M ω).IsHermitian)
    (hi : iIndepFun (fun k ω => rawEntry e (M ω) k) P) (hl : ∀ k, HasLaw (fun ω =>
      rawEntry e (M ω) k)
      (gaussianReal 0 ⟨(entryScale s k) ^ 2, sq_nonneg _⟩) P) : HasLaw M (gaussianBlock e s) P := by
  let σ := @entryScale δ n s
  let Z := fun k ω => rawEntry e (M ω) k / σ k
  have hσ (k : GKey n δ) : 0 < σ k := by cases k <;> dsimp [σ, entryScale] <;> positivity
  have h₁ (k : GKey n δ) : HasLaw (fun x : ℝ => x / σ k) (gaussianReal 0 1)
      (gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg _⟩) := by
    refine ⟨(measurable_id.div_const _).aemeasurable, ?_⟩
    let w : ℝ≥0 := ⟨(σ k) ^ 2, sq_nonneg _⟩
    change (gaussianReal 0 w).map (fun x => x / σ k) = gaussianReal 0 1
    rw [gaussianReal_map_div_const, zero_div]; congr 1
    apply NNReal.eq; change (σ k) ^ 2 / (σ k) ^ 2 = 1; exact div_self (pow_ne_zero _ (hσ k).ne')
  have hp := (hi.comp (fun k x => x / σ k) (fun k => measurable_id.div_const _)).hasLaw_pi (fun k =>
      (h₁ k).comp (hl k))
  have heq (ω) : blockDraw e s (fun k => Z k ω) = M ω := by
    conv_rhs => rw [← pack_unpackG e (M ω) (hM ω)]
    change s • packGL e (fun k => rawEntry e (M ω) k / σ k) = packGL e (unpackG e (M ω))
    rw [← map_smul]; congr 1; funext k; rcases k with i|⟨p, t⟩ <;>
      simp [rawEntry, σ, entryScale, unpackG, hs.ne', div_eq_mul_inv, mul_comm, mul_assoc]
  exact (funext heq) ▸ ((blockDraw_mp e s).hasLaw.comp hp)
private noncomputable def realAxis : (Unit → ℝ) ≃ₗ[ℝ] ℝ where
  toFun x := x ()
  invFun x := fun _ => x
  left_inv x := by funext i; cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private noncomputable def complexAxes : (Bool → ℝ) ≃ₗ[ℝ] ℂ where
  toFun x := ⟨x false, x true⟩
  invFun z := fun b => if b then z.im else z.re
  left_inv x := by funext b; cases b <;> rfl
  right_inv z := rfl
  map_add' _ _ := rfl
  map_smul' c x := by apply Complex.ext <;> simp
private lemma realAxis_energy (x : Unit → ℝ) : ‖realAxis x‖ ^ 2 = ∑ i, x i ^ 2 := by simp [realAxis,
    sq_abs]
private lemma complexAxes_energy (x : Bool → ℝ) : ‖complexAxes x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [Complex.sq_norm]; simp [complexAxes, Complex.normSq_apply, sq, add_comm]
end EnsembleLaw

section SpectralFactors
open Matrix
private lemma spectral_trace_sq {n : ℕ} {x : JP n → ℝ} {l q : Fin (n + 1) → ℝ} (h :
    spectralRel x l q) :
    ((jacobi x) ^ 2).trace = ∑ i, l i ^ 2 := by
  obtain ⟨U, hU, hT, -⟩ := h
  have h := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => Uᵀ * M) hT
  have ht : jacobi x = Uᵀ * (diagonal l * U) := by simpa only [← Matrix.mul_assoc, hU,
      one_mul] using h
  have hu' := mul_eq_one_comm.mp hU
  rw [ht, sq]; calc
    _ = (Uᵀ * (diagonal l * (U * Uᵀ) * diagonal l) * U).trace := by simp only [Matrix.mul_assoc]
    _ = ∑ i, l i ^ 2 := by rw [hu', Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu',
      one_mul, diagonal_mul_diagonal, trace_diagonal]; simp [sq]
end SpectralFactors

section CoefficientProduct
private noncomputable def scalarLaw (s : ℝ) := gaussianReal 0 ⟨s ^ 2, sq_nonneg _⟩
private noncomputable def radialLaw (D n : ℕ) (s : ℝ) := volume.withDensity (chiDensity ((n * D :
    ℕ) / 2) ((1 / 2) / (s ^ 2 / 2)))
private noncomputable def coeffProduct (D : ℕ) (s : ℝ) : (n : ℕ) → Measure (JP n → ℝ)
  | 0 => (scalarLaw s).map (fun a _ => a)
  | n + 1 => (((scalarLaw s).prod (radialLaw D (n + 1) s)).prod (coeffProduct D s n)).map
      (fun p => Fin.cons p.1.1 (Fin.cons p.1.2 p.2))
private theorem coefficient_product_law {K δ : Type*} [RCLike K] [Fintype δ] [Nonempty δ]
    [MeasurableSpace K] [BorelSpace K]
    (e : (δ → ℝ) ≃ₗ[ℝ] K) (he : ∀ v, ‖e v‖ ^ 2 = ∑ t, v t ^ 2) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    recurLaw e s n = coeffProduct (Fintype.card δ) s n := by
  induction n with
  | zero =>
    have had : MeasurePreserving (fun z : GKey 1 δ → ℝ => s * z (.inl 0)) (iidStd _)
        (scalarLaw s) := by
      have h := measurePreserving_eval (fun _ : GKey 1 δ => gaussianReal 0 1) (.inl 0)
      refine (show MeasurePreserving (fun t : ℝ => s * t) (gaussianReal 0 1) _ from ⟨by fun_prop,
        ?_⟩).comp h
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; exact congrArg (gaussianReal 0)
        (NNReal.eq rfl)
    rw [recurLaw, coeffProduct, ← (blockDraw_mp (n := 1) e s).map_eq, ← had.map_eq,
      Measure.map_map (tridiagonal_coefficient_law e he s 0).measurable (blockDraw_mp e
        s).measurable, Measure.map_map (by fun_prop) had.measurable]
    congr 1; funext z i; simp [reducCoeffs, blockDraw, packG, RCLike.real_smul_eq_coe_mul]
  | succ n ih =>
    let _ : IsProbabilityMeasure (recurLaw e s n) := (tridiagonal_coefficient_law e he s
        n).hasLaw.isProbabilityMeasure_iff.mp inferInstance
    have hh : MeasurePreserving (fun p : ℝ × (Fin (n + 1) → K) => (p.1, ‖WithLp.toLp 2 p.2‖))
        (frontLaw e s)
        ((scalarLaw s).prod (radialLaw (Fintype.card δ) (n + 1) s)) := by
      simpa only [scalarLaw, radialLaw, Fintype.card_prod, Fintype.card_fin] using first_pair_law (n
        := n + 1) e he s hs
    have h := hh.prod (MeasurePreserving.id (recurLaw e s n))
    let f := fun p : (ℝ × ℝ) × (JP n → ℝ) => (Fin.cons p.1.1 (Fin.cons p.1.2 p.2) : JP (n + 1) → ℝ)
    have hf : Measurable f := by
      apply measurable_pi_iff.mpr; intro i; change Fin (2 * n + 1 + 1 + 1) at i
      induction i using Fin.cases with
      | zero => exact measurable_fst.fst
      | succ i => induction i using Fin.cases with
                  | zero => exact measurable_fst.snd
                  | succ j => exact (measurable_pi_apply j).comp measurable_snd
    change _ = (((scalarLaw s).prod (radialLaw _ (n + 1) s)).prod (coeffProduct _ s n)).map f
    rw [← ih]
    rw [← h.map_eq, Measure.map_map hf h.measurable]; rfl
end CoefficientProduct

section Similarity
open Matrix
variable {K : Type*} [RCLike K]
private def liftBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1))
    (Fin (n + 1)) K :=
  of (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (A i)))
private lemma lift_unitary {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ha : Aᴴ * A = 1) :
    (liftBlock A)ᴴ * liftBlock A = 1 := by
  ext i j
  induction i using Fin.cases with
  | zero => induction j using Fin.cases <;>
      simp [liftBlock, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
        eq_comm (a := (0 : Fin (n + 1)))]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [liftBlock, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply]
    | succ j =>
      have eq := congrArg (fun B : Matrix (Fin n) (Fin n) K => B i j) ha
      simpa [liftBlock, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, Matrix.one_apply]
        using eq
private lemma lift_conj_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin (n + 1))
    (Fin (n + 1)) K) :
    let B := liftBlock A * M * (liftBlock A)ᴴ
    B 0 0 = M 0 0 ∧ (∀ i, B i.succ 0 = (A *ᵥ firstColumn M) i) ∧
      ∀ i j, B i.succ j.succ = (A * principalTail M * Aᴴ) i j := by
  dsimp only
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩ <;> simp [liftBlock, Matrix.mul_apply, Fin.sum_univ_succ,
    conjTranspose_apply, Matrix.mulVec, dotProduct, firstColumn, principalTail, Matrix.submatrix]
private noncomputable def jacobiK {n : ℕ} (x : JP n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (jacobi x).map (algebraMap ℝ K)
private lemma jacobi_succ_entries {n : ℕ} (a : ℝ) (v : Fin (n + 1) → K) (x : JP n → ℝ) :
    let T := jacobiK (K := K) (prependCoeff ((a, v), x))
    T 0 0 = (a : K) ∧ (∀ i : Fin (n + 1), T i.succ 0 = (Pi.single 0 (‖WithLp.toLp 2 v‖ : K) :
      Fin (n + 1) → K) i) ∧
      ∀ i j : Fin (n + 1), T i.succ j.succ = jacobiK x i j := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rfl
  · induction i using Fin.cases with
    | zero =>
      rw [Pi.single_eq_same]; rfl
    | succ i => simp [jacobiK, jacobi, Fin.succ_ne_zero, Pi.single_eq_of_ne]
  · change (algebraMap ℝ K) (jacobi (prependCoeff ((a, v), x)) i.succ j.succ) = (algebraMap ℝ K)
      (jacobi x i j)
    congr 1; simp only [jacobi, of_apply, Fin.val_succ, Nat.succ_le_succ_iff]; split_ifs with h
      <;> try omega
    · let k : JP n := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
      have eq : (⟨i.val + 1 + (j.val + 1), by have := i.isLt; have := j.isLt; omega⟩ : JP (n + 1)) =
          k.succ.succ := Fin.ext (by dsimp [k]; omega)
      rw [eq]; rfl
    · rfl
private lemma tridiagonal_similarity (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hm :
    M.IsHermitian) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) K, Uᴴ * U = 1 ∧
      (∀ i, U i 0 = (Pi.single 0 (1:K) : Fin (n + 1) → K) i) ∧ U * M * Uᴴ =
        jacobiK (reducCoeffs n M) := by
  induction n with
  | zero =>
    have hi (i : Fin (0 + 1)) : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    refine ⟨1, by simp, fun i => by rw [hi i]; simp, ?_⟩
    ext i j; rw [hi i, hi j]; simp only [one_mul, conjTranspose_one, mul_one]
    exact (RCLike.conj_eq_iff_re.mp (hm.apply 0 0)).symm
  | succ n ih =>
    let v := firstColumn M
    let R := firstRotation v
    have hr := align_property v _ (radialTarget_length 0 v)
    have hr₁ : Rᴴ * R = 1 := hr.1
    have hr₂ : R *ᵥ v = Pi.single 0 (‖WithLp.toLp 2 v‖ : K) := hr.2
    have ht : (principalTail M).IsHermitian := hm.submatrix _
    have hb : (reducedBlock M).IsHermitian := by
      change (R * principalTail M * Rᴴ)ᴴ = R * principalTail M * Rᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ht.eq,
        Matrix.mul_assoc]
    obtain ⟨V, hV, h0, hJ⟩ := ih _ hb
    let A := V * R
    have ha : Aᴴ * A = 1 := by dsimp only [A]; rw [conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᴴ, hV, one_mul, hr₁]
    let U := liftBlock A
    have he := lift_conj_entries A M
    have hj := jacobi_succ_entries (RCLike.re (M 0 0)) v (reducCoeffs n (reducedBlock M))
    have hrow (i : Fin (n + 1)) : (A *ᵥ v) i = (Pi.single 0 (‖WithLp.toLp 2 v‖ : K) : Fin (n + 1) →
        K) i := by
      dsimp only [A]; rw [← Matrix.mulVec_mulVec, hr₂]; simp [Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_ite, h0]
    have htail : A * principalTail M * Aᴴ = jacobiK (reducCoeffs n (reducedBlock M)) := by
      rw [← hJ]; dsimp only [A, reducedBlock, R,
        v]; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have htop : (U * M * Uᴴ).IsHermitian := by
      change (U * M * Uᴴ)ᴴ = _
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hm.eq, Matrix.mul_assoc]
    have hsym : (jacobiK (K := K) (reducCoeffs (n + 1) M)).IsHermitian := by
      ext i j; simp [jacobiK, conjTranspose_apply, (jacobi_symm _).apply]
    have hcol (i : Fin (n + 1)) : (U * M * Uᴴ) i.succ 0 = jacobiK (reducCoeffs (n + 1) M) i.succ 0
        := (he.2.1 i).trans ((hrow i).trans (hj.2.1 i).symm)
    refine ⟨U, lift_unitary _ ha, fun i => ?_, ?_⟩
    · induction i using Fin.cases <;> simp [U, liftBlock]
    · ext i j; induction i using Fin.cases with
      | zero => induction j using Fin.cases with
                | zero => exact he.1.trans ((RCLike.conj_eq_iff_re.mp (hm.apply 0 0)).symm.trans
                    hj.1.symm)
                | succ j => rw [← htop.apply 0 j.succ, ← hsym.apply 0 j.succ, hcol]
      | succ i => induction j using Fin.cases with
                  | zero => exact hcol i
                  | succ j => exact (he.2.2 i j).trans ((congrArg (fun B : Matrix _ _ K =>
                      B i j) htail).trans (hj.2.2 i j).symm)
end Similarity

section EnsembleLaw
open Matrix
variable {n : ℕ}
private theorem gue_block_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hN : 0 < n) (H : Ω → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ ω, (H ω).IsHermitian)
    (hi : iIndepFun (gueCoordinate H) P) (hl : ∀ q, HasLaw (gueCoordinate H q) (gaussianReal 0
      (match q with | .inl _ => 1 / (n : ℝ≥0) | .inr _ => 1 / (2 * (n : ℝ≥0)))) P) :
    HasLaw H (gaussianBlock complexAxes (Real.sqrt (1 / (n : ℝ)))) P := by
  let s := Real.sqrt (1 / (n : ℝ))
  have hc (k) (ω) : rawEntry complexAxes (H ω) k = gueCoordinate H k ω := by
    rcases k with i|⟨p, t⟩
    · rfl
    · cases t <;> rfl
  apply blockLaw_of_entries P complexAxes s (by dsimp [s]; positivity) H hH
  · simpa only [hc] using hi
  · intro k; simp_rw [hc]; convert hl k using 2
    rcases k with i|⟨p, t⟩ <;> apply congrArg (gaussianReal 0) <;> apply NNReal.eq
    · change Real.sqrt (1 / (n : ℝ)) ^ 2 = ((1 / (n : ℝ≥0) : ℝ≥0) : ℝ)
      rw [Real.sq_sqrt (by positivity)]; norm_cast
    · change (Real.sqrt (1 / (n : ℝ)) / Real.sqrt 2) ^ 2 = ((1 / (2 * (n : ℝ≥0)):ℝ≥0):ℝ)
      push_cast; rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; ring
end EnsembleLaw

section RealEnsemble
private lemma goe_block_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ}
    (hn : 0 < N) (Z : ℕ → ℕ → Ω → ℝ)
    (hi : iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} => Z p.1.1 p.1.2) P)
    (hl : ∀ p : {p : Fin N × Fin N // p.1 ≤ p.2}, HasLaw (Z p.1.1 p.1.2) (gaussianReal 0 (if p.1.1 =
      p.1.2 then 2 else 1)) P) :
    HasLaw (wignerMatrixReal Z N) (gaussianBlock realAxis (Real.sqrt (2 / (N : ℝ)))) P := by
  let s := Real.sqrt (2 / (N : ℝ)); let d := Real.sqrt (N : ℝ)
  let key : GKey N Unit → {p : Fin N × Fin N // p.1 ≤ p.2} := Sum.elim (fun i => ⟨(i, i), le_rfl⟩)
      (fun (p, _) => ⟨p.val, p.2.le⟩)
  have hk : Function.Injective key := by
    rintro (i|⟨⟨⟨i, j⟩, h⟩, u⟩) (k|⟨⟨⟨k, l⟩, h'⟩, w⟩) he <;> simp [key] at he ⊢ <;> grind
  have heq (k) (ω) : rawEntry realAxis (wignerMatrixReal Z N ω) k = Z (key k).val.1 (key k).val.2 ω
      / d := by
    rcases k with i|⟨p, u⟩
    · simp [rawEntry, realAxis, wignerMatrixReal, key, d]
    · have hp : p.val.1.val ≤ p.val.2.val := p.2.le
      simp [rawEntry, realAxis, wignerMatrixReal, key, d, min_eq_left hp, max_eq_right hp]
  have hM (ω) : (wignerMatrixReal Z N ω).IsHermitian :=
      by ext i j; simp [Matrix.conjTranspose_apply, wignerMatrixReal, min_comm, max_comm]
  apply blockLaw_of_entries P realAxis s (by dsimp [s]; positivity) _ hM
  · simpa only [heq, Function.comp_def] using (hi.precomp hk).comp (fun _ t => t / d) (fun _ =>
      measurable_id.div_const _)
  · intro k; simp_rw [heq]
    apply HasLaw.comp (Y := fun x : ℝ => x / d) _ (hl (key k))
    refine ⟨by fun_prop, ?_⟩; rw [gaussianReal_map_div_const, zero_div]; congr 1; apply NNReal.eq
    rcases k with i|⟨p, u⟩
    · change ((if i = i then (2 : ℝ≥0) else 1 : ℝ≥0):ℝ) / (Real.sqrt (N : ℝ)) ^ 2 =
        Real.sqrt (2 / (N : ℝ)) ^ 2
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; simp
    · change ((if p.val.1 = p.val.2 then (2 : ℝ≥0) else 1 : ℝ≥0):ℝ) / (Real.sqrt (N : ℝ)) ^ 2 =
        (Real.sqrt (2 / (N : ℝ)) / Real.sqrt 2) ^ 2
      rw [ite_eq_right p.2.ne, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by norm_num)]; push_cast; ring
end RealEnsemble

section WeightMarginal
open Set
private lemma spectral_weight_integral_first (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ t in {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ ∑ i, z i < 1},
      ENNReal.ofReal (∏ i : Fin (n + 1), ((Fin.cons (1 - ∑ j, t j) t : Fin (n + 1) →
        ℝ) i) ^ (β / 2-1)) =
    ENNReal.ofReal (Real.Gamma (β / 2) ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * (β / 2))) := by
  rw [← spectral_weight_integral n hβ]; apply lintegral_congr; intro t
  congr 1; rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (f := fun i => simplexCompletion t i ^ _)]
  simp [simplexCompletion, mul_comm]
private lemma spectral_marginal {n : ℕ} {β : ℝ} (hβ : 0 < β) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf :
    Measurable f) :
    (∫⁻ p in strictWeylChamber (n + 1) ×ˢ {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ ∑ i, z i < 1},
      f p.1 * ENNReal.ofReal (∏ i : Fin (n + 1), ((Fin.cons (1 - ∑ j, p.2 j) p.2 : Fin (n + 1) →
        ℝ) i) ^ (β / 2-1))) =
    (∫⁻ l in strictWeylChamber (n + 1), f l) * ENNReal.ofReal (Real.Gamma (β / 2) ^ (n + 1) /
      Real.Gamma ((n + 1 : ℕ) * (β / 2))) := by
  let g (t : Fin n → ℝ) := ENNReal.ofReal (∏ i : Fin (n + 1), ((Fin.cons (1 - ∑ j, t j) t :
      Fin (n + 1) → ℝ) i) ^ (β / 2-1))
  have hg : Measurable g := by
    dsimp only [g]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    fun_prop
  change ∫⁻ (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) in _, f p.1 * g p.2 = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul hf.aemeasurable
    hg.aemeasurable, spectral_weight_integral_first n hβ]
end WeightMarginal

section SpectralFactors
open Matrix
private lemma spectral_vandermonde_factor {n : ℕ} {x : JP n → ℝ} {l q : Fin (n + 1) → ℝ}
    (hx : posJacobi x) (hl : StrictMono l) (hq : ∀ i, 0 < q i) (h : spectralRel x l q) (β : ℝ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, jacB x j) ^ β =
      (∏ i, q i ^ (β / 2)) * (∏ i, ∏ j ∈ Finset.Ioi i, (l j-l i) ^ β) := by
  obtain ⟨U, hu, ht, h0⟩ := h
  have hd := congrArg Matrix.det hu; simp only [det_mul, det_transpose, det_one] at hd
  have hd' : |U.det| = 1 := by rcases mul_self_eq_one_iff.mp hd with e|e <;> simp [e]
  have he := jacobi_vandermonde _ U (jacobi_band x) (jacB x) (jacB_at x) l ht hd'
  have hP : 0 ≤ ∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, jacB x j :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      (jacB_pos hx (by have := i.isLt; have := Finset.mem_range.mp hj; omega)).le
  have hV (i : Fin (n + 1)) : 0 ≤ ∏ j ∈ Finset.Ioi i, (l j - l i) := Finset.prod_nonneg fun j hj =>
      (sub_pos.mpr (hl (Finset.mem_Ioi.mp hj))).le
  simp only [h0, abs_of_nonneg hP, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
    Real.sqrt_nonneg (q i)), abs_of_nonneg (Finset.prod_nonneg (fun i _ => hV i))] at he
  rw [he, Real.mul_rpow (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _) (Finset.prod_nonneg
    (fun i _ => hV i))]
  rw [← Real.finsetProd_rpow Finset.univ (fun i => Real.sqrt (q i))
      (fun _ _ => Real.sqrt_nonneg _),
    ← Real.finsetProd_rpow Finset.univ (fun i => ∏ j ∈ Finset.Ioi i, (l j - l i))
      (fun i _ => hV i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hq i).le]
    congr 1
    ring
  · apply Finset.prod_congr rfl
    intro i _
    rw [← Real.finsetProd_rpow (Finset.Ioi i) (fun j => l j - l i)
      (fun j hj => (sub_pos.mpr (hl (Finset.mem_Ioi.mp hj))).le)]
end SpectralFactors

section ProductCoordinates

private noncomputable def scalarPdf (s : ℝ) := gaussianPDF 0 ⟨s ^ 2, sq_nonneg _⟩

private noncomputable def radiusPdf (D m : ℕ) (s : ℝ) :=
  chiDensity ((m * D : ℕ) / 2) ((1 / 2) / (s ^ 2 / 2))

private noncomputable def productPdf (D : ℕ) (s : ℝ) {n : ℕ} (x : JP n → ℝ) :=
  (∏ i : Fin (n + 1), scalarPdf s (x (nodeKey i))) *
    ∏ j : Fin n, radiusPdf D (n - j.val) s (x (massKey j))

private lemma measurable_radiusPdf (D m : ℕ) (s : ℝ) : Measurable (radiusPdf D m s) := by
  unfold radiusPdf chiDensity
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

private lemma measurable_productPdf (D : ℕ) (s : ℝ) (n : ℕ) :
    Measurable (@productPdf D s n) := by
  unfold productPdf
  exact (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF _ _).comp
    (measurable_pi_apply _)).mul (Finset.measurable_prod _ fun j _ =>
      (measurable_radiusPdf _ _ _).comp (measurable_pi_apply _))

private noncomputable def splitCoeff (n : ℕ) :
    (JP (n + 1) → ℝ) ≃ᵐ (ℝ × ℝ) × (JP n → ℝ) :=
  let e (k : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  ((e (2 * n + 2)).trans ((MeasurableEquiv.refl ℝ).prodCongr (e (2 * n + 1)))).trans
    MeasurableEquiv.prodAssoc.symm

private lemma splitCoeff_volume (n : ℕ) : MeasurePreserving (splitCoeff n) volume volume := by
  let h (k : ℕ) := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hA : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × (JP n → ℝ) ≃ᵐ ℝ × ℝ × (JP n → ℝ)) volume volume := by
    exact volume_preserving_prodAssoc
  exact (hA.symm _).comp
    (((MeasurePreserving.id (volume : Measure ℝ)).prod (h (2 * n + 1))).comp (h (2 * n + 2)))

private lemma splitCoeff_inv (n : ℕ) (p : (ℝ × ℝ) × (JP n → ℝ)) :
    (splitCoeff n).symm p = Fin.cons p.1.1 (Fin.cons p.1.2 p.2) := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*n+2+1) => ℝ) 0).symm
    (p.1.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*n+1+1) => ℝ) 0).symm
      (p.1.2, p.2)) = _
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

private lemma productPdf_cons (D : ℕ) (s a b : ℝ) {n : ℕ} (x : JP n → ℝ) :
    productPdf D s (n := n + 1) (Fin.cons a (Fin.cons b x)) =
      (scalarPdf s a * radiusPdf D (n + 1) s b) * productPdf D s x := by
  have hn (i : Fin (n + 1)) : nodeKey i.succ = (nodeKey i).succ.succ := Fin.ext (by
    simp [nodeKey]; omega)
  have hm (j : Fin n) : massKey j.succ = (massKey j).succ.succ := Fin.ext (by
    simp [massKey]; omega)
  unfold productPdf
  rw [Fin.prod_univ_succ (f := fun i => scalarPdf s _),
    Fin.prod_univ_succ (f := fun j => radiusPdf D _ s _)]
  simp only [hn, hm, Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
    Fin.val_zero, Nat.sub_zero]
  change (scalarPdf s a * _) * (radiusPdf D (n + 1) s b * _) = _
  ring

private lemma coeffProduct_density (D : ℕ) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    coeffProduct D s n = volume.withDensity (productPdf D s) := by
  have hvar : (⟨s ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hs).ne' (congrArg NNReal.toReal h)
  have ha : scalarLaw s = volume.withDensity (scalarPdf s) := gaussianReal_of_var_ne_zero 0 hvar
  induction n with
  | zero =>
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he := (volume_preserving_funUnique (Fin 1) ℝ).symm e
    change (scalarLaw s).map e.symm = _
    rw [ha, MetaMathlibExt.map_withDensity_measurableEquiv, he.map_eq]
    congr 1; funext x; simp [productPdf, e, MeasurableEquiv.funUnique, nodeKey]
  | succ n ih =>
    let e := splitCoeff n
    have he := (splitCoeff_volume n).symm e
    have hcons : (fun p : (ℝ × ℝ) × (JP n → ℝ) => Fin.cons p.1.1 (Fin.cons p.1.2 p.2)) =
        ⇑e.symm := funext fun p => (splitCoeff_inv n p).symm
    rw [coeffProduct, hcons, ih, ha]
    change (((volume.withDensity (scalarPdf s)).prod
      (volume.withDensity (radiusPdf D (n + 1) s))).prod
      (volume.withDensity (@productPdf D s n))).map e.symm = _
    have hms : Measurable (scalarPdf s) := measurable_gaussianPDF _ _
    rw [prod_withDensity hms (measurable_radiusPdf D (n+1) s),
      prod_withDensity _ (measurable_productPdf _ _ _), ← Measure.volume_eq_prod,
      ← Measure.volume_eq_prod, MetaMathlibExt.map_withDensity_measurableEquiv, he.map_eq]
    · congr 1; funext x
      obtain ⟨p, rfl⟩ := e.symm.surjective x
      simp only [MeasurableEquiv.symm_symm, Function.comp_apply, e.apply_symm_apply]
      rw [show e.symm p = _ from splitCoeff_inv n p, productPdf_cons]
    · exact (hms.comp measurable_fst).mul
        ((measurable_radiusPdf _ _ _).comp measurable_snd)

private lemma subdiag_coord {n : ℕ} (x : JP n → ℝ) (j : Fin n) :
    jacB x j.val = x (massKey j) := by
  rw [← jacB_at]; simp [jacobi, massKey, two_mul, add_assoc, add_comm, add_left_comm]

private lemma productPdf_off {n : ℕ} (x : JP n → ℝ) (h : ¬ posJacobi x) (D : ℕ) (s : ℝ) :
    productPdf D s x = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp h
  rw [jacB_at, subdiag_coord] at hj
  unfold productPdf
  rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
  unfold radiusPdf chiDensity
  rw [Set.indicator_of_notMem (show x (massKey j) ∉ Set.Ioi 0 from hj)]

end ProductCoordinates

section OrderedTransfer
open Matrix Set Polynomial

private lemma charpoly_unitary {K : Type*} [RCLike K] {N : ℕ}
    (A U : Matrix (Fin N) (Fin N) K) (hu : Uᴴ * U = 1) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hu, one_mul]

private lemma spectral_charpoly {n : ℕ} {x : JP n → ℝ} {l q : Fin (n + 1) → ℝ}
    (h : spectralRel x l q) : (jacobi x).charpoly = (diagonal l).charpoly := by
  obtain ⟨U, hu, ht, _⟩ := h
  have he : U * jacobi x * Uᵀ = diagonal l := by rw [ht, Matrix.mul_assoc, mul_eq_one_comm.mp hu,
    Matrix.mul_one]
  rw [← he]
  exact (charpoly_unitary _ U hu).symm

private lemma charpoly_reduction {K : Type*} [RCLike K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hM : M.IsHermitian) :
    M.charpoly = ((jacobi (reducCoeffs n M)).charpoly).map (algebraMap ℝ K) := by
  obtain ⟨U, hu, _, ht⟩ := tridiagonal_similarity n M hM
  rw [← charpoly_unitary M U hu, ht, jacobiK, Matrix.charpoly_map]

private lemma ordered_of_charpoly {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (l : Fin N → ℝ) (hl : StrictMono l)
    (hc : M.charpoly = (diagonal (fun i => (l i : ℂ))).charpoly) :
    increasingEigenvalues hM = l := by
  classical
  have he := hM.charpoly_eq.symm.trans hc
  have hr (i : Fin N) : ∃ j, increasingEigenvalues hM j = l i := by
    have ev := congrArg (Polynomial.eval (l i : ℂ)) he
    simp only [charpoly_diagonal, eval_prod, eval_sub, eval_X, eval_C] at ev
    have hz : (∏ j, ((l i : ℂ) - l j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz, Finset.prod_eq_zero_iff] at ev
    obtain ⟨j, _, hj⟩ := ev
    have hj' := Complex.ofReal_injective (sub_eq_zero.mp hj).symm
    obtain ⟨k, hk⟩ : ∃ k, hM.eigenvalues j = hM.eigenvalues₀ k := ⟨_, rfl⟩
    refine ⟨(Fin.cast (Fintype.card_fin N) k).rev, ?_⟩
    simpa [increasingEigenvalues] using hk.symm.trans hj'
  choose r hr using hr
  have hi : Function.Injective r := fun i j hij => hl.injective (by rw [← hr i, hij, hr j])
  have hs := Finite.surjective_of_injective hi
  have hinj : Function.Injective (increasingEigenvalues hM) := by
    intro i j
    obtain ⟨a, rfl⟩ := hs i
    obtain ⟨b, rfl⟩ := hs j
    intro eq
    exact congrArg r (hl.injective (by simpa only [hr] using eq))
  have hm : StrictMono (increasingEigenvalues hM) := fun _ _ hij =>
    (increasingEigenvalues_monotone hM hij.le).lt_of_ne (hinj.ne hij.ne)
  exact (sorted_eq_of_range hl hm fun i => ⟨r i, (hr i).symm⟩).symm

private lemma exists_nodeReader (n : ℕ) : ∃ f : (JP n → ℝ) → Fin (n + 1) → ℝ,
    Measurable f ∧ ∀ v ∈ specDomain n, f (specInv v) = freeNodes v := by
  let S := specDomain n
  let g (v : S) := specInv v.val
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    (fun v hv => (specInv_cd hv).continuousAt.continuousWithinAt)
  have hi : Function.Injective g := fun a b h => Subtype.ext ((spectral_bijOn n).injOn a.2 b.2 h)
  let : PolishSpace S := (open_specDomain n).polishSpace
  have he := hg.measurableEmbedding hi
  let k (v : S) := freeNodes v.val
  have hk : Measurable k := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (nodeKey i)).comp measurable_subtype_coe
  refine ⟨Function.extend g k 0, he.measurable_extend hk (measurable_const (a := 0)),
    fun v hv => ?_⟩
  exact hi.extend_apply _ _ (⟨v, hv⟩ : S)

end OrderedTransfer

section JointFactors
open Matrix

private lemma jacobi_energy {n : ℕ} (x : JP n → ℝ) :
    ((jacobi x) ^ 2).trace = (∑ i, x (nodeKey i) ^ 2) + 2 * ∑ j, x (massKey j) ^ 2 := by
  classical
  let T := jacobi x
  let e (j : Fin n) : Upper (n + 1) := ⟨(j.castSucc, j.succ), Fin.castSucc_lt_succ⟩
  have hi : Function.Injective e := fun i j h => Fin.succ_injective _
    (congrArg (fun p : Upper (n + 1) => p.val.2) h)
  have hdiag (i : Fin (n + 1)) : T i i = x (nodeKey i) := by simp [T, jacobi, nodeKey, two_mul]
  have hsym (i j) : T i j = T j i := (jacobi_symm x).apply j i
  have hband : (∑ p : Upper (n + 1), T p.val.1 p.val.2 ^ 2) = ∑ j, x (massKey j) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)), Finset.sum_image hi.injOn]
    · apply Finset.sum_congr rfl
      intro j _
      change T j.castSucc j.succ ^ 2 = _
      rw [hsym, ← subdiag_coord x j, ← jacB_at]
    · rintro ⟨⟨i,j⟩, hij⟩ _ hn
      have h : i.val + 1 < j.val := by
        by_contra! he
        change i.val < j.val at hij
        have eij : i.val + 1 = j.val := by omega
        have hin : i.val < n := by have := j.isLt; omega
        apply hn
        exact Finset.mem_image.mpr ⟨⟨i.val, hin⟩, Finset.mem_univ _, Subtype.ext
          (Prod.ext rfl (Fin.ext eij))⟩
      change T i j ^ 2 = 0
      rw [hsym, show T j i = 0 from jacobi_band x j i h, zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ i, ∑ j, T i j ^ 2 := by
      simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (T i j * ·) (hsym j i)
    _ = _ := by rw [sum_symmetric_entries _ (fun i j => congrArg (· ^ 2) (hsym i j)), hband];
                simp only [hdiag]

private noncomputable def shape (β : ℝ) (n : ℕ) (j : Fin n) : ℝ := (n - j.val : ℕ) * β / 2

private noncomputable def prefactor (β v : ℝ) (n : ℕ) :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n + 1) *
    ∏ j : Fin n, 2 / Real.Gamma (shape β n j) * v⁻¹ ^ shape β n j

private lemma productPdf_on {n D : ℕ} {s : ℝ} (hs : 0 < s) (hD : 0 < D) {x : JP n → ℝ}
    (hx : posJacobi x) : productPdf D s x = ENNReal.ofReal
      (prefactor D (s ^ 2) n * Real.exp (-((jacobi x) ^ 2).trace / (2 * s ^ 2)) *
        ∏ j : Fin n, x (massKey j) ^ (2 * shape D n j - 1)) := by
  let v := s ^ 2
  have hv : 0 < v := sq_pos_of_pos hs
  let c := (Real.sqrt (2 * Real.pi * v))⁻¹
  let a := shape (D : ℝ) n
  let k (j : Fin n) := 2 / Real.Gamma (a j) * v⁻¹ ^ a j
  have ha (j : Fin n) : 0 < a j := by
    have hj : 0 < n - j.val := Nat.sub_pos_of_lt j.isLt
    dsimp [a, shape]; positivity
  have hk (j : Fin n) : 0 ≤ k j := mul_nonneg (div_nonneg (by norm_num)
    (Real.Gamma_pos_of_pos (ha j)).le) (Real.rpow_nonneg (inv_nonneg.mpr hv.le) _)
  have hb (j : Fin n) : 0 < x (massKey j) := subdiag_coord x j ▸ jacB_pos hx j.isLt
  have he (i : Fin (n+1)) : scalarPdf s (x (nodeKey i)) = ENNReal.ofReal
      (c * Real.exp (-(x (nodeKey i) ^ 2) / (2 * v))) := by
    simp [scalarPdf, gaussianPDF, gaussianPDFReal, c, v]
    rfl
  have hr (j : Fin n) : radiusPdf D (n - j.val) s (x (massKey j)) = ENNReal.ofReal
      (k j * x (massKey j) ^ (2 * a j - 1) * Real.exp (-(x (massKey j) ^ 2) / v)) := by
    have he : (1/2 : ℝ) / (s ^ 2 / 2) = v⁻¹ := by dsimp [v]; ring
    simp only [radiusPdf, chiDensity, Set.indicator_of_mem (show x (massKey j) ∈ Set.Ioi 0
      from hb j), Nat.cast_mul, he, k, a, shape]
    congr 2
    ring_nf
  have hn (i : Fin (n+1)) : 0 ≤ c * Real.exp (-(x (nodeKey i) ^ 2) / (2 * v)) := by
    dsimp [c]; positivity
  have hn' (j : Fin n) : 0 ≤ k j * x (massKey j) ^ (2 * a j - 1) *
      Real.exp (-(x (massKey j) ^ 2) / v) := by
    exact mul_nonneg (mul_nonneg (hk _) (Real.rpow_nonneg (hb _).le _)) (Real.exp_pos _).le
  unfold productPdf
  simp_rw [he, hr]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i),
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ => hn' j),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hn i)]
  congr 1
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, prefactor, jacobi_energy]
  change (c ^ (n+1) * Real.exp _) * (((∏ j, k j) * _) * Real.exp _) = _
  rw [show (∑ i : Fin (n+1), -(x (nodeKey i) ^ 2) / (2*v)) =
    -(∑ i, x (nodeKey i) ^ 2) / (2*v) by rw [← Finset.sum_div, Finset.sum_neg_distrib]]
  rw [show (∑ j : Fin n, -(x (massKey j) ^ 2) / v) =
    -(∑ j, x (massKey j) ^ 2) / v by rw [← Finset.sum_div, Finset.sum_neg_distrib]]
  rw [show -((∑ i, x (nodeKey i) ^ 2) + 2 * ∑ j, x (massKey j) ^ 2) / (2 * s ^ 2) =
    -(∑ i, x (nodeKey i) ^ 2) / (2*v) + -(∑ j, x (massKey j) ^ 2) / v by dsimp [v]; ring,
    Real.exp_add]
  dsimp only [c, v, k, a]; rw [Finset.prod_mul_distrib]; ring

private lemma radial_powers {n : ℕ} {x : JP n → ℝ} (hx : posJacobi x) (β : ℝ) :
    (∏ j ∈ Finset.range n, jacB x j) * (∏ j, x (massKey j) ^ (2 * shape β n j - 1)) =
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.val, jacB x j) ^ β := by
  rw [prefix_product, Fin.prod_univ_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  simp only [Fin.val_castSucc]
  rw [← Real.finsetProd_rpow Finset.univ (fun j : Fin n => jacB x j.val ^ (n - j.val))
      (fun i _ => pow_nonneg (jacB_pos hx i.isLt).le _),
    ← Fin.prod_univ_eq_prod_range (jacB x), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hb := jacB_pos hx j.isLt
  rw [← subdiag_coord x j]
  change jacB x j.val * jacB x j.val ^ _ = (jacB x j.val ^ (n - j.val)) ^ β
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  conv_lhs => lhs; rw [← Real.rpow_one (jacB x j.val)]
  rw [← Real.rpow_add hb]; congr 1; dsimp [shape]; ring

end JointFactors

section Constants

private lemma shape_succ (β : ℝ) {n : ℕ} (j : Fin n) :
    shape β (n + 1) j.succ = shape β n j := by simp [shape]

private lemma sum_shape (β : ℝ) (n : ℕ) :
    ∑ j : Fin n, shape β n j = β * (n : ℝ) * (n + 1) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]; simp only [shape_succ, ih]
    simp [shape]; ring

private noncomputable def dirMass (β : ℝ) (n : ℕ) :=
  Real.Gamma (β / 2) ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * (β / 2))

private lemma dirMass_pos {β : ℝ} (hb : 0 < β) (n : ℕ) : 0 < dirMass β n := by
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)
    (Real.Gamma_pos_of_pos (by positivity))

private lemma normalized_constant {β s : ℝ} (hb : 0 < β) (hs : 0 < s) (n : ℕ)
    (hv : s ^ 2 = 2 / (β * (n + 1 : ℕ))) :
    prefactor β (s ^ 2) n * dirMass β n / 2 ^ n =
      (gaussianEigenvalueNormalizer β (n + 1))⁻¹ := by
  let v := s ^ 2
  let t := ((n + 1 : ℕ) : ℝ) / 2
  let b := β * (n : ℝ) * (n + 1) / 4
  let A := ∏ j : Fin n, Real.Gamma (shape β n j)
  let G := Real.Gamma (β / 2)
  let B := Real.Gamma ((n + 1 : ℕ) * (β / 2))
  have hp : 0 < v := sq_pos_of_pos hs
  have hA : 0 < A := Finset.prod_pos fun j _ => Real.Gamma_pos_of_pos (by
    have h := Nat.sub_pos_of_lt j.isLt; dsimp [shape]; positivity)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have hB : 0 < B := Real.Gamma_pos_of_pos (by positivity)
  have hΓ : (∏ j : Fin n, Real.Gamma (((j : ℝ) + 1) * β / 2)) = A := by
    rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin n => Real.Gamma (((j : ℝ) + 1) * β / 2))]
    apply Finset.prod_congr rfl; intro j _
    have he : j.rev.val + 1 = n - j.val := by simp [Fin.rev]; omega
    change Real.Gamma (((j.rev.val : ℝ) + 1) * β / 2) = _
    rw [← Nat.cast_add_one, he]; rfl
  have hZ : gaussianEigenvalueNormalizer β (n + 1) =
      (2 * Real.pi * v) ^ t * v ^ b * (A * B / G ^ (n + 1)) := by
    unfold gaussianEigenvalueNormalizer
    rw [mul_div_assoc, gamma_product_cancel hb, ← hv, Finset.prod_div_distrib,
      Fin.prod_univ_castSucc (f := fun j => Real.Gamma _), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    simp only [Fin.val_castSucc, Fin.val_last, hΓ, Nat.cast_add, Nat.cast_one]
    dsimp only [v, b, t, B, G]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) (sq_nonneg s)]
    have he : ((n : ℝ) + 1) / 2 + β * ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 4 =
        ((n : ℝ) + 1) / 2 + β * n * (n + 1) / 4 := by ring
    rw [he, Real.rpow_add (sq_pos_of_pos hs)]; ring_nf
  have hc : (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n + 1) = ((2 * Real.pi * v) ^ t)⁻¹ := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; dsimp [t]; ring
  have hk : prefactor β v n = ((2 * Real.pi * v) ^ t)⁻¹ * (2 ^ n / A * (v ^ b)⁻¹) := by
    unfold prefactor
    rw [hc, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.rpow_sum_of_pos (inv_pos.mpr hp), sum_shape, Real.inv_rpow hp.le]
  change prefactor β v n * (G ^ (n+1) / B) / 2 ^ n = _
  rw [hk, hZ]
  field_simp [hA.ne', hG.ne', hB.ne', (Real.rpow_pos_of_pos hp b).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * v) t).ne']

end Constants

section MarginalLaw
open Set

private def simplexOpen (n : ℕ) := {t : Fin n → ℝ | (∀ j, 0 < t j) ∧ ∑ j, t j < 1}

private noncomputable def specKey (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ JP n :=
  Equiv.ofBijective (Sum.elim nodeKey massKey) (by
    constructor
    · rintro (i | j) (k | l) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      all_goals have hv := congrArg Fin.val h
      all_goals simp only [nodeKey, massKey] at hv
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    · intro j
      by_cases h : j.val % 2 = 0
      · exact ⟨.inl (lo j), Fin.ext (by dsimp [nodeKey, lo]; omega)⟩
      · let k : Fin n := ⟨j.val / 2, by have := j.isLt; omega⟩
        exact ⟨.inr k, Fin.ext (by dsimp [massKey, k]; omega)⟩)

private def splitSpec {n : ℕ} (v : JP n → ℝ) := (freeNodes v, fun j => v (massKey j))

private lemma splitSpec_volume (n : ℕ) : MeasurePreserving (@splitSpec n) volume volume := by
  let e := specKey n
  have h₁ := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ⊕ Fin n => (volume : Measure ℝ))
    e.symm
  have h₂ := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (n + 1) ⊕ Fin n => (volume : Measure ℝ))
  convert h₂.comp h₁ using 1
  funext v; apply Prod.ext <;> funext i <;>
    simp [splitSpec, freeNodes, e, specKey, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      Equiv.ofBijective]

private lemma spec_domain_product (n : ℕ) : specDomain n =
    splitSpec ⁻¹' (strictWeylChamber (n + 1) ×ˢ simplexOpen n) := by
  ext v
  change (StrictMono (freeNodes v) ∧ _) ↔ StrictMono (freeNodes v) ∧ _
  apply and_congr_right; intro _
  simp [splitSpec, simplexOpen, freeWeights, Fin.forall_fin_succ, and_comm, sub_pos]

private noncomputable def dirWeight {n : ℕ} (β : ℝ) (t : Fin n → ℝ) :=
  ENNReal.ofReal (∏ i : Fin (n + 1), ((Fin.cons (1 - ∑ j, t j) t : Fin (n + 1) → ℝ) i) ^
    (β / 2 - 1))

private lemma split_marginal {n : ℕ} {β : ℝ} (hb : 0 < β) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hF : Measurable F) : (∫⁻ v in specDomain n, F (freeNodes v) * dirWeight β (splitSpec v).2) =
    (∫⁻ l in strictWeylChamber (n + 1), F l) * ENNReal.ofReal (dirMass β n) := by
  have hmp := splitSpec_volume n
  have hi : Function.Injective (@splitSpec n) := by
    intro x y h
    have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
    rw [← joinSpec_eta x, ← joinSpec_eta y]
    change freeNodes x = freeNodes y at h₁
    simp only [freeWeights, show (fun j => x (massKey j)) = fun j => y (massKey j) from h₂, h₁]
  rw [spec_domain_product]
  exact (hmp.setLIntegral_comp_preimage_emb (hmp.measurable.measurableEmbedding hi)
    (fun p => F p.1 * dirWeight β p.2) _).trans (spectral_marginal hb F hF)

private lemma spectral_factorization {n D : ℕ} {s : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hscale : s ^ 2 = 2 / ((D : ℝ) * (n + 1 : ℕ))) {v : JP n → ℝ} (hv : v ∈ specDomain n) :
    ENNReal.ofReal ((∏ j ∈ Finset.range n, jacB (specInv v) j) /
      (2 ^ n * ∏ i, freeWeights v i)) * productPdf D s (specInv v) =
    (gaussianEigenvalueDensity D (n + 1) (freeNodes v) * ENNReal.ofReal (dirMass D n)⁻¹) *
      dirWeight D (splitSpec v).2 := by
  let x := specInv v
  let l := freeNodes v
  let q := freeWeights v
  have hp := (specInv_spec hv).1
  have hr := (specInv_spec hv).2
  have hb : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hq : 0 < ∏ i, q i := Finset.prod_pos fun i _ => hv.2 i
  have hJ : 0 ≤ (∏ j ∈ Finset.range n, jacB x j) / (2^n * ∏ i, q i) := by
    exact div_nonneg (Finset.prod_nonneg fun j hj => (jacB_pos hp (Finset.mem_range.mp hj)).le)
      (mul_nonneg (by positivity) hq.le)
  have hw : (∏ i, q i ^ ((D : ℝ) / 2 - 1)) = (∏ i, q i ^ ((D : ℝ) / 2)) / ∏ i, q i := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.rpow_sub (show 0 < q i from hv.2 i), Real.rpow_one]
  have hexp : -((jacobi x)^2).trace / (2 * s^2) =
      -((D : ℝ) * (n+1 : ℕ) / 4) * ∑ i, l i ^ 2 := by
    rw [spectral_trace_sq hr, hscale]
    dsimp only [l]; field_simp; ring
  have hV := (radial_powers hp (D : ℝ)).trans (spectral_vandermonde_factor hp hv.1 hv.2 hr D)
  let V := ∏ i, ∏ j ∈ Finset.Ioi i, (l j - l i) ^ (D : ℝ)
  have hVpos : 0 ≤ V := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
    Real.rpow_nonneg (sub_pos.mpr (hv.1 (Finset.mem_Ioi.mp hj))).le _
  have hi (i : Fin (n+1)) : Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by ext; simp
  have hdm := dirMass_pos hb n
  have hZ := normalizer_pos (Nat.zero_lt_succ n) hb
  rw [productPdf_on hs hD hp, density_inside (Nat.zero_lt_succ n) hb hv.1]
  simp_rw [hi]
  change ENNReal.ofReal _ * ENNReal.ofReal (prefactor _ _ _ * Real.exp _ * _) =
    (ENNReal.ofReal (V * Real.exp _ / _) * ENNReal.ofReal _) * ENNReal.ofReal (∏ i, q i ^ _)
  rw [← ENNReal.ofReal_mul hJ, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hVpos
    (Real.exp_pos _).le) hZ.le), ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg
      (mul_nonneg hVpos (Real.exp_pos _).le) hZ.le) (inv_nonneg.mpr hdm.le))]
  congr 1
  rw [hexp, hw]
  have hc := normalized_constant hb hs n hscale
  let E := Real.exp (-((D : ℝ) * (n + 1 : ℕ) / 4) * ∑ i, l i ^ 2)
  change (∏ j ∈ Finset.range n, jacB x j) / (2 ^ n * ∏ i, q i) *
    (prefactor D (s ^ 2) n * E * _) = _
  calc
    _ = (prefactor D (s ^ 2) n * dirMass D n / 2 ^ n) * E *
        ((∏ j ∈ Finset.range n, jacB x j) * ∏ j, x (massKey j) ^ (2 * shape D n j - 1)) /
          ((∏ i, q i) * dirMass D n) := by field_simp [hdm.ne', hq.ne']; ring
    _ = _ := by
      rw [hc, hV]
      let Q := ∏ i, q i
      let W := ∏ i, q i ^ ((D : ℝ) / 2)
      let Z := gaussianEigenvalueNormalizer D (n + 1)
      let J := dirMass D n
      change Z⁻¹ * E * (W * V) / (Q * J) = V * E / Z * J⁻¹ * (W / Q)
      ring

end MarginalLaw

section EigenLaw
open Set Matrix

private lemma coeff_nodes_law {n D : ℕ} {s : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hv : s ^ 2 = 2 / ((D : ℝ) * (n + 1 : ℕ))) (f : (JP n → ℝ) → Fin (n + 1) → ℝ)
    (hf : Measurable f) (hread : ∀ v ∈ specDomain n, f (specInv v) = freeNodes v) :
    HasLaw f (volume.withDensity (gaussianEigenvalueDensity D (n+1))) (coeffProduct D s n) := by
  classical
  let ρ := gaussianEigenvalueDensity D (n+1)
  let m := dirMass D n
  have hb : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hm : 0 < m := dirMass_pos hb n
  have hρ : Measurable ρ := ((measurable_const.mul (weight_measurable D (n+1))).indicator
    (chamber_measurable (n+1)))
  refine ⟨hf.aemeasurable, Measure.ext fun B hB => ?_⟩
  let F := B.indicator (fun l => ρ l * ENNReal.ofReal m⁻¹)
  have hF : Measurable F := (hρ.mul measurable_const).indicator hB
  let g := (f ⁻¹' B).indicator (@productPdf D s n)
  have hsub : {x : JP n → ℝ | posJacobi x}.indicator g = g := by
    funext x
    by_cases h : posJacobi x
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem (show x ∉ {y | posJacobi y} from h)]
      simp [g, indicator_apply, productPdf_off x h D s]
  rw [Measure.map_apply hf hB, coeffProduct_density _ hs, withDensity_apply _ (hf hB),
    ← lintegral_indicator (hf hB), withDensity_apply _ hB]
  change ∫⁻ x, g x = ∫⁻ l in B, ρ l
  calc
    _ = ∫⁻ x in {x : JP n → ℝ | posJacobi x}, g x := by
      rw [← lintegral_indicator (open_posJacobi n).measurableSet, hsub]
    _ = ∫⁻ v in specDomain n, F (freeNodes v) * dirWeight D (splitSpec v).2 := by
      rw [spectral_change_of_variables]
      refine setLIntegral_congr_fun (open_specDomain n).measurableSet fun v hv' => ?_
      by_cases h : freeNodes v ∈ B
      · have hin : specInv v ∈ f ⁻¹' B := by
          change f (specInv v) ∈ B
          rwa [hread v hv']
        simpa only [g, F, indicator_of_mem hin, indicator_of_mem h, ρ, m] using
          spectral_factorization hs hD hv hv'
      · have hout : specInv v ∉ f ⁻¹' B := by
          change f (specInv v) ∉ B
          rwa [hread v hv']
        simp only [g, F, indicator_of_notMem h, indicator_of_notMem hout, zero_mul, mul_zero]
    _ = (∫⁻ l in strictWeylChamber (n+1), F l) * ENNReal.ofReal m := split_marginal hb F hF
    _ = _ := by
      have he : (strictWeylChamber (n+1)).indicator F = F := by
        funext l; by_cases h : l ∈ strictWeylChamber (n+1)
        · exact indicator_of_mem h _
        · rw [indicator_of_notMem h]
          have hz : ρ l = 0 := indicator_of_notMem h _
          simp [F, indicator_apply, hz]
      rw [← lintegral_indicator (chamber_measurable _), he, show (∫⁻ l, F l) =
        ∫⁻ l in B, ρ l * ENNReal.ofReal m⁻¹ from lintegral_indicator hB _,
        lintegral_mul_const _ hρ, ENNReal.ofReal_inv_of_pos hm, mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top, mul_one]

private lemma matrix_nodes_law {n : ℕ} {K : Type*} {δ : Type*} {Ω : Type*}
    [RCLike K] [Fintype δ] [Nonempty δ] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace Ω] {P : Measure Ω}
    (e : (δ → ℝ) ≃ₗ[ℝ] K) (he : ∀ z, ‖e z‖ ^ 2 = ∑ i, z i ^ 2) {s : ℝ} (hs : 0 < s)
    (hv : s ^ 2 = 2 / ((Fintype.card δ : ℝ) * (n + 1 : ℕ)))
    {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hLaw : HasLaw M (gaussianBlock e s) P) {H : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian)
    (hc : ∀ ω, (H ω).charpoly = ((jacobi (reducCoeffs n (M ω))).charpoly).map Complex.ofRealHom) :
    HasLaw (fun ω => increasingEigenvalues (hH ω))
      (volume.withDensity (gaussianEigenvalueDensity (Fintype.card δ) (n + 1))) P := by
  obtain ⟨f, hf, hread⟩ := exists_nodeReader n
  have ht := (tridiagonal_coefficient_law e he s n).hasLaw.comp hLaw
  rw [coefficient_product_law e he s hs n] at ht
  have heigs := (coeff_nodes_law hs Fintype.card_pos hv f hf hread).comp ht
  apply heigs.congr
  let z (ω : Ω) := reducCoeffs n (M ω)
  have hpos : ∀ᵐ ω ∂P, posJacobi (z ω) := by
    rw [ae_iff]
    change P ((reducCoeffs n ∘ M) ⁻¹' {x : JP n → ℝ | posJacobi x}ᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable ht.aemeasurable (open_posJacobi n).measurableSet.compl,
      ht.map_eq, coeffProduct_density _ hs,
      withDensity_apply _ (open_posJacobi n).measurableSet.compl]
    exact setLIntegral_eq_zero (open_posJacobi n).measurableSet.compl
      fun x hx => productPdf_off x hx _ _
  filter_upwards [hpos] with ω hω
  obtain ⟨v, hv', h⟩ := (spectral_bijOn n).surjOn hω
  change increasingEigenvalues (hH ω) = f (z ω)
  rw [← h, hread v hv']
  apply ordered_of_charpoly _ _ hv'.1
  rw [hc, show reducCoeffs n (M ω) = specInv v from h.symm, spectral_charpoly (specInv_spec hv').2,
    ← Matrix.charpoly_map]
  congr 1
  ext i j; by_cases hij : i = j <;> simp [hij]

end EigenLaw

/-- **Joint eigenvalue density of the normalized GOE and GUE.** For `N ≥ 1`, the spectrum
is almost surely simple and the increasingly ordered eigenvalues have the
Vandermonde–Gaussian density on the strict Weyl chamber, zero elsewhere. The chamber
normalizer is positive and is explicitly evaluated by the Gaussian Selberg integral.

The GOE branch uses the unscaled Wigner array: diagonal variance `2`, off-diagonal
variance `1`, followed by division by `√N`. The GUE branch uses normalized entries:
diagonal variance `1/N` and variance `1/(2N)` for each off-diagonal real coordinate.
Its single independence hypothesis includes the diagonal, real, and imaginary families
jointly. `HasLaw` includes almost-everywhere measurability of each coordinate.

The last equality relates the ordered law to the existing full-space `betaEnsemble`
by restriction to the chamber and multiplication by `N! `.

Source: [G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*
(§2.5, Theorem 2.5.2 and Remark 2.5.3)][anderson2010randommatrices], rescaled by dividing
matrix entries by `√N` (so the Gaussian weight is `exp(-(β N / 4) ∑ x_i^2)` rather than the
unscaled `exp(-(β / 4) ∑ x_i^2)` in Theorem 2.5.2, and the full-space `betaEnsemble` law
relates to the ordered chamber law by the factor `N!` as in Remark 2.5.3). -/
theorem joint_eigenvalue_density_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (β : ℝ) (hβ : β = 1 ∨ β = 2) (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ ω, (H ω).IsHermitian)
    (hensemble :
      (β = 1 ∧ ∃ Z : ℕ → ℕ → Ω → ℝ,
        (∀ ω i j, H ω i j = (wignerMatrixReal Z N ω i j : ℂ)) ∧
        iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} =>
          Z p.1.1 p.1.2) P ∧
        (∀ p : {p : Fin N × Fin N // p.1 ≤ p.2},
          HasLaw (Z p.1.1 p.1.2)
            (gaussianReal 0 (if p.1.1 = p.1.2 then 2 else 1)) P)) ∨
      (β = 2 ∧ iIndepFun (gueCoordinate H) P ∧
        ∀ q, HasLaw (gueCoordinate H q)
          (gaussianReal 0 (match q with
            | .inl _ => 1 / (N : ℝ≥0)
            | .inr _ => 1 / (2 * (N : ℝ≥0)))) P)) :
    let eigs := fun ω => increasingEigenvalues (hH ω)
    (∀ᵐ ω ∂P, Function.Injective (eigs ω)) ∧
    (∀ᵐ ω ∂P, eigs ω ∈ strictWeylChamber N) ∧
    HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N)) P ∧
    (∀ x ∈ strictWeylChamber N, gaussianEigenvalueDensity β N x =
      ENNReal.ofReal (((∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) ^ β) * Real.exp (-(β * N / 4) * ∑ i, x i ^ 2)) /
          gaussianEigenvalueNormalizer β N)) ∧
    (∀ x ∉ strictWeylChamber N, gaussianEigenvalueDensity β N x = 0) ∧
    0 < gaussianEigenvalueNormalizer β N ∧
    (∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x) =
      ENNReal.ofReal (gaussianEigenvalueNormalizer β N) ∧
    P.map eigs = (N.factorial : ℝ≥0∞) •
      (betaEnsemble β (by rcases hβ with h | h <;> simp [h]) N).restrict
        (strictWeylChamber N) := by
  by_cases hone : N = 1
  · exact conclusions_one P hN β hβ H hH hone hensemble
  cases N with
  | zero => omega
  | succ n =>
    apply conclusions_of_law P hN β hβ H hH
    rcases hensemble with ⟨rfl, Z, hZ, hi, hl⟩ | ⟨rfl, hi, hl⟩
    · let M := wignerMatrixReal Z (n + 1)
      have hm (ω) : (M ω).IsHermitian := by
        ext i j
        simp [M, Matrix.conjTranspose_apply, wignerMatrixReal, min_comm, max_comm]
      have he (ω) : H ω = (M ω).map Complex.ofRealHom := Matrix.ext fun i j => hZ ω i j
      have h := matrix_nodes_law realAxis realAxis_energy
        (s := Real.sqrt (2 / (n + 1 : ℕ))) (by positivity)
        (by rw [Real.sq_sqrt (by positivity)]; simp) (goe_block_law P hN Z hi hl) hH (fun ω => by
          rw [he, Matrix.charpoly_map, charpoly_reduction _ (hm ω)]
          simp [M])
      simpa only [Fintype.card_unique, Nat.cast_one] using h
    · have h := matrix_nodes_law complexAxes complexAxes_energy
        (s := Real.sqrt (1 / (n + 1 : ℕ))) (by positivity)
        (by
          rw [Real.sq_sqrt (by positivity)]
          simp only [Fintype.card_bool, Nat.cast_ofNat]
          field_simp) (gue_block_law P hN H hH hi hl)
        hH (fun ω => charpoly_reduction _ (hH ω))
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using h

end MathlibExt.Probability.GaussianEigenvalueDensityWanted
