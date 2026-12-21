/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SteinLemma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kahane's Gaussian interpolation inequality

`ProbabilityTheory.kahane_gaussian_interpolation` gives the derivative of the interpolated
expectation and the resulting comparison for signed mixed partial derivatives.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory WithLp Filter Set

namespace ProbabilityTheory

section Helpers

noncomputable section

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev e {n : ℕ} (i : Fin n) := EuclideanSpace.basisFun (Fin n) ℝ i

variable {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}

private def Growth (u : V n → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun x => |u x| * Real.exp (-a * ∑ j, x j ^ 2))
    (cocompact _) (nhds 0)

private def Partials (u : V n → ℝ) (v : Fin n → V n → ℝ) : Prop :=
  ∀ i (x : V n) t, HasDerivAt (fun s : ℝ => u (toLp 2 (Function.update (ofLp x) i s)))
    (v i (toLp 2 (Function.update (ofLp x) i t))) t

private lemma slice (x : Fin p → ℝ) (i : Fin p) (t : ℝ) :
    HasDerivAt (fun s => toLp 2 (Function.update x i s)) (e i) t := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).symm.toContinuousLinearMap
  convert! T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t) using 1
  ext j
  simp [e, T, PiLp.single_apply]

private lemma partial_eq (hf : Differentiable ℝ f) (hd : Partials f df) (i : Fin n) (x : V n) :
    df i x = fderiv ℝ f x (e i) := by
  have h := (hf _).hasFDerivAt.comp_hasDerivAt (x i) (slice (ofLp x) i (x i))
  simpa using (hd i x (x i)).unique h

private lemma partial_smooth {k : ℕ} (hf : ContDiff ℝ (k + 1) f) (hd : Partials f df)
    (i : Fin n) : ContDiff ℝ k (df i) := by
  rw [show df i = _ from funext (partial_eq (hf.differentiable (by simp)) hd i)]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma expand_deriv (hf : Differentiable ℝ f) (hd : Partials f df) (x y : V n) :
    fderiv ℝ f x y = ∑ i, y i * df i x := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
  simp [partial_eq hf hd, e]

private lemma envelope (hf : Continuous f) (hg : Growth f) (R : ℝ) (hr : 0 < R) (p : ℕ) :
    ∃ b : V p → ℝ, MemLp b 2 (stdGaussian (V p)) ∧
      ∀ (L : V p →L[ℝ] V n), ‖L‖ ≤ R → ∀ x, ‖f (L x)‖ ≤ b x := by
  obtain ⟨C, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (V p))
  let a := C / 2 / R ^ 2
  have ha : 0 < a := by unfold a; positivity
  let u := fun y : V n => |f y| * Real.exp (-a * ‖y‖ ^ 2)
  have hu : Tendsto u (cocompact _) (nhds 0) := by
    simpa only [u, EuclideanSpace.real_norm_sq_eq] using hg a ha
  obtain ⟨K, hk, hsub⟩ := mem_cocompact.mp (hu.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M, hm⟩ := hk.bddAbove_image (show Continuous u by unfold u; fun_prop).continuousOn
  have hb (y) : u y ≤ max M 1 := by
    by_cases hy : y ∈ K
    · exact le_max_of_le_left (hm (mem_image_of_mem u hy))
    · exact le_max_of_le_right (le_of_lt (show u y < 1 from hsub hy))
  refine ⟨fun x => max M 1 * Real.exp (C / 2 * ‖x‖ ^ 2), ?_, ?_⟩
  · apply MemLp.const_mul
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    convert hi using 1
    ext x
    rw [sq, ← Real.exp_add]
    ring_nf
  intro L hL x
  rw [Real.norm_eq_abs]
  calc
    _ = u (L x) * Real.exp (a * ‖L x‖ ^ 2) := by
      simp [u, mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul (hb _) _ (Real.exp_pos _).le (le_trans zero_le_one (le_max_right _ _))
      apply Real.exp_le_exp.mpr
      have h := (L.le_of_opNorm_le hL x)
      calc
        _ ≤ a * (R * ‖x‖) ^ 2 := by gcongr
        _ = _ := by unfold a; field_simp

private lemma lp_comp (hf : Continuous f) (hg : Growth f) (L : V p →L[ℝ] V n) :
    MemLp (fun x => f (L x)) 2 (stdGaussian (V p)) := by
  obtain ⟨b, hb, h⟩ := envelope hf hg (‖L‖ + 1) (by positivity) p
  exact hb.mono' (by fun_prop) (ae_of_all _ (h L (by linarith)))

private lemma law (L : V p →L[ℝ] V n) {S : Matrix (Fin n) (Fin n) ℝ} (hs : S.PosSemidef)
    (h : ∀ i j, ∑ k, L (e k) i * L (e k) j = S i j) :
    (stdGaussian (V p)).map L = multivariateGaussian 0 S := by
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j => ?_
  change covarianceBilin _ (e i) (e j) = covarianceBilin _ (e i) (e j)
  rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, covarianceBilin_multivariateGaussian hs]
  have he (a : Fin n) (k : Fin p) : L.adjoint (e a) k = L (e k) a := by
    simpa [e, PiLp.inner_apply] using L.adjoint_inner_left (e k) (e a)
  rw [PiLp.inner_apply]
  simp only [he, RCLike.inner_apply]
  simpa [e, mul_comm] using h i j

private lemma stein (k : Fin p) {u v : V p → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ x : Fin p → ℝ, ∀ t, HasDerivAt (fun s => u (toLp 2 (Function.update x k s)))
      (v (toLp 2 (Function.update x k t))) t)
    (hi : Integrable v (stdGaussian (V p)))
    (hj : Integrable (fun x => x k * u x) (stdGaussian (V p))) :
    ∫ x, x k * u x ∂stdGaussian (V p) = ∫ x, v x ∂stdGaussian (V p) := by
  rw [← map_pi_eq_stdGaussian] at hi hj ⊢
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hi hj
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simpa using integral_sub_mul_pi_gaussianReal (fun _ => 0) k
    (h := u ∘ toLp 2) (dh := v ∘ toLp 2) (ae_of_all _ hd) hi (by simpa [Function.comp_def] using hj)


private lemma coord_lp (L : V p →L[ℝ] V n) (j : Fin n) :
    MemLp (fun x => L x j) 2 (stdGaussian (V p)) := by
  have h : MemLp (fun x : V p => ‖x‖) 2 (stdGaussian (V p)) :=
    IsGaussian.memLp_two_id.norm
  exact (h.const_mul ‖L‖).mono' (by fun_prop)
    (ae_of_all _ fun x => (PiLp.norm_apply_le (L x) j).trans (L.le_opNorm x))

private lemma row (L D : V p →L[ℝ] V n) (j : Fin n) (hf : Differentiable ℝ f)
    (hd : Partials f df) (hc : ∀ i, Continuous (df i)) (hg : Growth f)
    (hg' : ∀ i, Growth (df i)) :
    ∫ x, D x j * f (L x) ∂stdGaussian (V p) =
      ∑ i, (∑ k, L (e k) i * D (e k) j) * ∫ x, df i (L x) ∂stdGaussian (V p) := by
  let μ := stdGaussian (V p)
  have hi (i) : Integrable (fun x => df i (L x)) μ :=
    (lp_comp (hc i) (hg' i) L).integrable (by simp)
  have hj (k : Fin p) : Integrable (fun x : V p => x k * f (L x)) μ :=
    (coord_lp (.id ℝ (V p)) k).integrable_mul (lp_comp hf.continuous hg L)
  have hs (k : Fin p) : ∫ x : V p, x k * f (L x) ∂μ =
      ∑ i, L (e k) i * ∫ x, df i (L x) ∂μ := by
    let v := fun x => ∑ i, L (e k) i * df i (L x)
    have hv (i) (_ : i ∈ Finset.univ) := (hi i).const_mul (L (e k) i)
    rw [stein k (v := v) (by have := hf.continuous; fun_prop) (by unfold v; fun_prop)
      _ (integrable_finsetSum _ hv) (hj k)]
    · unfold v
      rw [integral_finsetSum _ hv]
      simp_rw [integral_const_mul]
    · intro x t
      have h := L.hasFDerivAt.comp_hasDerivAt t (slice x k t)
      simpa only [expand_deriv hf hd, Function.comp_apply, v] using!
        (hf _).hasFDerivAt.comp_hasDerivAt t h
  have he (x : V p) : D x j * f (L x) = ∑ k, D (e k) j * (x k * f (L x)) := by
    have h : D x j = ∑ k, x k * D (e k) j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr x]
      simp [e]
    rw [h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (hj k).const_mul _)]
  simp_rw [integral_const_mul, hs, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private lemma expect_cont (hf : Continuous f) (hg : Growth f)
    {L : ℝ → V p →L[ℝ] V n} (hL : Continuous L) :
    Continuous (fun t => ∫ x, f (L t x) ∂stdGaussian (V p)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨b, hb, hm⟩ := envelope hf hg (‖L t‖ + 1) (by positivity) p
  refine continuousAt_of_dominated (F := fun t x => f (L t x))
    (.of_forall fun _ => by fun_prop) ?_ (hb.integrable (by simp))
    (ae_of_all _ fun _ => by fun_prop)
  filter_upwards [hL.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖L t‖))] with s hs
  exact ae_of_all _ (hm _ (le_of_lt hs))

private lemma expect_deriv (hf : Differentiable ℝ f) (hd : Partials f df)
    (hc : ∀ i, Continuous (df i)) (hg : Growth f) (hg' : ∀ i, Growth (df i))
    {L D : ℝ → V p →L[ℝ] V n} {t : ℝ} (hL : ContinuousAt L t) (hD : ContinuousAt D t)
    (h : ∀ᶠ s in nhds t, ∀ x, HasDerivAt (fun r => L r x) (D s x) s) :
    HasDerivAt (fun s => ∫ x, f (L s x) ∂stdGaussian (V p))
      (∑ j, ∫ x, D t x j * df j (L t x) ∂stdGaussian (V p)) t := by
  let R := ‖L t‖ + 1
  let Q := ‖D t‖ + 1
  choose b hb hm using fun j => envelope (hc j) (hg' j) R (by unfold R; positivity) p
  let B := fun x : V p => ∑ j, Q * ‖x‖ * b j x
  have hi : Integrable B (stdGaussian (V p)) := by
    have hn : MemLp (fun x : V p => ‖x‖) 2 (stdGaussian (V p)) :=
      IsGaussian.memLp_two_id.norm
    exact integrable_finsetSum _ fun j _ => (hn.const_mul Q).integrable_mul (hb j)
  let U := {s | ‖L s‖ < R ∧ ‖D s‖ < Q ∧ ∀ x, HasDerivAt (fun r => L r x) (D s x) s}
  have hu : U ∈ nhds t :=
    (hL.norm.eventually (gt_mem_nhds (lt_add_one _))).and
      ((hD.norm.eventually (gt_mem_nhds (lt_add_one _))).and h)
  have hf' := hf.continuous
  rw [← integral_finsetSum _ (fun j _ =>
    show Integrable (fun x => D t x j * df j (L t x)) (stdGaussian (V p)) from
      (coord_lp (D t) j).integrable_mul (lp_comp (hc j) (hg' j) (L t)))]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => f (L s x)) (F' := fun s x => ∑ j, D s x j * df j (L s x)) hu
    (.of_forall fun _ => by fun_prop) ((lp_comp hf' hg (L t)).integrable (by simp))
    (by fun_prop) (ae_of_all _ fun x s hs => ?_) hi (ae_of_all _ fun x s hs => ?_)).2
  · apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ _).trans ((D s).le_of_opNorm_le hs.2.1.le x))
      (hm j _ hs.1.le x) (norm_nonneg _) (by unfold Q; positivity)
  · simpa only [expand_deriv hf hd, Function.comp_apply] using!
      (hf _).hasFDerivAt.comp_hasDerivAt s (hs.2.2 x)

open scoped MatrixOrder Matrix.Norms.L2Operator

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma root_gram {S : Mat n} (hs : S.PosSemidef) (i j : Fin n) :
    ∑ k, CFC.sqrt S i k * CFC.sqrt S j k = S i j := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have he : CFC.sqrt S * (CFC.sqrt S).conjTranspose = S := by
    rw [h, CFC.sqrt_mul_sqrt_self _ hs.nonneg]
  simpa [Matrix.mul_apply] using congrArg (fun A : Mat n => A i j) he

private def block (A B : Mat n) : V (n + n) →L[ℝ] V n :=
  ((Matrix.of fun i k => Sum.elim (A i) (B i) (finSumFinEquiv.symm k)
    : Matrix (Fin n) (Fin (n + n)) ℝ).toEuclideanLin).toContinuousLinearMap

private lemma block_entry (A B : Mat n) (i : Fin n) (k : Fin (n + n)) :
    block A B (e k) i = Sum.elim (A i) (B i) (finSumFinEquiv.symm k) := by
  let M : Matrix (Fin n) (Fin (n + n)) ℝ :=
    Matrix.of fun j l => Sum.elim (A j) (B j) (finSumFinEquiv.symm l)
  change (M.mulVec (ofLp (e k))) i = M i k
  rw [show ofLp (e k) = Pi.single k (1 : ℝ) by ext; simp [e, Pi.single_apply,
    PiLp.single_apply], Matrix.mulVec_single_one]
  rfl

private lemma factors {S T : Mat n} (hs : S.PosSemidef) (ht : T.PosSemidef) :
    ∃ X Y : V (n + n) →L[ℝ] V n, ∀ (a b c d : ℝ) (i j : Fin n),
      ∑ k, (a • X + b • Y) (e k) i * (c • X + d • Y) (e k) j =
        a * c * S i j + b * d * T i j := by
  refine ⟨block (CFC.sqrt S) 0, block 0 (CFC.sqrt T), fun a b c d i j => ?_⟩
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [add_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, block_entry, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.zero_apply, mul_zero, add_zero, zero_add]
  rw [← root_gram hs i j, ← root_gram ht i j, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private def path (X Y : V p →L[ℝ] V n) (t : ℝ) :=
  Real.sqrt t • X + Real.sqrt (1 - t) • Y

private def velocity (X Y : V p →L[ℝ] V n) (t : ℝ) :=
  (1 / (2 * Real.sqrt t)) • X + (-1 / (2 * Real.sqrt (1 - t))) • Y

private lemma path_deriv (X Y : V p →L[ℝ] V n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (x : V p) : HasDerivAt (fun r => path X Y r x) (velocity X Y s x) s := by
  exact ((Real.hasDerivAt_sqrt hs.1.ne').smul_const (X x)).add
    ((((hasDerivAt_id' s).const_sub 1).sqrt (sub_pos.mpr hs.2).ne').smul_const (Y x))

end

end Helpers

/-- **Kahane's Gaussian interpolation identity and sign-comparison inequality** (J.-P. Kahane,
"Une inégalité du type de Slepian et Gordon sur les processus gaussiens", _Israel Journal of
Mathematics_ 55 (1986), Theorem; R. Vershynin, _High-Dimensional Probability_, Cambridge
University Press, 2018, Lemma 7.2.7 (not read; unverified)).

Let $n \ge 1$, let $\Sigma^X, \Sigma^Y$ be positive semidefinite real $n \times n$ matrices (the
arguments `SX` and `SY`), the covariance matrices of independent centered Gaussian vectors $X, Y$
in $\mathbb{R}^n$, and let $Z(t) = \sqrt{t}\, X + \sqrt{1-t}\, Y$ for $t \in [0, 1]$, so that $Z(t)$
has law $N(0, t \Sigma^X + (1-t) \Sigma^Y)$ (`multivariateGaussian`). Let
$f : \mathbb{R}^n \to \mathbb{R}$ be $C^2$, with first partial derivatives $\partial_i f$ and second
partial derivatives $\partial_i \partial_j f$ (the arguments `df` and `d2f`), of moderate growth:
for every $a > 0$ and every $u \in \{f, \partial_i f, \partial_i \partial_j f\}$,
$|u(x)|\, e^{-a \|x\|_2^2} \to 0$ as $\|x\|_2 \to \infty$. Then $t \mapsto \mathbb{E}[f(Z(t))]$ is
continuous on $[0, 1]$ and differentiable on $(0, 1)$, and for every $t \in (0, 1)$,
$\frac{d}{dt} \mathbb{E}[f(Z(t))] = \frac{1}{2} \sum_{i, j} (\Sigma^X_{ij} - \Sigma^Y_{ij})\,
\mathbb{E}[\partial_i \partial_j f(Z(t))]$. Moreover, if $A, B$ are disjoint sets of index pairs
such that $\Sigma^X_{ij} = \Sigma^Y_{ij}$ for $(i, j) \notin A \cup B$,
$\Sigma^X_{ij} \le \Sigma^Y_{ij}$ and $\partial_i \partial_j f \ge 0$ on $\mathbb{R}^n$ for
$(i, j) \in A$, and $\Sigma^Y_{ij} \le \Sigma^X_{ij}$ and $\partial_i \partial_j f \le 0$ on
$\mathbb{R}^n$ for $(i, j) \in B$, then the derivative is nonpositive on $(0, 1)$ and
$\mathbb{E}[f(X)] \le \mathbb{E}[f(Y)]$. -/
public theorem kahane_gaussian_interpolation (n : ℕ) (hn : 1 ≤ n)
    (SX SY : Matrix (Fin n) (Fin n) ℝ) (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hdf : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      HasDerivAt (fun s : ℝ => f (toLp 2 (Function.update (ofLp x) i s)))
        (df i (toLp 2 (Function.update (ofLp x) i t))) t)
    (d2f : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd2f : ∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      HasDerivAt (fun s : ℝ => df j (toLp 2 (Function.update (ofLp x) i s)))
        (d2f i j (toLp 2 (Function.update (ofLp x) i t))) t)
    (hgrowth_f : ∀ (a : ℝ), 0 < a →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |f x| * Real.exp (-a * ∑ j, x j ^ 2))
        (cocompact _) (nhds 0))
    (hgrowth_df : ∀ (i : Fin n) (a : ℝ), 0 < a →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |df i x| * Real.exp (-a * ∑ j, x j ^ 2))
        (cocompact _) (nhds 0))
    (hgrowth_d2f : ∀ (i j : Fin n) (a : ℝ), 0 < a →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |d2f i j x| * Real.exp (-a * ∑ j, x j ^ 2))
        (cocompact _) (nhds 0)) :
    ContinuousOn (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY)))
      (Icc 0 1) ∧
    DifferentiableOn ℝ (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY)))
      (Ioo 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY))) t =
        (1 / 2) * ∑ i, ∑ j, (SX i j - SY i j) *
          ∫ x, d2f i j x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY))) ∧
    ∀ (A B : Set (Fin n × Fin n)), Disjoint A B →
      (∀ (i j : Fin n), (i, j) ∉ A ∪ B → SX i j = SY i j) →
      (∀ (i j : Fin n), (i, j) ∈ A → SX i j ≤ SY i j) →
      (∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)), (i, j) ∈ A → 0 ≤ d2f i j x) →
      (∀ (i j : Fin n), (i, j) ∈ B → SY i j ≤ SX i j) →
      (∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)), (i, j) ∈ B → d2f i j x ≤ 0) →
      ((∀ t ∈ Ioo (0 : ℝ) 1,
        deriv (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY))) t ≤ 0) ∧
        ∫ x, f x ∂(multivariateGaussian 0 SX) ≤ ∫ x, f x ∂(multivariateGaussian 0 SY))
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨X, Y, hXY⟩ := factors hSX hSY
  let L := path X Y
  let D := velocity X Y
  let μ := stdGaussian (V (m.succ + m.succ))
  let ν := fun t : ℝ => multivariateGaussian 0 (t • SX + (1 - t) • SY)
  let F := fun t => ∫ x, f x ∂ν t
  let G := fun t => ∫ x, f (L t x) ∂μ
  have hL : Continuous L := by unfold L path; fun_prop
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : V m.succ → ℝ) (hu : Continuous u) :
      ∫ x, u x ∂ν t = ∫ x, u (L t x) ∂μ := by
    have hm : μ.map (L t) = ν t := by
      apply law _ ((hSX.smul ht.1).add (hSY.smul (sub_nonneg.mpr ht.2)))
      intro i j
      unfold L path
      rw [hXY, Real.mul_self_sqrt ht.1, Real.mul_self_sqrt (sub_nonneg.mpr ht.2)]
      rfl
    rw [← hm, integral_map (by fun_prop) hu.aestronglyMeasurable]
  have hFG : EqOn F G (Icc 0 1) := fun t ht => he t ht f hf.continuous
  have hc : ContinuousOn F (Icc 0 1) :=
    (expect_cont hf.continuous hgrowth_f hL).continuousOn.congr hFG
  have hd (j) : ContDiff ℝ 1 (df j) := partial_smooth (k := 1) hf hdf j
  have h2 (i j) : Continuous (d2f i j) :=
    (partial_smooth (k := 0) (hd j) (df := fun i => d2f i j) (fun i => hd2f i j) i).continuous
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F ((1 / 2) * ∑ i, ∑ j, (SX i j - SY i j) *
        ∫ x, d2f i j x ∂ν t) t := by
    have hD : ContinuousAt D t := by
      have ht₁ : 0 < t := ht.1
      have ht₂ : 0 < 1 - t := sub_pos.mpr ht.2
      unfold D velocity
      fun_prop (disch := positivity)
    have hv : ∀ᶠ s in nhds t, ∀ x, HasDerivAt (fun r => L r x) (D s x) s :=
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun _ hs => path_deriv X Y hs
    have h := expect_deriv (hf.differentiable (by norm_num)) hdf
      (fun i => (hd i).continuous) hgrowth_f hgrowth_df hL.continuousAt hD hv
    have hnear : F =ᶠ[nhds t] G :=
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun s hs =>
        hFG (Ioo_subset_Icc_self hs)
    apply HasDerivAt.congr_of_eventuallyEq _ hnear
    convert! h using 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [row (L t) (D t) j ((hd j).differentiable one_ne_zero)
      (df := fun i => d2f i j) (fun i => hd2f i j) (fun i => h2 i j)
      (hgrowth_df j) (fun i => hgrowth_d2f i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he t (Ioo_subset_Icc_self ht) _ (h2 i j)]
    unfold L D path velocity
    rw [hXY]
    have hx := (Real.sqrt_pos.mpr ht.1).ne'
    have hy := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ F (Ioo 0 1) :=
    fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  refine ⟨hc, hdiff, fun t ht => (hder t ht).deriv, ?_⟩
  intro A B _ heq ha hfa hb hfb
  have hsign (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : deriv F t ≤ 0 := by
    rw [(hder t ht).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ =>
      Finset.sum_nonpos fun j _ => ?_)
    by_cases hA : (i, j) ∈ A
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha i j hA))
        (integral_nonneg fun x => hfa i j x hA)
    by_cases hB : (i, j) ∈ B
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hb i j hB))
        (integral_nonpos fun x => hfb i j x hB)
    simp [heq i j (by simp [hA, hB])]
  refine ⟨hsign, ?_⟩
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hc
    (by rwa [interior_Icc]) (by rwa [interior_Icc])
  simpa [F, ν] using hanti (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one

end ProbabilityTheory
