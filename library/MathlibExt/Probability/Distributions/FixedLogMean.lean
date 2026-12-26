/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Probability.Distributions.LogNormal
import MathlibExt.Probability.Distributions.CochranIndependence

/-!
# A Gaussian prior with fixed geometric mean

On the log scale, conditioning independent equal-variance Gaussians on their mean leaves their
centered residuals unchanged. The conditional laws below are versions: a regular conditional
law is unique only almost everywhere, not at a prescribed value of a continuously distributed
mean. The affine construction nevertheless defines a particular version at every real log mean.

Source: N. Eling, A. C. Richard, S. Richardson, J. C. Marioni and C. A. Vallejos,
“Correcting the Mean-Variance Dependency for Differential Variability Testing Using Single-Cell
RNA Sequencing Data”, *Cell Systems* 7 (2018), 284–294.e12, STAR Methods: “Identifiability and
Prior Specification”, equations (39)–(40), and “A Correlated Prior to Satisfy the Identifiability
Restriction”, Propositions 1–3, equations (41)–(53).
<https://doi.org/10.1016/j.cels.2018.06.011>
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped NNReal

namespace ProbabilityTheory.FixedLogMean

variable {q : ℕ} {J : Type*}

/-- The projected log vector: translate the scaled centered residuals to log mean `m`. -/
noncomputable def logVector (m a : ℝ) (z : Fin q → ℝ) : EuclideanSpace ℝ (Fin q) :=
  toLp 2 fun i => m + a * (z i - (∑ j, z j) / q)

/-- The covariance block for coordinates selected without replacement. Its denominator is the
original dimension `q`, not the dimension of the block. The scale `a` is a standard deviation
when nonnegative; only its square enters the covariance. -/
noncomputable def covBlock [DecidableEq J] (q : ℕ) (a : ℝ) : Matrix J J ℝ :=
  of fun i j => a ^ 2 * ((if i = j then 1 else 0) - (1 : ℝ) / q)

private noncomputable def rows (e : J → Fin q) (a : ℝ) : Matrix J (Fin q) ℝ :=
  of fun i k => a * ((if e i = k then 1 else 0) - (1 : ℝ) / q)

private theorem rows_apply_vec (e : J → Fin q) (a : ℝ) (z : Fin q → ℝ) (i : J) :
    (rows e a *ᵥ z) i = a * (z (e i) - (∑ k, z k) / q) := by
  classical
  simp only [rows, mulVec, dotProduct, of_apply, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

private theorem sum_row (hq : 0 < q) (e : J → Fin q) (a : ℝ) (i : J) :
    ∑ k, rows e a i k = 0 := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [rows, ← Finset.mul_sum, Finset.sum_sub_distrib, h]

private theorem gram_entry {K : Type*} (hq : 0 < q) (e : J → Fin q) (f : K → Fin q)
    (a : ℝ) (i : J) (j : K) :
    (rows e a * (rows f a)ᵀ) i j = a ^ 2 * ((if e i = f j then 1 else 0) - 1 / (q : ℝ)) := by
  change (rows e a *ᵥ (rows f a j)) i = _
  rw [rows_apply_vec, sum_row hq]
  simp only [rows, of_apply, zero_div, sub_zero, eq_comm (a := f j) (b := e i)]
  ring

private theorem gram [DecidableEq J] (hq : 0 < q) (e : J ↪ Fin q) (a : ℝ) :
    rows e a * (rows e a)ᵀ = covBlock q a := by
  ext i j
  rw [gram_entry hq]
  simp [covBlock]

/-- Every selected covariance block is positive semidefinite; in particular the full Gaussian
uses its stated covariance, not the fallback value for inadmissible matrices. -/
theorem covariance_posSemidef [DecidableEq J] (hq : 0 < q) (e : J ↪ Fin q) (a : ℝ) :
    (covBlock q a : Matrix J J ℝ).PosSemidef := by
  rw [← gram hq e]
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (rows e a)

/-- For a finite index type `J` with decidable equality, if `a ≠ 0` and
`(covBlock q a *ᵥ z) i = 0`, then `z i` is the sum of all coordinates of `z` divided by `q`. -/
private theorem eq_of_covBlock_mulVec_eq_zero [Fintype J] [DecidableEq J] {a : ℝ} (ha : a ≠ 0)
    {z : J → ℝ} {i : J} (h : (covBlock q a *ᵥ z) i = 0) : z i = (∑ j, z j) / q := by
  simpa [covBlock, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ite_mul, ha, sub_eq_zero, div_eq_inv_mul] using h

/-- Deleting at least one coordinate leaves a nonsingular covariance when `a ≠ 0`. -/
theorem covariance_posDef [Fintype J] [DecidableEq J] (e : J ↪ Fin q)
    (hlt : Fintype.card J < q) {a : ℝ} (ha : a ≠ 0) : (covBlock q a : Matrix J J ℝ).PosDef := by
  have hq : 0 < q := Nat.zero_lt_of_lt hlt
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply (covariance_posSemidef hq e a).posDef_iff_mulVec_injective.mpr
  apply (covBlock q a : Matrix J J ℝ).mulVecLin.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have he (i : J) : z i = (∑ j, z j) / q := eq_of_covBlock_mulVec_eq_zero ha (congrFun hz i)
  let t := (∑ j, z j) / q
  have ht : (q : ℝ) * t = ∑ j, z j := by dsimp [t]; field_simp
  have hs : (∑ j, z j) = (Fintype.card J : ℝ) * t := by
    calc ∑ j, z j = ∑ _ : J, t := Finset.sum_congr rfl fun j _ => he j
         _ = _ := by simp
  have hn' : (q : ℝ) - Fintype.card J ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have hzero : ((q : ℝ) - Fintype.card J) * t = 0 := by rw [sub_mul, ht, hs, sub_self]
  ext i
  exact (he i).trans ((mul_eq_zero.mp hzero).resolve_left hn')

private theorem linear_image [Fintype J] [DecidableEq J] (A : Matrix J (Fin q) ℝ) :
    (Measure.pi fun _ : Fin q => gaussianReal 0 1).map (fun z => toLp 2 (A *ᵥ z)) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have h := MetaMathlibExt.map_toEuclideanLin_multivariateGaussian A
    (0 : EuclideanSpace ℝ (Fin q)) (Matrix.PosSemidef.one (n := Fin q) (R := ℝ))
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map
    (MetaMathlibExt.continuous_toEuclideanLin A).measurable (by fun_prop)] at h
  have hfun : toEuclideanLin A ∘ toLp 2 = fun z => toLp 2 (A *ᵥ z) := by
    funext z
    apply WithLp.ofLp_injective
    simp [Matrix.toLin'_apply]
  simpa only [hfun, map_zero, Matrix.mul_one] using h

/-- The Gaussian marginal on any injectively selected coordinates of the constrained log vector.
The identity selects the full (singular) law, and deleting a reference selects its marginal. -/
theorem marginal [Fintype J] [DecidableEq J] (hq : 0 < q) (e : J ↪ Fin q) (m a : ℝ) :
    (Measure.pi fun _ : Fin q => gaussianReal 0 1).map
        (fun z => toLp 2 (fun j => logVector m a z (e j))) =
      multivariateGaussian (toLp 2 fun _ : J => m) (covBlock q a) := by
  let A := rows e a
  let b : EuclideanSpace ℝ J := toLp 2 fun _ => m
  have hg : A * Aᵀ = covBlock q a := gram hq e a
  have hf : (fun z => toLp 2 (fun j => logVector m a z (e j))) =
      (b + ·) ∘ (fun z => toLp 2 (A *ᵥ z)) := by
    funext z
    ext j
    exact congrArg (m + ·) (rows_apply_vec e a z j).symm
  rw [hf, ← Measure.map_map (measurable_const_add b) (by
    apply (MeasurableEquiv.toLp 2 (_)).measurable.comp
    fun_prop (disch := measurability)), linear_image, MetaMathlibExt.map_add_multivariateGaussian,
    hg, add_zero]

local notation "γ[" n "]" => (Measure.pi fun _ : Fin n => gaussianReal 0 1)

/-- For any finite dimension and real scale `a`, exponentiating `a` times independent standard
normals gives independent positive log-normal factors, each with log mean zero and common log
variance `a²`. This product law is the prior before imposing a geometric-mean constraint. -/
theorem unconstrained (q : ℕ) (a : ℝ) :
    γ[q].map (fun z i => Real.exp (a * z i)) =
      Measure.pi (fun _ : Fin q => logNormalMeasure 0 (NNReal.mk (a ^ 2) (sq_nonneg _))) := by
  rw [Measure.pi_map_pi (f := fun _ : Fin q => fun t : ℝ => Real.exp (a * t))
    (fun _ => by fun_prop)]
  congr 1
  funext i
  unfold logNormalMeasure
  rw [show (fun t : ℝ => Real.exp (a * t)) = Real.exp ∘ (a * ·) from rfl,
    ← Measure.map_map Real.measurable_exp (measurable_const_mul a), gaussianReal_map_const_mul]
  simp

/-- On positive factors the geometric-mean restriction is precisely the sample-log-mean
restriction. Dimension zero is excluded. -/
theorem geometric_mean_iff {u : Fin (q + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {u₀ : ℝ} (h₀ : 0 < u₀) :
    (∏ i, u i) ^ (1 / ((q + 1 : ℕ) : ℝ)) = u₀ ↔
      (∑ i, Real.log (u i)) / (q + 1 : ℕ) = Real.log u₀ := by
  have hp : 0 < ∏ i, u i := Finset.prod_pos fun i _ => hu i
  rw [← Real.exp_log h₀, Real.rpow_def_of_pos hp, Real.exp_eq_exp, Real.log_prod
    (fun i _ => (hu i).ne'), Real.log_exp]
  ring_nf

/-- All realizations lie on the prescribed hyperplane, including when the scale is zero. -/
theorem logVector_sum (hq : 0 < q) (m a : ℝ) (z : Fin q → ℝ) :
    ∑ i, logVector m a z i = q * m := by
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [logVector, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hn,
    mul_comm (q : ℝ)]

private theorem full_law (hq : 0 < q) (m a : ℝ) :
    γ[q].map (logVector m a) =
      multivariateGaussian (toLp 2 fun _ => m) (covBlock q a) :=
  marginal hq (Function.Embedding.refl (Fin q)) m a

/-- The law with mean `m` is carried by the hyperplane with sum `q m`, not by all of `ℝ^q`. -/
theorem concentrated (hq : 0 < q) (m a : ℝ) :
    ∀ᵐ x ∂multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a),
      ∑ i, x i = q * m := by
  rw [← full_law hq, ae_map_iff (by unfold logVector; fun_prop)
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact Filter.Eventually.of_forall (logVector_sum hq m a)

/-- For `q > 0`, scale independent standard normals by `a : ℝ` to obtain log coordinates of
mean zero and common variance `a²`. Given their sample mean `m`, their conditional law is
Gaussian with mean `m` in every coordinate and covariance `covBlock q a`, for almost every `m`
under the law of the sample mean. -/
theorem given_mean (hq : 0 < q) (a : ℝ) :
    let Y := fun z : Fin q → ℝ => (∑ i, a * z i) / q
    ∀ᵐ m ∂γ[q].map Y,
      condDistrib (fun z : Fin q → ℝ => toLp 2 fun i => a * z i) Y γ[q] m =
        multivariateGaussian (toLp 2 fun _ => m) (covBlock q a) := by
  let Y := fun z : Fin q → ℝ => (∑ i, a * z i) / q
  let b := fun t : ℝ => toLp 2 fun _ : Fin q => t
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hZ : Measurable (logVector (q := q) 0 a) := by unfold logVector; fun_prop
  have hi := (indepFun_sampleMean_residual (n := q) 0 1).comp
    (φ := fun t => a * t) (ψ := fun x => toLp 2 fun i : Fin q => a * x i)
    (by fun_prop) (by fun_prop)
  have hind : IndepFun Y (logVector 0 a) γ[q] := by
    convert hi using 1 <;> ext <;> simp [Y, logVector, ← Finset.mul_sum]; ring
  have h := MetaMathlibExt.condDistrib_add_of_indepFun hY hZ hind hb
  have heq : (fun z => b (Y z) + logVector 0 a z) =
      (fun z : Fin q → ℝ => toLp 2 fun i => a * z i) := by
    funext z
    ext i
    change (∑ j, a * z j) / q + (0 + a * (z i - (∑ j, z j) / q)) = _
    rw [← Finset.mul_sum]
    ring
  rw [heq] at h
  filter_upwards [h] with m hm
  rw [hm, MetaMathlibExt.noiseKernel_apply, full_law hq,
    MetaMathlibExt.map_add_multivariateGaussian]
  congr 1
  ext j
  exact add_zero m

/-- Once the other coordinates are known, a reference coordinate is determined exactly. -/
theorem reference_value (r : Fin q) (m a : ℝ) (z : Fin q → ℝ) :
    logVector m a z r = q * m - ∑ j ∈ Finset.univ.erase r, logVector m a z j := by
  have hs := Finset.sum_erase_add (s := Finset.univ) (fun j => logVector m a z j)
    (Finset.mem_univ r)
  rw [logVector_sum (Nat.zero_lt_of_lt r.isLt)] at hs
  linarith

/-- The `q-1` remaining coordinates parametrize the affine hyperplane without redundancy.
In dimension one the parameter space has no coordinates. -/
noncomputable def referenceChart (r : Fin q) (m : ℝ) :
    (↥(Finset.univ.erase r) → ℝ) ≃ {x : Fin q → ℝ // ∑ j, x j = q * m} where
  toFun u := ⟨fun j => if h : j ∈ Finset.univ.erase r then u ⟨j, h⟩ else q * m - ∑ k, u k, by
    rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ r)]
    simp only [Finset.notMem_erase, dite_false]
    rw [← Finset.sum_coe_sort]
    simp⟩
  invFun x j := x.1 j
  left_inv u := by funext j; simp [j.property]
  right_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Finset.univ.erase r
    · simp [hj]
    · have he : j = r := by simpa using hj
      subst j
      simp only [Finset.notMem_erase, dite_false, Finset.sum_coe_sort]
      have hs := Finset.sum_erase_add (s := Finset.univ) x.val (Finset.mem_univ r)
      rw [x.property] at hs
      linarith

/-- Under the constrained Gaussian, the conditional law of a reference coordinate is Dirac at
`q m` minus the sum of all retained coordinates. -/
theorem given_others (r : Fin q) (m a : ℝ) :
    let P := multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a)
    let Y := fun x : EuclideanSpace ℝ (Fin q) => fun j : ↥(Finset.univ.erase r) => x j
    ∀ᵐ y ∂P.map Y, condDistrib (fun x => x r) Y P y = .dirac (q * m - ∑ j, y j) := by
  let P := multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a)
  let Y := fun x : EuclideanSpace ℝ (Fin q) => fun j : ↥(Finset.univ.erase r) => x j
  let f := fun y : ↥(Finset.univ.erase r) → ℝ => q * m - ∑ j, y j
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hf : Measurable f := by dsimp [f]; fun_prop
  have he : (fun x : EuclideanSpace ℝ (Fin q) => x r) =ᵐ[P] f ∘ Y := by
    filter_upwards [concentrated (Nat.zero_lt_of_lt r.isLt) m a] with x hx
    have hs := Finset.sum_erase_add (s := Finset.univ) (fun j => x j) (Finset.mem_univ r)
    rw [hx] at hs
    change x r = q * m - ∑ j : ↥(Finset.univ.erase r), x j
    rw [Finset.sum_coe_sort]
    linarith
  have h := condDistrib_comp_self (μ := P) hY.aemeasurable hf
  rw [← condDistrib_congr_left (X := Y) he] at h
  filter_upwards [h] with y hy
  exact hy.trans (Kernel.deterministic_apply ..)

private noncomputable def contrast (i r : Fin q) (a : ℝ) : Matrix Unit (Fin q) ℝ :=
  of fun _ k => (a / 2) * ((if i = k then 1 else 0) - (if r = k then 1 else 0))

private theorem contrast_apply (i r : Fin q) (a : ℝ) (z : Fin q → ℝ) :
    (contrast i r a *ᵥ z) () = a / 2 * (z i - z r) := by
  simp [contrast, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ite_mul]

private theorem contrast_variance (i r : Fin q) (hir : i ≠ r) (a : ℝ) :
    (contrast i r a * (contrast i r a)ᵀ) () () = a ^ 2 / 2 := by
  change (contrast i r a *ᵥ (contrast i r a ())) () = _
  rw [contrast_apply]
  simp [contrast, hir, Ne.symm hir]
  ring

private theorem contrast_law (i r : Fin q) (hir : i ≠ r) (a : ℝ) :
    γ[q].map (fun z => (contrast i r a *ᵥ z) ()) = gaussianReal 0 (a ^ 2 / 2).toNNReal := by
  let D := contrast i r a
  have hp : (D * Dᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose D
  have h := (measurePreserving_eval_multivariateGaussian (μ := 0) hp (i := ())).map_eq
  rw [← linear_image D, Measure.map_map (by fun_prop) (by
    apply (MeasurableEquiv.toLp 2 (_)).measurable.comp
    fun_prop (disch := measurability))] at h
  simpa only [D, contrast_variance i r hir, PiLp.zero_apply, Function.comp_def, ofLp_toLp] using h

private abbrev rest (i r : Fin q) := (Finset.univ.erase r).erase i

private theorem pair_center (i r : Fin q) (hir : i ≠ r) (m a : ℝ) (z : Fin q → ℝ) :
    logVector m a z i = (q * m - ∑ j : ↥(rest i r), logVector m a z j) / 2 +
      (contrast i r a *ᵥ z) () := by
  rw [Finset.sum_coe_sort, contrast_apply]
  have h₁ := reference_value r m a z
  have h₂ := Finset.sum_erase_add (s := Finset.univ.erase r) (fun k => logVector m a z k)
    (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
  have h₃ : logVector m a z i - logVector m a z r = a * (z i - z r) := by
    change (m + a * _) - (m + a * _) = _
    ring
  dsimp only [rest]
  linarith

/-- Transport along `f`: for finite `ν`, `P` with `ν.map f = P`, measurable `f`, `X`, `Y` and `Y`
valued in a nonempty standard Borel space, `condDistrib (Y ∘ f) (X ∘ f) ν =ᵐ[ν.map (X ∘ f)] κ`
implies `condDistrib Y X P =ᵐ[P.map X] κ`. -/
private theorem condDistrib_ae_eq_of_map {α β γ Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {ν : Measure γ} [IsFiniteMeasure ν] {P : Measure α} [IsFiniteMeasure P]
    {f : γ → α} {X : α → β} {Y : α → Ω} (hf : Measurable f) (hp : ν.map f = P)
    (hX : Measurable X) (hY : Measurable Y) {κ : β → Measure Ω}
    (h : condDistrib (Y ∘ f) (X ∘ f) ν =ᵐ[ν.map (X ∘ f)] κ) :
    condDistrib Y X P =ᵐ[P.map X] κ := by
  subst hp
  rw [Measure.map_map hX hf]
  exact (condDistrib_map hX.aemeasurable hY.aemeasurable hf.aemeasurable).trans h

/-- Let the `q ≥ 2` log coordinates have the joint Gaussian law `N(m·1, a²(I − 11ᵀ/q))`,
where `m, a : ℝ` and `1` is the all-ones vector. Omit two distinct indices `i` and `r`. For
almost every retained log vector `y` under its marginal law, the conditional law of coordinate
`i` given `y` is Gaussian with mean `(q * m - ∑ j, y j) / 2` and variance `a² / 2`. The sum
is over the retained coordinates only. Interchanging `i` and `r` gives the other conditional.
For `q = 2` the sum is empty. -/
theorem given_all_but_two (i r : Fin q) (hir : i ≠ r) (m a : ℝ) :
    let P := multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a)
    let Y := fun x : EuclideanSpace ℝ (Fin q) => fun j : ↥((Finset.univ.erase r).erase i) => x j
    ∀ᵐ y ∂P.map Y, condDistrib (fun x => x i) Y P y =
      gaussianReal ((q * m - ∑ j, y j) / 2) (a ^ 2 / 2).toNNReal := by
  let X := logVector (q := q) m a
  let Y := fun x : EuclideanSpace ℝ (Fin q) => fun j : ↥(rest i r) => x j
  let D := contrast i r a
  let B := rows (fun j : ↥(rest i r) => j.val) a
  let f := fun y : ↥(rest i r) → ℝ => (q * m - ∑ j, y j) / 2
  have hq := Nat.zero_lt_of_lt r.isLt
  have hX : Measurable X := by unfold X logVector; fun_prop
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hDB : D * Bᵀ = 0 := by
    ext u j
    cases u
    change (contrast i r a *ᵥ (B j)) () = 0
    rw [contrast_apply]
    have hj := Finset.mem_erase.mp j.property
    have hjr := (Finset.mem_erase.mp hj.2).1
    simp [B, rows, hj.1, hjr]
  have hsum : Measurable (fun (y : ↥(rest i r) → ℝ) j => m + y j) := by fun_prop
  have hev : Measurable (fun d : Unit → ℝ => d ()) := measurable_pi_apply (X := fun _ => ℝ) ()
  have hind := (indepFun_mulVec_mulVec_pi_gaussianReal hDB).symm.comp hsum hev
  have hobs : (fun z j => m + (B *ᵥ z) j) = Y ∘ X := by
    funext z j
    exact congrArg (m + ·) (rows_apply_vec _ a z j)
  have hi : IndepFun (Y ∘ X) (fun z => (D *ᵥ z) ()) γ[q] := by rw [← hobs]; exact hind
  have hk := MetaMathlibExt.condDistrib_add_of_indepFun (hY.comp hX)
    (by dsimp [D]; simp_rw [contrast_apply]; fun_prop) hi hf
  have he : (fun z => f ((Y ∘ X) z) + (D *ᵥ z) ()) = (fun x => x i) ∘ X := by
    funext z
    exact (pair_center i r hir m a z).symm
  rw [he] at hk
  refine condDistrib_ae_eq_of_map hX (full_law hq m a) hY (by fun_prop) ?_
  filter_upwards [hk] with y hy
  rw [hy, MetaMathlibExt.noiseKernel_apply, contrast_law i r hir,
    gaussianReal_map_const_add, zero_add]

private theorem square_block_eq (q : ℕ) (a : ℝ) :
    (covBlock q a : Matrix (Fin q) (Fin q) ℝ) = rows id (a ^ 2) := rfl

/-- The covariance annihilates exactly the constant vectors when the scale is nonzero. -/
theorem covariance_kernel (hq : 0 < q) {a : ℝ} (ha : a ≠ 0) :
    LinearMap.ker (covBlock q a : Matrix (Fin q) (Fin q) ℝ).mulVecLin =
      Submodule.span ℝ {(fun _ : Fin q => (1 : ℝ))} := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · intro hz
    refine ⟨(∑ j, z j) / q, funext fun i => ?_⟩
    simpa using (eq_of_covBlock_mulVec_eq_zero (z := z) (i := i) ha (congrFun hz i)).symm
  · rintro ⟨t, rfl⟩
    ext i
    rw [Matrix.mulVecLin_apply, square_block_eq, rows_apply_vec]
    simp [hn, mul_comm (q : ℝ)]

/-- A positive-variance prior in nonempty dimension has covariance rank exactly `q - 1`. -/
theorem covariance_rank (hq : 0 < q) {a : ℝ} (ha : a ≠ 0) :
    (covBlock q a : Matrix (Fin q) (Fin q) ℝ).rank = q - 1 := by
  have h1 : (fun _ : Fin q => (1 : ℝ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0, hq⟩)
  have h := (covBlock q a : Matrix (Fin q) (Fin q) ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [covariance_kernel hq ha, finrank_span_singleton h1, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  rw [← Matrix.finrank_range_mulVecLin (covBlock q a : Matrix (Fin q) (Fin q) ℝ)]
  omega

/-- The zero-scale extension is Dirac at the constant vector, for every specified mean.
This extension does not assert uniqueness of conditioning away from the observed mean. -/
theorem zero_scale (q : ℕ) (m : ℝ) :
    multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q 0) =
      .dirac (toLp 2 fun _ : Fin q => m) := by
  have hz : (covBlock q 0 : Matrix (Fin q) (Fin q) ℝ) = 0 := by ext; simp [covBlock]
  simp [hz, multivariateGaussian]

/-- Selecting coordinates of the constrained Gaussian by an injection `e` gives a Gaussian
marginal with the corresponding principal covariance block, still with denominator `q`. -/
theorem restrict_law [Fintype J] [DecidableEq J] (hq : 0 < q) (e : J ↪ Fin q) (m a : ℝ) :
    (multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a)).map
        (fun x => toLp 2 fun j => x (e j)) =
      multivariateGaussian (toLp 2 fun _ : J => m) (covBlock q a) := by
  rw [← full_law hq, Measure.map_map (by fun_prop) (by unfold logVector; fun_prop)]
  exact marginal hq e m a

/-- A pointwise version of the conditional prior, defined by translating the same Gaussian
residual law at every observed log mean. -/
noncomputable def priorKernel (q : ℕ) (a : ℝ) : Kernel ℝ (EuclideanSpace ℝ (Fin q)) :=
  MetaMathlibExt.noiseKernel (fun m => toLp 2 fun _ : Fin q => m) (by fun_prop)
    (multivariateGaussian 0 (covBlock q a))

instance (q : ℕ) (a : ℝ) : IsMarkovKernel (priorKernel q a) := by
  unfold priorKernel
  infer_instance

theorem priorKernel_apply (q : ℕ) (a m : ℝ) : priorKernel q a m =
    multivariateGaussian (toLp 2 fun _ : Fin q => m) (covBlock q a) := by
  rw [priorKernel, MetaMathlibExt.noiseKernel_apply, MetaMathlibExt.map_add_multivariateGaussian,
    add_zero]

/-- For `q > 0` independent positive log-normal factors, each with log mean zero and common
log variance `a²` (`a : ℝ`), `priorKernel q a` is a version of the conditional law of the log
vector given its sample log mean. The kernels agree almost everywhere under the law of that
mean, not necessarily at each prescribed value. -/
theorem given_log_normal_mean (hq : 0 < q) (a : ℝ) :
    let P := Measure.pi (fun _ : Fin q => logNormalMeasure 0 (NNReal.mk (a ^ 2) (sq_nonneg _)))
    let X := fun u : Fin q → ℝ => toLp 2 fun i => Real.log (u i)
    let Y := fun u : Fin q → ℝ => (∑ i, Real.log (u i)) / q
    condDistrib X Y P =ᵐ[P.map Y] priorKernel q a := by
  let X := fun u : Fin q → ℝ => toLp 2 fun i => Real.log (u i)
  let Y := fun u : Fin q → ℝ => (∑ i, Real.log (u i)) / q
  let g := fun (z : Fin q → ℝ) i => Real.exp (a * z i)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hx : Measurable X := by dsimp [X]; fun_prop
  have hy : Measurable Y := by dsimp [Y]; fun_prop
  have h₁ : X ∘ g = fun z => toLp 2 fun i => a * z i := by ext; simp [X, g]
  have h₂ : Y ∘ g = fun z => (∑ i, a * z i) / q := by ext; simp [Y, g]
  refine condDistrib_ae_eq_of_map hg (unconstrained q a) hy hx ?_
  rw [h₁, h₂]
  filter_upwards [given_mean hq a] with m h
  rw [h, priorKernel_apply]

end ProbabilityTheory.FixedLogMean
