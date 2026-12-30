/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeSystem
public import MathlibExt.Probability.RandomMatrix.TracyWidom.PainleveTwo

import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeLimit
import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeNormalization

/-!
# The Tracy–Widom limit for Gaussian matrices of all shapes

## Main definitions

* `opNormSqCdf` : the distribution function of the squared operator norm of a matrix with
  independent standard Gaussian entries.
* `centring`, `scaling` : the centring `(√x + √y)²` and the scale `(√x + √y) (1/√x + 1/√y)^{1/3}`.

## Main results

* `tendsto_opNormSqCdf` : the limit law of the squared operator norm of an `n × p` matrix with
  independent standard Gaussian entries as `n, p → ∞`, with no assumption on `n / p`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory Matrix

namespace MathlibExt.Probability.TracyWidom

noncomputable section

section Shapes

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

/-- The real matrices `X` with rows indexed by `α` and columns by `β` such that
`∑ₐ (∑_b X_{ab} w_b)² ≤ t ∑_b w_b²` for every `w`; for `t ≥ 0`, these are the matrices with
Euclidean operator norm at most `√t`. -/
def opNormSqLE (α β : Type*) [Fintype α] [Fintype β] (t : ℝ) : Set (α × β → ℝ) :=
  {X | ∀ w : β → ℝ, ∑ a, (∑ b, X (a, b) * w b) ^ 2 ≤ t * ∑ b, w b ^ 2}

/-- The probability that a matrix with independent standard Gaussian entries, rows indexed by `α`
and columns by `β`, lies in `opNormSqLE α β t`. -/
def opNormSqCdf (α β : Type*) [Fintype α] [Fintype β] (t : ℝ) : ℝ :=
  (Measure.pi fun _ : α × β => gaussianReal 0 1).real (opNormSqLE α β t)

private lemma measurableSet_opNormSqLE (t : ℝ) : MeasurableSet (opNormSqLE α β t) := by
  have h : opNormSqLE α β t
      = ⋂ w : β → ℝ, {X | ∑ a, (∑ b, X (a, b) * w b) ^ 2 ≤ t * ∑ b, w b ^ 2} := by
    ext; simp [opNormSqLE]
  have h2 : IsClosed (opNormSqLE α β t) := by
    rw [h]
    exact isClosed_iInter fun w => isClosed_le (by fun_prop) continuous_const
  exact h2.measurableSet

-- Composing with an injection preserves the Gaussian product measure.
private lemma measurePreserving_comp_injective {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ι' → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (X : ι → ℝ) i' => X (f i')) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have h1 : iIndepFun (fun (i : ι) (X : ι → ℝ) => X i) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := h1.precomp hf
  refine ⟨by fun_prop, ?_⟩
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i' (X : ι → ℝ) => X (f i'))
    (μ := Measure.pi fun _ : ι => μ) (fun i' => (measurable_pi_apply (f i')).aemeasurable)).1 h2
  rw [h3]
  congr 1
  funext i'
  exact (measurePreserving_eval (fun _ : ι => μ) (f i')).map_eq

private lemma opNormSqCdf_mono (α β : Type*) [Fintype α] [Fintype β] :
    Monotone (opNormSqCdf α β) := by
  intro s t hst
  refine measureReal_mono (fun X hX w => (hX w).trans ?_)
  exact mul_le_mul_of_nonneg_right hst (Finset.sum_nonneg fun b _ => sq_nonneg _)

-- A larger matrix has a larger norm.
private lemma opNormSqCdf_le_of_injective {f : α' → α} {g : β' → β} (hf : Function.Injective f)
    (hg : Function.Injective g) (t : ℝ) : opNormSqCdf α β t ≤ opNormSqCdf α' β' t := by
  classical
  have h1 := measurePreserving_comp_injective (gaussianReal 0 1) (f := Prod.map f g) (hf.prodMap hg)
  have h2 : opNormSqCdf α' β' t = (Measure.pi fun _ : α × β => gaussianReal 0 1).real
      ((fun (X : α × β → ℝ) i' => X (Prod.map f g i')) ⁻¹' opNormSqLE α' β' t) := by
    rw [opNormSqCdf, measureReal_def, measureReal_def, h1.measure_preimage
      (measurableSet_opNormSqLE t).nullMeasurableSet]
  rw [h2]
  refine measureReal_mono fun X hX w => ?_
  -- extend the test vector by zero
  set w' : β → ℝ := fun b => ∑ b', if g b' = b then w b' else 0 with hw'
  have e1 : ∀ h : β → ℝ, ∑ b, h b * w' b = ∑ b', h (g b') * w b' := by
    intro h
    simp only [hw', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp
  have e2 : ∀ b', w' (g b') = w b' := by
    intro b'
    simp only [hw']
    rw [Finset.sum_eq_single b']
    · simp
    · intro b'' _ hne; exact ite_eq_right fun h => hne (hg h)
    · simp
  have e3 : ∑ b, w' b ^ 2 = ∑ b', w b' ^ 2 := by
    have := e1 w'
    simp only [e2] at this
    simpa [sq] using this
  have h3 := hX w'
  rw [e3] at h3
  refine le_trans ?_ h3
  simp only [Prod.map]
  calc ∑ a', (∑ b', X (f a', g b') * w b') ^ 2 = ∑ a', (∑ b, X (f a', b) * w' b) ^ 2 := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [e1 fun b => X (f a', b)]
    _ = ∑ a ∈ Finset.univ.image f, (∑ b, X (a, b) * w' b) ^ 2 := by
        rw [Finset.sum_image fun x _ y _ h => hf h]
    _ ≤ ∑ a, (∑ b, X (a, b) * w' b) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

private lemma transpose_mem_opNormSqLE {t : ℝ} (ht : 0 ≤ t) {X : α × β → ℝ}
    (h : X ∈ opNormSqLE α β t) :
    (fun i => X (Prod.swap i)) ∈ opNormSqLE β α t := by
  intro v
  simp only [Prod.swap_prod_mk]
  set S := ∑ b, (∑ a, X (a, b) * v a) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : S = ∑ a, v a * ∑ b, X (a, b) * ∑ a', X (a', b) * v a' := by
    rw [hS]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => ?_
    ring
  have h2 : S ^ 2 ≤ (∑ a, v a ^ 2) * (t * S) := by
    calc S ^ 2 = (∑ a, v a * ∑ b, X (a, b) * ∑ a', X (a', b) * v a') ^ 2 := by rw [← h1]
      _ ≤ (∑ a, v a ^ 2) * ∑ a, (∑ b, X (a, b) * ∑ a', X (a', b) * v a') ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (h _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases hS0.eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg ht (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · nlinarith

private lemma opNormSqCdf_swap {t : ℝ} (ht : 0 ≤ t) : opNormSqCdf α β t = opNormSqCdf β α t := by
  have h1 := measurePreserving_comp_injective (ι := α × β) (ι' := β × α) (gaussianReal 0 1)
    (f := Prod.swap) Prod.swap_injective
  have h2 : opNormSqCdf β α t = (Measure.pi fun _ : α × β => gaussianReal 0 1).real
      ((fun (X : α × β → ℝ) i' => X (Prod.swap i')) ⁻¹' opNormSqLE β α t) := by
    rw [opNormSqCdf, measureReal_def, measureReal_def, h1.measure_preimage
      (measurableSet_opNormSqLE t).nullMeasurableSet]
  have h3 : (fun (X : α × β → ℝ) i' => X (Prod.swap i')) ⁻¹' opNormSqLE β α t
      = opNormSqLE α β t := by
    refine Subset.antisymm (fun X hX => ?_) fun X hX => transpose_mem_opNormSqLE ht hX
    have h4 := transpose_mem_opNormSqLE ht (mem_preimage.1 hX)
    have h5 : (fun i : α × β => (fun i' : β × α => X (Prod.swap i')) (Prod.swap i)) = X := by
      funext i; simp only [Prod.swap_swap]
    rw [h5] at h4
    exact h4
  rw [h2, h3, opNormSqCdf]

private lemma mem_quadFormLE_iff {n p : ℕ} (t : ℝ) (c : Fin p → Fin n → ℝ) :
    ∑ j, vecMulVec (c j) (c j) ∈ quadFormLE n t
      ↔ ∀ w : Fin n → ℝ, ∑ j, (∑ i, c j i * w i) ^ 2 ≤ t * ∑ i, w i ^ 2 := by
  have e1 : ∀ w : Fin n → ℝ,
      w ⬝ᵥ ((∑ j, vecMulVec (c j) (c j)) *ᵥ w) = ∑ j, (∑ i, c j i * w i) ^ 2 := by
    intro w
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : vecMulVec (c j) (c j) *ᵥ w = (c j ⬝ᵥ w) • c j := by
      ext i
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm w, sq, dotProduct]
  have e2 : ∀ w : Fin n → ℝ, w ⬝ᵥ w = ∑ i, w i ^ 2 := fun w => by simp [dotProduct, sq]
  refine forall_congr' fun w => ?_
  rw [e1, e2]

private lemma measurePreserving_curry_gaussian (n p : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin p) (Fin n) ℝ)
      (Measure.pi fun _ : Fin p × Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin p => gaussianVec n) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  have h2 := Measure.infinitePi_map_curry (ι := Fin p) (κ := Fin n) (X := ℝ)
    (fun _ _ => gaussianReal 0 1)
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at h2
  refine h2.trans ?_
  congr 1
  funext _
  exact Measure.infinitePi_eq_pi _

-- `largestEigCdf` is the distribution function `opNormSqCdf` of the transposed matrix.
private lemma largestEigCdf_eq_opNormSqCdf (n p : ℕ) (t : ℝ) :
    largestEigCdf n p t = opNormSqCdf (Fin p) (Fin n) t := by
  have h1 := (measurePreserving_curry_gaussian n p).measure_preimage_equiv
    {c : Fin p → Fin n → ℝ | ∑ j, vecMulVec (c j) (c j) ∈ quadFormLE n t}
  have h2 : (MeasurableEquiv.curry (Fin p) (Fin n) ℝ) ⁻¹'
      {c : Fin p → Fin n → ℝ | ∑ j, vecMulVec (c j) (c j) ∈ quadFormLE n t}
          = opNormSqLE (Fin p) (Fin n) t := by
    ext X
    exact mem_quadFormLE_iff t _
  rw [h2] at h1
  rw [largestEigCdf, opNormSqCdf, measureReal_def, measureReal_def, h1]

/-- For `p > 0` and a real `n × p` matrix `X`, `sup_{‖v‖ = 1} ‖X v‖² ≤ t` if and only if
`‖X w‖² ≤ t ‖w‖²` for every `w ∈ ℝᵖ`. -/
lemma iSup_le_iff_mem_opNormSqLE {n p : ℕ} (hp : 0 < p) (X : Fin n × Fin p → ℝ) (t : ℝ) :
    (⨆ v : {v : EuclideanSpace ℝ (Fin p) // ‖v‖ = 1}, ∑ i, (∑ j, X (i, j) * v.1 j) ^ 2) ≤ t
      ↔ X ∈ opNormSqLE (Fin n) (Fin p) t := by
  have : Nonempty {v : EuclideanSpace ℝ (Fin p) // ‖v‖ = 1} :=
    ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩⟩
  have hn : ∀ v : EuclideanSpace ℝ (Fin p), ∑ j, v j ^ 2 = ‖v‖ ^ 2 := fun v =>
    (EuclideanSpace.real_norm_sq_eq v).symm
  have hbdd : BddAbove (range fun v : {v : EuclideanSpace ℝ (Fin p) // ‖v‖ = 1} =>
      ∑ i, (∑ j, X (i, j) * v.1 j) ^ 2) := by
    refine ⟨∑ i, ∑ j, X (i, j) ^ 2, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X (i, j)) fun j => v.1 j
    rw [hn, v.2, one_pow, mul_one] at h1
    exact h1
  rw [ciSup_le_iff hbdd]
  constructor
  · intro h w
    by_cases hw : (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin p)) = 0
    · have h1 : w = 0 := by
        funext j
        have := congrArg (fun v : EuclideanSpace ℝ (Fin p) => v j) hw
        simpa using this
      simp [h1]
    · set r := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin p))‖ with hr
      have hr0 : 0 < r := norm_pos_iff.2 hw
      have h1 := h ⟨r⁻¹ • WithLp.toLp 2 w, by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']⟩
      have h2 : ∀ i, ∑ j, X (i, j) * (r⁻¹ • WithLp.toLp 2 w : EuclideanSpace ℝ (Fin p)) j
          = r⁻¹ * ∑ j, X (i, j) * w j := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      simp only [h2, mul_pow] at h1
      rw [← Finset.mul_sum, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
      have h3 : ∑ j, w j ^ 2 = r ^ 2 := hn (WithLp.toLp 2 w)
      rw [h3, mul_comm t]; exact h1
  · intro h v
    have h1 := h fun j => v.1 j
    rw [hn, v.2, one_pow, mul_one] at h1
    exact h1

end Shapes

section Scale

/-- The number `(√x + √y)²`. -/
def centring (x y : ℝ) : ℝ := (√x + √y) ^ 2

/-- The number `(√x + √y) (1/√x + 1/√y)^{1/3}`. -/
def scaling (x y : ℝ) : ℝ := (√x + √y) * (1 / √x + 1 / √y) ^ (1 / 3 : ℝ)

private lemma centring_comm (x y : ℝ) : centring x y = centring y x := by
  unfold centring; rw [add_comm]

private lemma scaling_comm (x y : ℝ) : scaling x y = scaling y x := by
  unfold scaling; rw [add_comm (√x), add_comm (1 / √x)]

/-- For `x, y > 0`, the number `scaling x y = (√x + √y) (1/√x + 1/√y)^{1/3}` is positive. -/
lemma scaling_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < scaling x y := by
  have h1 := Real.sqrt_pos.2 hx; have h2 := Real.sqrt_pos.2 hy
  unfold scaling; positivity

private lemma edgeCentre_eq_centring (b j : ℕ) :
    edgeCentre b j = centring (shapeA b j) (shapeB j) := by
  have hA := shapeA_pos b j; have hB := shapeB_pos j
  unfold edgeCentre centring shapeMean
  rw [Real.sqrt_mul hA.le]
  linear_combination -(Real.sq_sqrt hA.le) - (Real.sq_sqrt hB.le)

private lemma edgeScale_eq_scaling (b j : ℕ) : edgeScale b j = scaling (shapeA b j) (shapeB j) := by
  have hA := shapeA_pos b j; have hB := shapeB_pos j
  have h1 := Real.sqrt_pos.2 hA; have h2 := Real.sqrt_pos.2 hB
  have h3 : edgeCentre b j ^ 2 / shapeMean b j
      = (√(shapeA b j) + √(shapeB j)) ^ 3 * (1 / √(shapeA b j) + 1 / √(shapeB j)) := by
    rw [edgeCentre_eq_centring]; unfold centring shapeMean; rw [Real.sqrt_mul hA.le]
    field_simp
    ring
  rw [edgeScale, h3, Real.mul_rpow (by positivity) (by positivity), scaling]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

variable {ι : Type*} {ℓ : Filter ι}

private lemma tendsto_div_of_abs_sub_le {x x' : ι → ℝ} {C : ℝ} (hx' : Tendsto x' ℓ atTop)
    (h : ∀ᶠ k in ℓ, |x k - x' k| ≤ C) : Tendsto (fun k => x k / x' k) ℓ (𝓝 1) := by
  have h1 : Tendsto (fun k => x k / x' k - 1) ℓ (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hx' (a := C))
    filter_upwards [h, hx'.eventually_gt_atTop 0] with k hk hk0
    have : x k / x' k - 1 = (x k - x' k) / x' k := by field_simp
    rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hk0]
    gcongr
  simpa using h1.add_const 1

-- Bounded perturbations of the shape do not change the limit law.
private lemma tendsto_scale {x y x' y' : ι → ℝ} {C : ℝ} (hx' : Tendsto x' ℓ atTop)
    (hy' : Tendsto y' ℓ atTop) (h1 : ∀ᶠ k in ℓ, |x k - x' k| ≤ C)
    (h2 : ∀ᶠ k in ℓ, |y k - y' k| ≤ C) (s : ℝ) :
    Tendsto (fun k => (centring (x k) (y k) + scaling (x k) (y k) * s - centring (x' k) (y' k))
      / scaling (x' k) (y' k)) ℓ (𝓝 s) := by
  have hsx := Real.tendsto_sqrt_atTop.comp hx'
  have hsy := Real.tendsto_sqrt_atTop.comp hy'
  have hx : Tendsto x ℓ atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun k => x' k - C) ?_
        (tendsto_atTop_add_const_right _ _ hx')
    filter_upwards [h1] with k hk; linarith [(abs_le.1 hk).1]
  have hy : Tendsto y ℓ atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun k => y' k - C) ?_
        (tendsto_atTop_add_const_right _ _ hy')
    filter_upwards [h2] with k hk; linarith [(abs_le.1 hk).1]
  -- the two ratios of roots
  have rx : Tendsto (fun k => √(x' k) / √(x k)) ℓ (𝓝 1) := by
    have h3 := (tendsto_div_of_abs_sub_le hx' h1).inv₀ one_ne_zero
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    rw [inv_one, Real.sqrt_one] at h4
    refine h4.congr' ?_
    filter_upwards [hx'.eventually_gt_atTop 0] with k hk
    simp only [Function.comp, inv_div]
    exact Real.sqrt_div hk.le _
  have ry : Tendsto (fun k => √(y' k) / √(y k)) ℓ (𝓝 1) := by
    have h3 := (tendsto_div_of_abs_sub_le hy' h2).inv₀ one_ne_zero
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    rw [inv_one, Real.sqrt_one] at h4
    refine h4.congr' ?_
    filter_upwards [hy'.eventually_gt_atTop 0] with k hk
    simp only [Function.comp, inv_div]
    exact Real.sqrt_div hk.le _
  -- the reciprocal sum tends to zero
  have hR : Tendsto (fun k => 1 / √(x' k) + 1 / √(y' k)) ℓ (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)).div_atTop hsx).add
      (tendsto_const_nhds (x := (1:ℝ)).div_atTop hsy)
  -- difference of the sums of roots
  have hD : ∀ᶠ k in ℓ, |(√(x k) + √(y k)) - (√(x' k) + √(y' k))|
      ≤ C * (1 / √(x' k) + 1 / √(y' k)) := by
    have aux : ∀ u v : ℝ, 0 < v → 0 ≤ u → |u - v| ≤ C → |√u - √v| ≤ C * (1 / √v) := by
      intro u v hv hu huv
      have e1 := Real.sqrt_pos.2 hv
      have e2 := Real.sqrt_nonneg u
      have e3 : (√u - √v) * (√u + √v) = u - v := by
        have := Real.mul_self_sqrt hv.le; have := Real.mul_self_sqrt hu; nlinarith
      have e4 : |√u - √v| * (√u + √v) = |u - v| := by
        rw [← e3, abs_mul, abs_of_pos (by positivity : 0 < √u + √v)]
      rw [mul_one_div, le_div_iff₀ e1]
      nlinarith [abs_nonneg (√u - √v)]
    filter_upwards [h1, h2, hx'.eventually_gt_atTop 0, hy'.eventually_gt_atTop 0,
      hx.eventually_ge_atTop 0, hy.eventually_ge_atTop 0] with k k1 k2 k3 k4 k5 k6
    have e1 := aux _ _ k3 k5 k1
    have e2 := aux _ _ k4 k6 k2
    have e3 : (√(x k) + √(y k)) - (√(x' k) + √(y' k))
        = (√(x k) - √(x' k)) + (√(y k) - √(y' k)) := by
      ring
    rw [e3, mul_add]
    exact (abs_add_le _ _).trans (add_le_add e1 e2)
  have hC : ∀ᶠ k in ℓ, (0:ℝ) ≤ C := by
    filter_upwards [h1] with k hk using (abs_nonneg _).trans hk
  -- ratio of the sums of roots
  have hS : Tendsto (fun k => (√(x k) + √(y k)) / (√(x' k) + √(y' k))) ℓ (𝓝 1) := by
    have h3 : Tendsto (fun k => (√(x k) + √(y k)) / (√(x' k) + √(y' k)) - 1) ℓ (𝓝 0) := by
      have h4 : Tendsto (fun k => C * (1 / √(x' k) + 1 / √(y' k))) ℓ (𝓝 0) := by
        simpa using hR.const_mul C
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [hD, hsx.eventually_ge_atTop 1, hsy.eventually_ge_atTop 1,
          hC] with k k1 k2 k3 k4
      simp only [Function.comp] at k2 k3
      have e1 : 1 ≤ √(x' k) + √(y' k) := by linarith
      have e2 : (√(x k) + √(y k)) / (√(x' k) + √(y' k)) - 1
          = ((√(x k) + √(y k)) - (√(x' k) + √(y' k))) / (√(x' k) + √(y' k)) := by field_simp
      rw [e2, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < √(x' k) + √(y' k)),
        div_le_iff₀ (by linarith)]
      refine k1.trans ?_
      have : 0 ≤ C * (1 / √(x' k) + 1 / √(y' k)) := by positivity
      nlinarith
    simpa using h3.add_const 1
  -- ratio of the reciprocal sums
  have hQ : Tendsto (fun k => (1 / √(x k) + 1 / √(y k)) / (1 / √(x' k) + 1 / √(y' k))) ℓ (𝓝 1) := by
    have h3 : Tendsto (fun k => (1 / √(x k) + 1 / √(y k)) / (1 / √(x' k) + 1 / √(y' k)) - 1) ℓ
        (𝓝 0) := by
      have h4 : Tendsto (fun k => |√(x' k) / √(x k) - 1| + |√(y' k) / √(y k) - 1|) ℓ (𝓝 0) := by
        simpa using (rx.sub_const 1).abs.add (ry.sub_const 1).abs
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [hx'.eventually_gt_atTop 0, hy'.eventually_gt_atTop 0,
        hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with k k1 k2 k3 k4
      have e1 := Real.sqrt_pos.2 k1; have e2 := Real.sqrt_pos.2 k2
      have e3 := Real.sqrt_pos.2 k3; have e4 := Real.sqrt_pos.2 k4
      have e5 : (1 / √(x k) + 1 / √(y k)) / (1 / √(x' k) + 1 / √(y' k)) - 1
          = ((√(x' k) / √(x k) - 1) * (1 / √(x' k)) + (√(y' k) / √(y k) - 1) * (1 / √(y' k)))
            / (1 / √(x' k) + 1 / √(y' k)) := by field_simp; ring
      rw [e5, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 / √(x' k) + 1 / √(y' k)),
        div_le_iff₀ (by positivity)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √(x' k)),
        abs_of_pos (by positivity : 0 < 1 / √(y' k))]
      have n1 := abs_nonneg (√(x' k) / √(x k) - 1)
      have n2 := abs_nonneg (√(y' k) / √(y k) - 1)
      have n3 : 0 < 1 / √(x' k) := by positivity
      have n4 : 0 < 1 / √(y' k) := by positivity
      nlinarith [mul_nonneg n1 n4.le, mul_nonneg n2 n3.le]
    simpa using h3.add_const 1
  -- ratio of the scales
  have hsg : Tendsto (fun k => scaling (x k) (y k) / scaling (x' k) (y' k)) ℓ (𝓝 1) := by
    have h3 := hS.mul (hQ.rpow_const (p := 1 / 3) (Or.inl one_ne_zero))
    rw [Real.one_rpow, one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [hx'.eventually_gt_atTop 0, hy'.eventually_gt_atTop 0,
        hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with k k1 k2 k3 k4
    have e1 := Real.sqrt_pos.2 k1; have e2 := Real.sqrt_pos.2 k2
    have e3 := Real.sqrt_pos.2 k3; have e4 := Real.sqrt_pos.2 k4
    rw [Real.div_rpow (by positivity) (by positivity)]
    unfold scaling
    rw [div_mul_div_comm]
  -- difference of the centrings
  have hmu : Tendsto (fun k => (centring (x k) (y k) - centring (x' k) (y' k))
      / scaling (x' k) (y' k)) ℓ
      (𝓝 0) := by
    have h3 : Tendsto (fun k => C * (1 / √(x' k) + 1 / √(y' k)) ^ (2 / 3 : ℝ)
        * ((√(x k) + √(y k)) / (√(x' k) + √(y' k)) + 1)) ℓ (𝓝 0) := by
      have h4 := hR.rpow_const (p := 2 / 3) (Or.inr (by norm_num))
      rw [Real.zero_rpow (by norm_num)] at h4
      simpa using (h4.const_mul C).mul (hS.add_const 1)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hD, hx'.eventually_gt_atTop 0, hy'.eventually_gt_atTop 0,
        hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with k k0 k1 k2 k3 k4
    have e1 := Real.sqrt_pos.2 k1; have e2 := Real.sqrt_pos.2 k2
    have e3 := Real.sqrt_pos.2 k3; have e4 := Real.sqrt_pos.2 k4
    unfold centring scaling
    have r0 : 0 < 1 / √(x' k) + 1 / √(y' k) := by positivity
    generalize 1 / √(x' k) + 1 / √(y' k) = R at *
    have p0 : 0 < √(x' k) + √(y' k) := by positivity
    have p1 : 0 < √(x k) + √(y k) := by positivity
    generalize √(x' k) + √(y' k) = S' at *
    generalize √(x k) + √(y k) = S at *
    have r1 : 0 < R ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos r0 _
    have r2 : R ^ (2 / 3 : ℝ) * R ^ (1 / 3 : ℝ) = R := by
      rw [← Real.rpow_add r0]; norm_num
    have e5 : S ^ 2 - S' ^ 2 = (S - S') * (S + S') := by ring
    rw [e5, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < S + S'),
      abs_of_pos (by positivity : 0 < S' * R ^ (1 / 3 : ℝ)), div_le_iff₀ (by positivity)]
    calc |S - S'| * (S + S') ≤ C * R * (S + S') := by gcongr
      _ = C * (R ^ (2 / 3 : ℝ) * R ^ (1 / 3 : ℝ)) * (S + S') := by rw [r2]
      _ = _ := by field_simp
  have h5 := hmu.add (hsg.mul_const s)
  rw [zero_add, one_mul] at h5
  refine h5.congr fun k => ?_
  ring

-- Monotone functions converging pointwise to a continuous limit, along moving points.
private lemma tendsto_of_monotone {f : ι → ℝ → ℝ} (hf : ∀ k, Monotone (f k)) {F : ℝ → ℝ} {s₀ : ℝ}
    (hF : ContinuousAt F s₀) (h : ∀ s, Tendsto (fun k => f k s) ℓ (𝓝 (F s))) {s : ι → ℝ}
    (hs : Tendsto s ℓ (𝓝 s₀)) : Tendsto (fun k => f k (s k)) ℓ (𝓝 (F s₀)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨η, hη, hη2⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (lt_mem_nhds ha))
    have h1 : a < F (s₀ - η / 2) := hη2 (by
      rw [Real.dist_eq]; rw [show s₀ - η / 2 - s₀ = -(η / 2) by ring, abs_neg, abs_of_pos] <;>
          linarith)
    filter_upwards [(h (s₀ - η / 2)).eventually (lt_mem_nhds h1),
      hs.eventually (lt_mem_nhds (show s₀ - η / 2 < s₀ by linarith))] with k k1 k2
    exact k1.trans_le (hf k k2.le)
  · intro a ha
    obtain ⟨η, hη, hη2⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (gt_mem_nhds ha))
    have h1 : F (s₀ + η / 2) < a := hη2 (by
      rw [Real.dist_eq]; rw [show s₀ + η / 2 - s₀ = η / 2 by ring, abs_of_pos] <;> linarith)
    filter_upwards [(h (s₀ + η / 2)).eventually (gt_mem_nhds h1),
      hs.eventually (gt_mem_nhds (show s₀ < s₀ + η / 2 by linarith))] with k k1 k2
    exact (hf k k2.le).trans_lt k1

end Scale

section General

variable {ι : Type*} {ℓ : Filter ι}

private lemma largestEigCdf_mono (n p : ℕ) : Monotone (largestEigCdf n p) := fun s t h => by
  rw [largestEigCdf_eq_opNormSqCdf, largestEigCdf_eq_opNormSqCdf]; exact opNormSqCdf_mono _ _ h

-- The special shapes, along moving arguments.
private lemma tendsto_largestEigCdf_of_near {b i : ι → ℕ} (hi : Tendsto i ℓ atTop) {Q : ℝ → ℝ}
    (H : HastingsMcLeod Q) {s : ℝ}
    {x y : ι → ℝ} {C : ℝ} (h1 : ∀ᶠ k in ℓ, |x k - shapeA (b k) (2 * i k)| ≤ C)
    (h2 : ∀ᶠ k in ℓ, |y k - shapeB (2 * i k)| ≤ C) :
    Tendsto (fun k => largestEigCdf (2 * i k + 1 + 1 + (2 * b k + 1)) (2 * i k + 1 + 1)
      (centring (x k) (y k) + scaling (x k) (y k) * s)) ℓ (𝓝 (Real.exp (-(1 / 2) * twExponent Q s)))
          ∧
    ∀ᶠ k in ℓ, 0 ≤ centring (x k) (y k) + scaling (x k) (y k) * s := by
  have h2i : Tendsto (fun k => 2 * i k) ℓ atTop := tendsto_atTop_mono (fun k => by omega) hi
  have hB : Tendsto (fun k => shapeB (2 * i k)) ℓ atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h2i)
  have hA : Tendsto (fun k => shapeA (b k) (2 * i k)) ℓ atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hB
    unfold shapeA shapeB
    have : (0:ℝ) ≤ b k := by positivity
    linarith
  have h3 := tendsto_scale hA hB h1 h2 s
  have h4 : ∀ k, centring (x k) (y k) + scaling (x k) (y k) * s = edgeCentre (b k) (2 * i k)
      + edgeScale (b k) (2 * i k) * ((centring (x k) (y k) + scaling (x k) (y k) * s
        - centring (shapeA (b k) (2 * i k)) (shapeB (2 * i k)))
            / scaling (shapeA (b k) (2 * i k)) (shapeB (2 * i k))) := by
    intro k
    have := edgeScale_pos (b k) (2 * i k)
    rw [← edgeCentre_eq_centring, ← edgeScale_eq_scaling]
    field_simp; ring
  constructor
  · have h5 := tendsto_of_monotone (f := fun k s => largestEigCdf (2 * i k + 1 + 1 + (2 * b k + 1))
      (2 * i k + 1 + 1) (edgeCentre (b k) (2 * i k)
          + edgeScale (b k) (2 * i k) * s)) (fun k u v huv =>
        largestEigCdf_mono _ _ (by have := edgeScale_pos (b k) (2 * i k); gcongr))
      (F := fun s => Real.exp (-(1 / 2) * twExponent Q s))
      (((H.hasDerivAt_twExponent s).const_mul (-(1 / 2) : ℝ)).exp).continuousAt
      (fun s => tendsto_largestEigCdf_edge hi H s) h3
    refine h5.congr fun k => ?_
    rw [← h4]
  · have h5 := (tendsto_edgeDel (b := b) h2i).mul h3
    rw [zero_mul] at h5
    filter_upwards [h5.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with k hk
    rw [h4 k]
    have h6 := (scaleRel (b k) (2 * i k)).t_eq ((centring (x k) (y k) + scaling (x k) (y k) * s
        - centring (shapeA (b k) (2 * i k)) (shapeB (2 * i k)))
            / scaling (shapeA (b k) (2 * i k)) (shapeB (2 * i k)))
    rw [h6]
    exact mul_nonneg (edgeCentre_pos _ _).le (by linarith)

/-- **The Tracy–Widom limit for all shapes.** Let `n_k, p_k → ∞` along a filter, let `X_k` be an
`n_k × p_k` matrix with independent standard Gaussian entries, and let `Q` satisfy the
Hastings–McLeod conditions. For every real `s`, the probability that `‖X_k w‖² ≤ (μ_k + σ_k s) ‖w‖²`
for every `w` converges to `exp(-(1/2) ∫ₛ^∞ (Q(x) + (x - s) Q(x)²) dx)`, where
`μ_k = (√(n_k - 1) + √p_k)²` and `σ_k = (√(n_k - 1) + √p_k) (1/√(n_k - 1) + 1/√p_k)^{1/3}`. No
assumption is made on the ratio `n_k / p_k`. -/
theorem tendsto_opNormSqCdf {n p : ι → ℕ} (hn : Tendsto n ℓ atTop) (hp : Tendsto p ℓ atTop)
    {Q : ℝ → ℝ} (H : HastingsMcLeod Q) (s : ℝ) :
    Tendsto (fun k => opNormSqCdf (Fin (n k)) (Fin (p k))
      (centring ((n k : ℝ) - 1) (p k) + scaling ((n k : ℝ) - 1) (p k) * s)) ℓ
      (𝓝 (Real.exp (-(1 / 2) * twExponent Q s))) := by
  set M : ι → ℕ := fun k => max (n k) (p k) with hM
  set m : ι → ℕ := fun k => min (n k) (p k) with hm
  have hmt : Tendsto m ℓ atTop := tendsto_atTop.2 fun B => by
    filter_upwards [hn.eventually_ge_atTop B, hp.eventually_ge_atTop B] with k h1 h2
    exact le_min h1 h2
  set x : ι → ℝ := fun k => if p k ≤ n k then (n k : ℝ) - 1 else p k with hx
  set y : ι → ℝ := fun k => if p k ≤ n k then (p k : ℝ) else (n k : ℝ) - 1 with hy
  have hxy : ∀ k, centring ((n k : ℝ) - 1) (p k) + scaling ((n k : ℝ) - 1) (p k) * s
      = centring (x k) (y k) + scaling (x k) (y k) * s := by
    intro k
    simp only [hx, hy]
    split_ifs
    · rfl
    · rw [centring_comm, scaling_comm]
  have hxM : ∀ k, (M k : ℝ) - 1 ≤ x k ∧ x k ≤ M k := by
    intro k
    simp only [hx, hM]
    split_ifs with h
    · rw [max_eq_left h]; constructor <;> linarith
    · rw [max_eq_right (by omega)]; constructor <;> linarith
  have hym : ∀ k, (m k : ℝ) - 1 ≤ y k ∧ y k ≤ m k := by
    intro k
    simp only [hy, hm]
    split_ifs with h
    · rw [min_eq_right h]; constructor <;> linarith
    · rw [min_eq_left (by omega)]; constructor <;> linarith
  have hmM : ∀ k, m k ≤ M k := fun k => (min_le_left _ _).trans (le_max_left _ _)
  have hM2 : ∀ k, (2 * (M k / 2 : ℕ) : ℝ) ≤ M k ∧ (M k : ℝ) ≤ 2 * (M k / 2 : ℕ) + 1 := by
    intro k
    have h1 : 2 * (M k / 2) ≤ M k ∧ M k ≤ 2 * (M k / 2) + 1 := by omega
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hm2 : ∀ k, (2 * (m k / 2 : ℕ) : ℝ) ≤ m k ∧ (m k : ℝ) ≤ 2 * (m k / 2 : ℕ) + 1 := by
    intro k
    have h1 : 2 * (m k / 2) ≤ m k ∧ m k ≤ 2 * (m k / 2) + 1 := by omega
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hbc : ∀ k, ((M k / 2 - m k / 2 : ℕ) : ℝ) = (M k / 2 : ℕ) - (m k / 2 : ℕ) := fun k =>
    Nat.cast_sub (Nat.div_le_div_right (hmM k))
  -- the larger special shape
  have hiu : Tendsto (fun k => m k / 2) ℓ atTop := tendsto_atTop.2 fun B => by
    filter_upwards [hmt.eventually_ge_atTop (2 * B)] with k hk; omega
  obtain ⟨u1, u2⟩ := tendsto_largestEigCdf_of_near (b := fun k => M k / 2 - m k / 2) hiu H (s := s)
      (x := x)
    (y := y) (C := 4) (Eventually.of_forall fun k => by
      unfold shapeA; rw [hbc]; push_cast
      have h1 := hxM k; have h2 := hM2 k
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (Eventually.of_forall fun k => by
      unfold shapeB; push_cast
      have h1 := hym k; have h2 := hm2 k
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  -- the smaller special shape
  have hil : Tendsto (fun k => m k / 2 - 2) ℓ atTop := tendsto_atTop.2 fun B => by
    filter_upwards [hmt.eventually_ge_atTop (2 * B + 4)] with k hk; omega
  have hcl : ∀ᶠ k in ℓ, ((m k / 2 - 2 : ℕ) : ℝ) = (m k / 2 : ℕ) - 2 := by
    filter_upwards [hmt.eventually_ge_atTop 4] with k hk
    rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨l1, -⟩ := tendsto_largestEigCdf_of_near (b := fun k => M k / 2 - m k / 2) hil H (s := s)
      (x := x)
    (y := y) (C := 4) (by
      filter_upwards [hcl] with k hk
      unfold shapeA; rw [hbc]; push_cast [hk]
      have h1 := hxM k; have h2 := hM2 k
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (by
      filter_upwards [hcl] with k hk
      unfold shapeB; push_cast [hk]
      have h1 := hym k; have h2 := hm2 k
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  -- comparison
  have hsym : ∀ k, 0 ≤ centring (x k) (y k) + scaling (x k) (y k) * s →
      opNormSqCdf (Fin (n k)) (Fin (p k)) (centring (x k) (y k) + scaling (x k) (y k) * s)
        = opNormSqCdf (Fin (m k)) (Fin (M k)) (centring (x k) (y k) + scaling (x k) (y k) * s) := by
    intro k hk
    rcases le_total (p k) (n k) with h | h
    · have e1 : m k = p k := min_eq_right h
      have e2 : M k = n k := max_eq_left h
      rw [e1, e2]; exact opNormSqCdf_swap hk
    · have e1 : m k = n k := min_eq_left h
      have e2 : M k = p k := max_eq_right h
      rw [e1, e2]
  simp only [hxy]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u1 l1 ?_ ?_
  · filter_upwards [u2] with k hk
    rw [hsym k hk, largestEigCdf_eq_opNormSqCdf]
    have e1 : m k ≤ 2 * (m k / 2) + 1 + 1 := by omega
    have e2 : M k ≤ 2 * (m k / 2) + 1 + 1 + (2 * (M k / 2 - m k / 2) + 1) := by
      have := hmM k; omega
    exact opNormSqCdf_le_of_injective (Fin.castLE_injective e1) (Fin.castLE_injective e2) _
  · filter_upwards [u2, hmt.eventually_ge_atTop 4] with k hk hk4
    rw [hsym k hk, largestEigCdf_eq_opNormSqCdf]
    have e1 : 2 * (m k / 2 - 2) + 1 + 1 ≤ m k := by omega
    have e2 : 2 * (m k / 2 - 2) + 1 + 1 + (2 * (M k / 2 - m k / 2) + 1) ≤ M k := by
      have := hmM k; omega
    exact opNormSqCdf_le_of_injective (Fin.castLE_injective e1) (Fin.castLE_injective e2) _

end General

end

end MathlibExt.Probability.TracyWidom
