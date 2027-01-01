/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.NormalForm.Lift

/-!
# Turning an odd horizontal part into a circle

For a unit vector `e` and an odd, `2π`-periodic `C²` curve `O` in the plane `e^⊥` that vanishes
only where `sin` does, with nonzero velocity there, the curve `cos t • (-e) + O t` is
`C¹`-isotopic to the circle `cos t • (-e) + sin t • f₁`. In complex coordinates `O = sin • W` for
a nowhere vanishing `C¹` curve `W = exp ∘ L`, and the isotopy is `sin t • exp ((1 - s) L t)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor.NormalForm

/-- The real-linear map `ℂ → ℝ³`, `z ↦ re z • f₁ + im z • f₂`. -/
private def planeMap (f₁ f₂ : Space) : ℂ →L[ℝ] Space :=
  Complex.reCLM.smulRight f₁ + Complex.imCLM.smulRight f₂

/-- `planeMap f₁ f₂ z = re z • f₁ + im z • f₂`. -/
private theorem planeMap_apply (f₁ f₂ : Space) (z : ℂ) :
    planeMap f₁ f₂ z = z.re • f₁ + z.im • f₂ := by
  simp [planeMap]

/-- The real-linear map `ℝ³ → ℂ`, `v ↦ ⟪f₁, v⟫ + ⟪f₂, v⟫ i`. -/
private def planeCoord (f₁ f₂ : Space) : Space →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨inner ℝ f₁ v, inner ℝ f₂ v⟩
      map_add' := fun v w => by apply Complex.ext <;> simp [inner_add_right]
      map_smul' := fun r v => by apply Complex.ext <;> simp [inner_smul_right] }

/-- The real part of `planeCoord f₁ f₂ v` is `⟪f₁, v⟫`. -/
private theorem planeCoord_re (f₁ f₂ v : Space) : (planeCoord f₁ f₂ v).re = inner ℝ f₁ v := rfl

/-- The imaginary part of `planeCoord f₁ f₂ v` is `⟪f₂, v⟫`. -/
private theorem planeCoord_im (f₁ f₂ v : Space) : (planeCoord f₁ f₂ v).im = inner ℝ f₂ v := rfl

/-- **Completing an orthonormal pair.** For orthogonal unit vectors $e, f \in \mathbb{R}^3$ there
is a unit vector $g$ orthogonal to both such that every $v \perp e$ equals
$\langle f, v \rangle f + \langle g, v \rangle g$. -/
theorem exists_orthonormal_completion {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : inner ℝ e f = 0) :
    ∃ g : Space, ‖g‖ = 1 ∧ inner ℝ f g = 0 ∧ inner ℝ e g = 0 ∧
      ∀ v, inner ℝ e v = 0 → v = inner ℝ f v • f + inner ℝ g v • g := by
  have hfe : inner ℝ f e = (0 : ℝ) := by rw [real_inner_comm, hef]
  set v : Fin 3 → Space := ![e, f, 0]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [v, Set.domRestrict, he, hf, hef, hfe]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = e := hb 0 (by simp)
  have hb1 : b 1 = f := hb 1 (by simp)
  have hon := orthonormal_iff_ite.1 b.orthonormal
  refine ⟨b 2, b.orthonormal.1 2, ?_, ?_, fun w hw => ?_⟩
  · rw [← hb1, hon]; simp
  · rw [← hb0, hon]; simp
  · have := b.sum_repr' w
    rw [Fin.sum_univ_three, hb0, hb1, hw, zero_smul, zero_add] at this
    exact this.symm

/-- **From an odd horizontal part to a circle.** Let $e, f_1, f_2 \in \mathbb{R}^3$ be orthonormal,
so that every $v \perp e$ lies in the span of $f_1, f_2$, and let $O$ be an odd, $2\pi$-periodic
curve of class $C^2$ in $e^\perp$ with $O(t) \ne 0$ whenever $\sin t \ne 0$ and $O'(t) \ne 0$
whenever $\sin t = 0$. Then $t \mapsto -\cos t \, e + O(t)$ is isotopic to the circle
$t \mapsto -\cos t \, e + \sin t \, f_1$ through closed curves of class $C^1$. -/
theorem c1Isotopic_circle_of_odd {e f₁ f₂ : Space} (he : ‖e‖ = 1) (hf₁ : ‖f₁‖ = 1)
    (hf₂ : ‖f₂‖ = 1) (h12 : inner ℝ f₁ f₂ = 0) (he1 : inner ℝ e f₁ = 0)
    (he2 : inner ℝ e f₂ = 0)
    (hspan : ∀ v, inner ℝ e v = 0 → v = inner ℝ f₁ v • f₁ + inner ℝ f₂ v • f₂)
    {O : ℝ → Space} (hO : ContDiff ℝ 2 O) (horth : ∀ t, inner ℝ e (O t) = 0)
    (hodd : ∀ t, O (-t) = -O t) (hper : Periodic O period)
    (hne : ∀ t, Real.sin t ≠ 0 → O t ≠ 0) (hd : ∀ t, Real.sin t = 0 → deriv O t ≠ 0) :
    C1Isotopic (fun t => Real.cos t • (-e) + O t)
      (fun t => Real.cos t • (-e) + Real.sin t • f₁) := by
  set J := planeMap f₁ f₂
  set K := planeCoord f₁ f₂
  have h11 : inner ℝ f₁ f₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hf₁]; norm_num
  have h22 : inner ℝ f₂ f₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hf₂]; norm_num
  have h21 : inner ℝ f₂ f₁ = (0 : ℝ) := by rw [real_inner_comm, h12]
  have hJe : ∀ z, inner ℝ e (J z) = 0 := fun z => by
    simp [J, planeMap_apply, inner_add_right, inner_smul_right, he1, he2]
  have hJinj : ∀ z, J z = 0 → z = 0 := by
    intro z hz
    have h1 := congrArg (inner ℝ f₁) hz
    have h2 := congrArg (inner ℝ f₂) hz
    simp only [J, planeMap_apply, inner_add_right, inner_smul_right, h11, h12, h21, h22,
      inner_zero_right] at h1 h2
    apply Complex.ext <;> simp <;> linarith
  have hJK : ∀ v, inner ℝ e v = 0 → J (K v) = v := fun v hv => by
    rw [planeMap_apply, planeCoord_re, planeCoord_im]
    exact (hspan v hv).symm
  have hOd : Differentiable ℝ O := hO.differentiable (by norm_num)
  set Z : ℝ → ℂ := fun t => K (O t)
  have hZ : ContDiff ℝ 2 Z := K.contDiff.comp hO
  have hZodd : ∀ t, Z (-t) = -Z t := fun t => by simp [Z, hodd]
  have hZper : Periodic Z period := fun t => by simp [Z, hper t]
  have hZ0 : ∀ t, Real.sin t = 0 → Z t = 0 := fun t ht =>
    eq_zero_of_odd_of_periodic hZodd hZper ht
  have hOZ : ∀ t, J (Z t) = O t := fun t => hJK _ (horth t)
  have hZne : ∀ t, Real.sin t ≠ 0 → Z t ≠ 0 := fun t ht h =>
    hne t ht (by rw [← hOZ t, h, map_zero])
  have hdZ : ∀ t, deriv Z t = K (deriv O t) := fun t =>
    (K.hasFDerivAt.comp_hasDerivAt t (hOd t).hasDerivAt).deriv
  have hdZne : ∀ t, Real.sin t = 0 → deriv Z t ≠ 0 := by
    intro t ht h
    apply hd t ht
    rw [← hJK _ (inner_deriv_eq_zero hOd horth t), ← hdZ, h, map_zero]
  obtain ⟨L, hL, hexp, hLeven, hLper⟩ := exists_log_lift (contDiff_divSin hZ hZ0)
    (divSin_ne_zero hZne hdZne) (divSin_neg hZodd) (divSin_periodic hZper)
  have hE : ContDiff ℝ 1 fun p : ℝ × ℝ => Complex.exp (((1 - p.2 : ℝ) : ℂ) * L p.1) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)).mul
      (hL.comp contDiff_fst)).cexp
  have hJE0 : ∀ s t, J (Complex.exp (((1 - s : ℝ) : ℂ) * L t)) ≠ 0 := fun s t h =>
    Complex.exp_ne_zero _ (hJinj _ h)
  refine c1Isotopic_of_cos_smul_add (a := fun _ => -e)
    (g := fun t s => Real.sin t • J (Complex.exp (((1 - s : ℝ) : ℂ) * L t))) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · exact ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
      ((Real.contDiff_sin.comp contDiff_fst).smul (J.contDiff.comp hE))
  · intro s _
    rw [neg_ne_zero, ← norm_ne_zero_iff, he]
    norm_num
  · intro s _ t
    simp [inner_smul_right, hJe]
  · intro s _ t
    simp only
    rw [hLper t, show period = 2 * π from rfl, Real.sin_add_two_pi]
  · intro s _ t ht h
    simp only [Real.sin_neg, neg_smul, hLeven] at h
    rcases smul_eq_zero.1 (eq_zero_of_eq_neg h) with h1 | h1
    · exact ht h1
    · exact hJE0 s t h1
  · intro s _ t ht
    have hv : DifferentiableAt ℝ (fun t => J (Complex.exp (((1 - s : ℝ) : ℂ) * L t))) t :=
      ((J.contDiff.comp (hE.comp (contDiff_id.prodMk contDiff_const))).differentiable
        one_ne_zero) t
    rw [deriv_sin_smul hv, ht, zero_smul, zero_add]
    exact smul_ne_zero (cos_ne_zero_of_sin_eq_zero ht) (hJE0 s t)
  · intro t
    simp only [sub_zero, Complex.ofReal_one, one_mul, hexp]
    rw [← map_smul, sin_smul_divSin hZ0, hOZ]
  · intro t
    simp [J, planeMap_apply]

end MathlibExt.Geometry.FaryMilnor.NormalForm
