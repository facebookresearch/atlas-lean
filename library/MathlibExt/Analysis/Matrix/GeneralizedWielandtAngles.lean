/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The generalized Wielandt angle-distortion inequality

The real part of the complex inner product defines the ordinary angle between vectors,
which may be obtuse. It is not the acute angle between complex lines. The proof bounds the
two quantities $\|x\|\|y\|\pm\operatorname{Re}\langle x,y\rangle$ by applying the operator
norm to weighted differences. Their ratio is the squared tangent of the half-angle.
-/

open InnerProductGeometry Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Matrix
namespace WielandtAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For vectors $x,y$ in a real inner product space, define the gap between the product of
their norms and their inner product by $g(x,y)=\|x\|\|y\|-\langle x,y\rangle$. -/
@[expose] public def normMulNormSubInner (x y : E) := ‖x‖ * ‖y‖ - inner ℝ x y

/-- Let $E$ be a real inner product space and write $g(u,v)=\|u\|\|v\|-\langle u,v\rangle$
for $u,v\in E$. Suppose a linear map $F:E\to E$ and a real number $M$ satisfy
$\|Fz\|\le M\|z\|$ for every $z\in E$. Then for any nonzero $x,y\in E$,
$g(Fx,Fy)\le M^2 g(x,y)$. -/
public lemma normMulNormSubInner_map_le (F : E →ₗ[ℝ] E) (M : ℝ) (hF : ∀ z, ‖F z‖ ≤ M * ‖z‖)
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    normMulNormSubInner (F x) (F y) ≤ M ^ 2 * normMulNormSubInner x y := by
  have hx' := norm_pos_iff.mpr hx; have hy' := norm_pos_iff.mpr hy
  let z := ‖y‖ • x - ‖x‖ • y
  have hz : ‖z‖ ^ 2 = 2 * ‖x‖ * ‖y‖ * normMulNormSubInner x y := by
    simp only [z, normMulNormSubInner, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right]; ring
  have hlow : 2 * ‖x‖ * ‖y‖ * normMulNormSubInner (F x) (F y) ≤ ‖F z‖ ^ 2 := by
    simp only [z, normMulNormSubInner, map_sub, map_smul, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right]
    nlinarith only [sq_nonneg (‖y‖ * ‖F x‖ - ‖x‖ * ‖F y‖)]
  have h := hlow.trans (pow_le_pow_left₀ (norm_nonneg _) (hF z) 2)
  rw [mul_pow, hz] at h
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * ‖x‖ * ‖y‖ by positivity)).mp
  linarith only [h]

/-- Let $x,y$ be nonzero vectors in a real inner product space $E$ and let $\theta$ be
the angle between them. For $u,v\in E$, write $g(u,v)=\|u\|\|v\|-\langle u,v\rangle$.
If $\theta<\pi$, then $g(x,-y)>0$ and $\tan^2(\theta/2)\,g(x,-y)=g(x,y)$. -/
public lemma tan_sq_half_angle_mul_eq (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (h : angle x y < π) :
    0 < normMulNormSubInner x (-y) ∧
      tan (angle x y / 2) ^ 2 * normMulNormSubInner x (-y) = normMulNormSubInner x y := by
  let θ := angle x y / 2
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo
    ⟨by dsimp [θ]; linarith [angle_nonneg x y, pi_pos], by dsimp [θ]; linarith⟩
  have hh := cos_angle_mul_norm_mul_norm x y
  have hd : cos (angle x y) = 2 * cos θ ^ 2 - 1 := by
    rw [← cos_two_mul, show 2 * θ = angle x y by dsimp [θ]; ring]
  have hsum : normMulNormSubInner x (-y) = ‖x‖ * ‖y‖ * (2 * cos θ ^ 2) := by
    simp only [normMulNormSubInner, norm_neg, inner_neg_right, sub_neg_eq_add]; rw [← hh, hd]; ring
  have hdif : normMulNormSubInner x y = ‖x‖ * ‖y‖ * (2 * sin θ ^ 2) := by
    rw [normMulNormSubInner, ← hh, hd, Real.sin_sq]; ring
  rw [hsum, hdif]; refine ⟨by positivity, ?_⟩
  change tan θ ^ 2 * _ = _; rw [tan_eq_sin_div_cos]; field_simp [hc.ne']

private lemma upper (F G : E →ₗ[ℝ] E) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ∀ z, ‖F z‖ ≤ M * ‖z‖) (hg : ∀ z, ‖G z‖ ≤ N * ‖z‖) (hinv : ∀ z, G (F z) = z)
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (hfx : F x ≠ 0) (hfy : F y ≠ 0)
    (hφ : angle x y < π) (hψ : angle (F x) (F y) < π) :
    tan (angle (F x) (F y) / 2) ≤ (M * N) * tan (angle x y / 2) := by
  obtain ⟨_, hp⟩ := tan_sq_half_angle_mul_eq x y hx hy hφ
  obtain ⟨hplus, hq⟩ := tan_sq_half_angle_mul_eq (F x) (F y) hfx hfy hψ
  have hm := normMulNormSubInner_map_le F M hf x y hx hy
  have hn := normMulNormSubInner_map_le G N hg (F x) (-(F y)) hfx (neg_ne_zero.mpr hfy)
  rw [map_neg, hinv, hinv] at hn
  have htan : 0 ≤ tan (angle x y / 2) := tan_nonneg_of_nonneg_of_le_pi_div_two
    (by linarith [angle_nonneg x y]) (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_of_pos_right hplus).mp
  calc tan (angle (F x) (F y) / 2) ^ 2 * normMulNormSubInner (F x) (-F y) = _ := hq
       _ ≤ M ^ 2 * normMulNormSubInner x y := hm
       _ = (M ^ 2 * tan (angle x y / 2) ^ 2) * normMulNormSubInner x (-y) := by rw [← hp]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ M ^ 2 * tan (angle x y / 2) ^ 2)
       _ = _ := by ring

/-- Let $x,y$ be vectors in a real inner product space, with the angle to the zero vector
taken to be $\pi/2$. If $cy\ne x$ for every $c\in\mathbb{R}$, then the angle between
$x$ and $y$ is strictly less than $\pi$. -/
public lemma angle_lt_pi (x y : E) (h : ∀ c : ℝ, c • y ≠ x) : angle x y < π := by
  refine (angle_le_pi x y).lt_of_ne ?_
  intro he; rw [angle_comm] at he
  obtain ⟨_, c, _, hc⟩ := angle_eq_pi_iff.mp he
  exact h c hc.symm

end WielandtAngles

open WielandtAngles in
/-- **Generalized Wielandt inequality for angles between vectors.** Let $A$ be an invertible
complex matrix and $x,y$ linearly independent complex vectors. Let $\phi$ be the angle between
$x,y$ and $\psi$ the angle between $Ax,Ay$, using the real part of the inner product in both
cosines. Writing $\kappa=\|A\|_2\|A^{-1}\|_2$ for the Euclidean condition number, one has
$\kappa^{-1}\tan(\phi/2)\le\tan(\psi/2)\le\kappa\tan(\phi/2)$.

Source: M. Lin and G. Sinnamon, *The Generalized Wielandt Inequality in Inner Product Spaces*,
Eurasian Math. J. 3 (2012), 72–85; read in arXiv:1201.6294v1, §3, Theorem 3.1, p. 9
(https://arxiv.org/pdf/1201.6294v1#page=9), for the two vector-angle inequalities. -/
public theorem generalized_wielandt_vector_angles {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit A) (x y : EuclideanSpace ℂ (Fin n)) (hxy : LinearIndependent ℂ ![x, y]) :
    let f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A
    let ang (v w : EuclideanSpace ℂ (Fin n)) := Real.arccos ((inner ℂ v w).re / (‖v‖ * ‖w‖))
    let κ := ‖A‖ * ‖A⁻¹‖
    κ⁻¹ * Real.tan (ang x y / 2) ≤ Real.tan (ang (f x) (f y) / 2) ∧
      Real.tan (ang (f x) (f y) / 2) ≤ κ * Real.tan (ang x y / 2) := by
  intro f ang κ
  let V := EuclideanSpace ℂ (Fin n)
  let _ := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin n))
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  let F := (L A).toLinearMap.restrictScalars ℝ
  let G := (L A⁻¹).toLinearMap.restrictScalars ℝ
  have hf (z : V) : ‖F z‖ ≤ ‖A‖ * ‖z‖ := (L A).le_opNorm z
  have hg (z : V) : ‖G z‖ ≤ ‖A⁻¹‖ * ‖z‖ := (L A⁻¹).le_opNorm z
  have hdet := (A.isUnit_iff_isUnit_det).mp ha
  have hGF (z : V) : G (F z) = z := by
    change ((L A⁻¹) * (L A)) z = z; rw [← map_mul, A.nonsing_inv_mul hdet, map_one]; rfl
  have hFG (z : V) : F (G z) = z := by
    change ((L A) * (L A⁻¹)) z = z; rw [← map_mul, A.mul_nonsing_inv hdet, map_one]; rfl
  have hx : x ≠ 0 := hxy.ne_zero 0
  have hy : y ≠ 0 := hxy.ne_zero 1
  have hfx : F x ≠ 0 := fun h => hx (by rw [← hGF x, h, map_zero])
  have hfy : F y ≠ 0 := fun h => hy (by rw [← hGF y, h, map_zero])
  have hnot (c : ℝ) : c • y ≠ x := linearIndependent_fin2.mp hxy |>.2 (c : ℂ)
  have hnot' (c : ℝ) : c • F y ≠ F x := by
    intro he; apply hnot c; simpa only [map_smul, hGF] using congrArg G he
  have hφ := angle_lt_pi x y hnot
  have hψ := angle_lt_pi (F x) (F y) hnot'
  have h₁ := upper F G (norm_nonneg _) (norm_nonneg _) hf hg hGF x y hx hy hfx hfy hφ hψ
  have h₂ := upper G F (norm_nonneg _) (norm_nonneg _) hg hf hFG (F x) (F y) hfx hfy
    (by rwa [hGF]) (by rwa [hGF]) hψ (by rwa [hGF, hGF])
  rw [hGF, hGF, mul_comm ‖A⁻¹‖] at h₂
  have hk : 0 < κ := by
    have h1 := (norm_pos_iff.mpr hfx).trans_le (hf x)
    have h2 := hg (F x); rw [hGF] at h2
    exact mul_pos (pos_of_mul_pos_left h1 (norm_nonneg _))
      (pos_of_mul_pos_left ((norm_pos_iff.mpr hx).trans_le h2) (norm_nonneg _))
  refine ⟨?_, h₁⟩
  change κ⁻¹ * tan (angle x y / 2) ≤ tan (angle (F x) (F y) / 2)
  rwa [inv_mul_le_iff₀ hk]

end Matrix
