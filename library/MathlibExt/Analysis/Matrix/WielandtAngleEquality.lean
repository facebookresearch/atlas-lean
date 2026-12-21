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
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality in the generalized Wielandt inequality

For independent unit inputs, a maximal increase in half-angle tangent forces equal image norms
and extremal stretching on the sum and difference. Conversely, the Gram eigenspace conditions
force those two stretch factors and the equality of the image norms. Negating one input gives
the equality criterion for maximal contraction of the angle.
-/

open Real InnerProductGeometry
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix
namespace WielandtEquality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

-- Factor the positive Gram difference as D*D. Its quadratic form vanishes at x iff Dx = 0.
private lemma gram_equality (P Q : V →L[ℂ] V) (h : ∀ z, ‖P z‖ ≤ ‖Q z‖) (x : V) :
    ‖P x‖ ^ 2 = ‖Q x‖ ^ 2 ↔ (star P * P) x = (star Q * Q) x := by
  have hpos : 0 ≤ star Q * Q - star P * P := sub_nonneg.mpr
    ((ContinuousLinearMap.norm_map_le_norm_map_iff_le P Q).mp h)
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos
  have gram (T : V →L[ℂ] V) : (inner ℂ x ((star T * T) x)).re = ‖T x‖ ^ 2 := by
    change (inner ℂ x (T.adjoint (T x))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have hval : ‖D x‖ ^ 2 = ‖Q x‖ ^ 2 - ‖P x‖ ^ 2 := by
    rw [← gram, ← hD, sub_apply, inner_sub_right, Complex.sub_re, gram, gram]
  constructor
  · intro he; have hz : D x = 0 := by simpa [he] using hval
    have hzero : (star Q * Q - star P * P) x = 0 := by rw [hD, mul_apply_eq_comp, hz, map_zero]
    exact (sub_eq_zero.mp hzero).symm
  · intro he; rw [← gram, ← gram, he]

private lemma scal_gram (a : ℝ) (x : V) :
    let P : V →L[ℂ] V := (a : ℂ) • 1
    (star P * P) x = (a ^ 2 : ℝ) • x := by
  intro P; simp [P, star_smul, smul_smul, pow_two]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def gap (x y : E) := ‖x‖ * ‖y‖ - inner ℝ x y

-- Use the weights of the input vectors; their weighted norms are then equal. The corresponding
-- weighted output norms need not be equal, but the square of their difference is nonnegative.

private lemma gap_upper (F : E →ₗ[ℝ] E) (M : ℝ) (hF : ∀ z, ‖F z‖ ≤ M * ‖z‖)
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) : gap (F x) (F y) ≤ M ^ 2 * gap x y := by
  have hx' := norm_pos_iff.mpr hx; have hy' := norm_pos_iff.mpr hy
  let z := ‖y‖ • x - ‖x‖ • y
  have hz : ‖z‖ ^ 2 = 2 * ‖x‖ * ‖y‖ * gap x y := by
    simp only [z, gap, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right]; ring
  have hlow : 2 * ‖x‖ * ‖y‖ * gap (F x) (F y) ≤ ‖F z‖ ^ 2 := by
    simp only [z, gap, map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right]
    nlinarith only [sq_nonneg (‖y‖ * ‖F x‖ - ‖x‖ * ‖F y‖)]
  have h := hlow.trans (pow_le_pow_left₀ (norm_nonneg _) (hF z) 2)
  rw [mul_pow, hz] at h
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * ‖x‖ * ‖y‖ by positivity)).mp
  linarith only [h]

private lemma half_id (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (h : angle x y < π) :
    0 < gap x (-y) ∧ tan (angle x y / 2) ^ 2 * gap x (-y) = gap x y := by
  let θ := angle x y / 2
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo
    ⟨by dsimp [θ]; linarith [angle_nonneg x y, pi_pos], by dsimp [θ]; linarith⟩
  have hh := cos_angle_mul_norm_mul_norm x y
  have hd : cos (angle x y) = 2 * cos θ ^ 2 - 1 := by
    rw [← cos_two_mul, show 2 * θ = angle x y by dsimp [θ]; ring]
  have hsum : gap x (-y) = ‖x‖ * ‖y‖ * (2 * cos θ ^ 2) := by
    simp only [gap, norm_neg, inner_neg_right, sub_neg_eq_add]; rw [← hh, hd]; ring
  have hdif : gap x y = ‖x‖ * ‖y‖ * (2 * sin θ ^ 2) := by
    rw [gap, ← hh, hd, Real.sin_sq]; ring
  rw [hsum, hdif]; refine ⟨by positivity, ?_⟩
  change tan θ ^ 2 * _ = _; rw [tan_eq_sin_div_cos]; field_simp [hc.ne']

private noncomputable abbrev ht (x y : E) := tan (angle x y / 2)

private lemma fan (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (ha : 0 < angle x y) (hb : angle x y < π) :
    0 < ht x y ∧ 0 < gap x (-y) ∧ ht x y ^ 2 * gap x (-y) = gap x y := by
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  exact half_id x y hx hy hb

-- A sharp ratio forces equality in both positive factors used to bound it.

private lemma equal_gaps {t s p q P Q M N : ℝ} (ht : 0 < t) (hs : 0 < s) (hP : 0 < P)
    (hM : 0 < M) (hN : 0 < N) (hi : t ^ 2 * p = q) (ho : s ^ 2 * P = Q)
    (h₁ : Q ≤ M ^ 2 * q) (h₂ : p ≤ N ^ 2 * P) :
    s = M * N * t ↔ Q = M ^ 2 * q ∧ p = N ^ 2 * P := by
  have chain : M ^ 2 * q ≤ (M * N * t) ^ 2 * P := by
    rw [← hi]
    nlinarith only [mul_nonneg (sq_nonneg (M * t)) (sub_nonneg.mpr h₂)]
  constructor
  · intro he
    have last : Q = (M * N * t) ^ 2 * P := by rw [← ho, he]
    have first := le_antisymm h₁ (chain.trans_eq last.symm)
    refine ⟨first, ?_⟩
    apply (mul_right_inj' (sq_pos_of_pos (mul_pos hM ht)).ne').mp
    nlinarith only [first, last, congrArg (fun z : ℝ => M ^ 2 * z) hi]
  · rintro ⟨he, he'⟩
    apply (sq_eq_sq₀ hs.le (mul_pos (mul_pos hM hN) ht).le).mp
    apply (mul_left_inj' hP.ne').mp
    rw [ho, he, ← hi, he']; ring

-- For unit inputs, a sharp upper ratio also forces the two output norms to match.

private lemma geometric (F G : E →ₗ[ℝ] E) (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ z, ‖F z‖ ≤ M * ‖z‖) (hg : ∀ z, ‖G z‖ ≤ N * ‖z‖) (hGF : ∀ z, G (F z) = z)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : F x ≠ 0) (hy' : F y ≠ 0)
    (hi : 0 < angle x y ∧ angle x y < π) (ho : 0 < angle (F x) (F y) ∧ angle (F x) (F y) < π) :
    ht (F x) (F y) = M * N * ht x y ↔ ‖F x‖ = ‖F y‖ ∧
      ‖F (x + y)‖ ^ 2 = N⁻¹ ^ 2 * ‖x + y‖ ^ 2 ∧ ‖F (x - y)‖ ^ 2 = M ^ 2 * ‖x - y‖ ^ 2 := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ one_ne_zero)
  obtain ⟨ht, _, hφ⟩ := fan x y hx0 hy0 hi.1 hi.2
  obtain ⟨hs, hP, hψ⟩ := fan _ _ hx' hy' ho.1 ho.2
  have hm := gap_upper F M hf x y hx0 hy0
  have hn := gap_upper G N hg (F x) (-(F y)) hx' (neg_ne_zero.mpr hy')
  rw [map_neg, hGF, hGF] at hn
  rw [equal_gaps ht hs hP hM hN hφ hψ hm hn]
  have hplus : ‖x + y‖ ^ 2 = 2 * gap x (-y) := by simp [norm_add_sq_real, gap, hx, hy]; ring
  have hminus : ‖x - y‖ ^ 2 = 2 * gap x y := by simp [norm_sub_sq_real, gap, hx, hy]; ring
  have hd₁ : ‖F (x - y)‖ ^ 2 = (‖F x‖ - ‖F y‖) ^ 2 + 2 * gap (F x) (F y) := by
    rw [map_sub, norm_sub_sq_real, gap]
    ring
  have hd₂ : ‖F (x + y)‖ ^ 2 = (‖F x‖ - ‖F y‖) ^ 2 + 2 * gap (F x) (-(F y)) := by
    simp [map_add, norm_add_sq_real, gap]
    ring
  constructor
  · rintro ⟨hm', hn'⟩
    have hbound := pow_le_pow_left₀ (norm_nonneg _) (hf (x - y)) 2
    rw [mul_pow, hminus, hd₁, hm'] at hbound
    have he : ‖F x‖ = ‖F y‖ := by nlinarith [sq_nonneg (‖F x‖ - ‖F y‖)]
    rw [hd₁, hd₂, he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, hplus, hminus, hm', hn']
    refine ⟨rfl, ?_, by ring⟩; field_simp
  · rintro ⟨he, ha, hb⟩
    rw [hd₂, he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, hplus, inv_pow] at ha
    rw [hd₁, he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, hminus] at hb
    field_simp at ha
    exact ⟨by linarith, by linarith⟩

private lemma span_angle (x y : E) (hn : ∀ c : ℝ, c • y ≠ x) :
    0 < angle x y ∧ angle x y < π := by
  constructor
  · apply (angle_nonneg _ _).lt_of_ne; intro h
    obtain ⟨_, r, _, hr⟩ := angle_eq_zero_iff.mp ((angle_comm y x).trans h.symm)
    exact hn r hr.symm
  · apply (angle_le_pi _ _).lt_of_ne; intro h
    obtain ⟨_, r, _, hr⟩ := angle_eq_pi_iff.mp ((angle_comm y x).trans h)
    exact hn r hr.symm

private lemma inner_sum_sub (x y : E) : inner ℝ (x + y) (x - y) = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm y x]
  ring

private lemma complementary (x y : E) : ht x (-y) = (ht x y)⁻¹ := by
  unfold ht
  rw [angle_neg_right, show (π - angle x y) / 2 = π / 2 - angle x y / 2 by ring, tan_pi_div_two_sub]

end WielandtEquality

open WielandtEquality in
/-- **Equality cases in the generalized Wielandt vector-angle bound.** Let $A$ be an invertible
complex matrix, $u,v$ complex-linearly independent unit vectors, and $\phi,\psi$ the angles
between $u,v$ and $Au,Av$ computed from the real part of the inner product. Put
$\kappa=\|A\|_2\|A^{-1}\|_2$. Then $\tan(\psi/2)=\kappa\tan(\phi/2)$ if and only if $u+v$
is in the $\|A^{-1}\|_2^{-2}$-eigenspace of $A^*A$ and $u-v$ in its $\|A\|_2^2$-eigenspace.
For $\tan(\psi/2)=\kappa^{-1}\tan(\phi/2)$ the two eigenspaces exchange roles. No distinctness of
the extreme eigenvalues is assumed.

Source: M. Lin and G. Sinnamon, *The Generalized Wielandt Inequality in Inner Product Spaces*,
Eurasian Math. J. 3 (2012), 72–85; read in arXiv:1201.6294v1, §3, Theorem 3.1, p. 9
(https://arxiv.org/pdf/1201.6294v1#page=9). These are the theorem's two equality
characterizations specialized to unit inputs, with the extreme eigenvalues expressed by
Euclidean operator norms. -/
public theorem generalized_wielandt_vector_angles_eq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit A) (u v : EuclideanSpace ℂ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : LinearIndependent ℂ ![u, v]) :
    let f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A
    let B := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Aᴴ * A)
    let t (x y : EuclideanSpace ℂ (Fin n)) := tan (arccos ((inner ℂ x y).re / (‖x‖ * ‖y‖)) / 2)
    (t (f u) (f v) = (‖A‖ * ‖A⁻¹‖) * t u v ↔ B (u + v) = (‖A⁻¹‖⁻¹ ^ 2 : ℝ) • (u + v) ∧
      B (u - v) = (‖A‖ ^ 2 : ℝ) • (u - v)) ∧
    (t (f u) (f v) = (‖A‖ * ‖A⁻¹‖)⁻¹ * t u v ↔ B (u - v) = (‖A⁻¹‖⁻¹ ^ 2 : ℝ) • (u - v) ∧
      B (u + v) = (‖A‖ ^ 2 : ℝ) • (u + v)) := by
  intro f B t
  let V := EuclideanSpace ℂ (Fin n)
  let _ := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin n))
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  let g := L A⁻¹
  let F := f.toLinearMap.restrictScalars ℝ
  let G := g.toLinearMap.restrictScalars ℝ
  let M := ‖A‖; let N := ‖A⁻¹‖
  have hdet := (A.isUnit_iff_isUnit_det).mp ha
  have hGF (z : V) : G (F z) = z := by
    change ((L A⁻¹) * (L A)) z = z; rw [← map_mul, A.nonsing_inv_mul hdet, map_one]; rfl
  have hf (z : V) : ‖F z‖ ≤ M * ‖z‖ := f.le_opNorm z
  have hg (z : V) : ‖G z‖ ≤ N * ‖z‖ := g.le_opNorm z
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have fv0 {z : V} (hz : z ≠ 0) : F z ≠ 0 := fun h => hz (by rw [← hGF z, h, map_zero])
  have hm : 0 < M := pos_of_mul_pos_left ((norm_pos_iff.mpr (fv0 hu0)).trans_le (hf u))
    (norm_nonneg _)
  have hn : 0 < N := by
    have h := hg (F u)
    rw [hGF] at h
    exact pos_of_mul_pos_left ((norm_pos_iff.mpr hu0).trans_le h) (norm_nonneg _)
  have gram : B = star f * f := by change L (_ * _) = _; rw [map_mul, ← map_star]; rfl
  let scalar (a : ℝ) : V →L[ℂ] V := (a : ℂ) • 1
  have ns (a : ℝ) (z : V) : ‖scalar a z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
    simp [scalar, norm_smul, mul_pow, Real.norm_eq_abs]
  have high (z : V) : ‖F z‖ ^ 2 = M ^ 2 * ‖z‖ ^ 2 ↔ B z = M ^ 2 • z := by
    have hdom (w : V) : ‖f w‖ ≤ ‖scalar M w‖ := by
      have hh : ‖f w‖ ≤ M * ‖w‖ := hf w
      simpa [scalar, norm_smul, Real.norm_eq_abs, abs_of_pos hm] using hh
    have he := gram_equality f (scalar M) hdom z; rw [ns, scal_gram, ← gram] at he; exact he
  have low (z : V) : ‖F z‖ ^ 2 = N⁻¹ ^ 2 * ‖z‖ ^ 2 ↔ B z = N⁻¹ ^ 2 • z := by
    have hdom (w : V) : ‖scalar N⁻¹ w‖ ≤ ‖f w‖ := by
      have h := hg (F w); rw [hGF] at h
      have hh : N⁻¹ * ‖w‖ ≤ ‖f w‖ := (inv_mul_le_iff₀ hn).mpr h
      simpa [scalar, norm_smul, Real.norm_eq_abs, abs_of_pos hn] using hh
    have he := gram_equality (scalar N⁻¹) f hdom z
    rw [ns, scal_gram, ← gram] at he
    exact ⟨fun h => (he.mp h.symm).symm, fun h => (he.mpr h.symm).symm⟩
  have straight (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hnc : ∀ c : ℝ, c • y ≠ x) :
      ht (F x) (F y) = M * N * ht x y ↔ B (x + y) = N⁻¹ ^ 2 • (x + y) ∧ B (x - y) = M ^ 2 •
        (x - y) := by
    have hnc' (c : ℝ) : c • F y ≠ F x := by
      intro he
      apply hnc c
      simpa only [map_smul, hGF] using congrArg G he
    rw [geometric F G M N hm hn hf hg hGF x y hx hy (fv0 (norm_ne_zero_iff.mp (hx ▸ one_ne_zero)))
      (fv0 (norm_ne_zero_iff.mp (hy ▸ one_ne_zero))) (span_angle x y hnc)
        (span_angle _ _ hnc'), low, high]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    have his : inner ℂ (f (x + y)) (f (x - y)) = inner ℂ (B (x + y)) (x - y) :=
      by rw [gram]; exact (ContinuousLinearMap.adjoint_inner_left f _ _).symm
    have hzero : inner ℝ (F x + F y) (F x - F y) = 0 := by
      change (inner ℂ (f x + f y) (f x - f y)).re = 0
      rw [← map_add, ← map_sub, his, he.1]; change inner ℝ (N⁻¹ ^ 2 • (x + y)) (x - y) = 0
      rw [real_inner_smul_left, inner_sum_sub, hx, hy, sub_self, mul_zero]
    rw [inner_sum_sub] at hzero
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hzero)
  have hnc (c : ℝ) : c • v ≠ u := (linearIndependent_fin2.mp h).2 (c : ℂ)
  refine ⟨straight u v hu hv hnc, ?_⟩
  -- Negating v complements both angles and exchanges the sum and difference.
  have he := straight u (-v) hu ((norm_neg _).trans hv) (fun c => by simpa using hnc (-c))
  rw [map_neg, complementary, complementary, ← sub_eq_add_neg, sub_neg_eq_add] at he
  change (ht (F u) (F v) = (M * N)⁻¹ * ht u v ↔ _)
  rw [← he]; constructor
  · intro h; rw [h, _root_.mul_inv_rev, inv_inv, mul_comm]
  · intro h
    have h' := congrArg Inv.inv h
    simpa only [inv_inv, _root_.mul_inv_rev, mul_comm (ht u v)] using h'

end Matrix
