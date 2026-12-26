/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.OrbitalPorts
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lagrange–Laplace normal modes

## 1. Secular matrices

The two coefficient matrices use the same axis ratios. Multiplying their rows by the circular
angular momenta makes them symmetric without needing to evaluate any Laplace integral.
-/

open Matrix Polynomial

namespace WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted

noncomputable section

-- Laplace coefficient.
-- $b_s^{(l)}(\alpha) = \frac{1}{\pi}\int_0^{2\pi}\frac{\cos(l\psi)}{\Delta^s}\,d\psi$ with
-- $\Delta = 1 - 2\alpha\cos\psi + \alpha^2$.
private def laplaceCoeff (s : ℝ) (l : ℕ) (α : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    Real.cos (l * ψ) / (1 - 2 * α * Real.cos ψ + α ^ 2) ^ s

-- Semi-major-axis ratio. $\alpha_{jk} = \min(a_j, a_k)/\max(a_j, a_k)$.
private def axisRatio {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  min (a j) (a k) / max (a j) (a k)

-- Exterior-perturber axis ratio. $\bar\alpha_{jk} = \alpha_{jk}$ if $a_j < a_k$ (perturber
-- exterior) and $\bar\alpha_{jk} = 1$ otherwise.
private def axisRatioBar {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  if a j < a k then axisRatio a j k else 1

/-- The eccentricity matrix. For distinct indices let `α` be the smaller axis divided by the
larger, and `ᾱ` be `α` if the row axis is smaller and one otherwise. Weight each column by
`n j / 4 * (m k / (M + m j)) * α * ᾱ`. Off the diagonal use the negative of this weight times
`b_{3/2}^{(2)}(α)`. On the diagonal sum the weights times `b_{3/2}^{(1)}(α)` over `k ≠ j`,
where `b` denotes the Laplace coefficient. -/
public def secularA {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then
      n j / 4 * ∑ l ∈ Finset.univ.erase j,
        m l / (M + m j) * axisRatio a j l * axisRatioBar a j l *
          laplaceCoeff (3 / 2) 1 (axisRatio a j l)
    else
      -(n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 2 (axisRatio a j k)

/-- The inclination matrix has the opposite diagonal to `secularA`. At `j ≠ k` it uses the
same positive-sign weight as in the diagonal sum for `secularA`, multiplied by the Laplace
coefficient `b_{3/2}^{(1)}` at the axis ratio. -/
public def secularB {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then -secularA M m a n j j
    else
      (n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 1 (axisRatio a j k)

/-- The circular angular momentum of planet `j`, equal to `m j * n j * a j ^ 2`. -/
@[expose]
public def secularLambda {N : ℕ} (m a n : Fin N → ℝ) (j : Fin N) : ℝ := m j * n j * a j ^ 2

/-! ## 2. Weighted symmetry, diagonalization and trajectories -/

variable {N : ℕ}

private lemma weighted_symm (G M : ℝ) (m a n : Fin N → ℝ) (hM : 0 < M)
    (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j) (hinj : Function.Injective a)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) :
    (diagonal (secularLambda m a n) * secularA M m a n).IsSymm ∧
    (diagonal (secularLambda m a n) * secularB M m a n).IsSymm := by
  let L := secularLambda m a n
  let A := diagonal L * secularA M m a n
  let B := diagonal L * secularB M m a n
  have ordered (j k : Fin N) (h : a j < a k) : A j k = A k j ∧ B j k = B k j := by
    have hjk : j ≠ k := fun he => h.ne (congrArg a he)
    -- Once the axes are ordered, both entries contain the same Laplace coefficient.
    have pair : L j * (n j / 4 * (m k / (M + m j)) * (a j / a k) * (a j / a k)) =
        L k * (n k / 4 * (m j / (M + m k)) * (a j / a k) * 1) := by
      have hj := add_pos hM (hm j)
      have hk := add_pos hM (hm k)
      unfold L secularLambda
      field_simp [(ha j).ne', (ha k).ne']
      linear_combination (m j * m k * (M + m k)) * hkep j -
        (m j * m k * (M + m j)) * hkep k
    have h₁ : axisRatio a j k = a j / a k := by
      rw [axisRatio, min_eq_left h.le, max_eq_right h.le]
    have h₂ : axisRatio a k j = a j / a k := by
      rw [axisRatio, min_eq_right h.le, max_eq_left h.le]
    simp only [A, B, diagonal_mul, secularA, secularB, ite_eq_right hjk, ite_eq_right hjk.symm,
      axisRatioBar, ite_eq_left h, ite_eq_right h.not_gt, h₁, h₂, neg_mul, mul_neg, ← mul_assoc]
    constructor
    · exact congrArg (fun z => -(z * laplaceCoeff (3 / 2) 2 (a j / a k)))
        (by simpa only [← mul_assoc] using pair)
    · exact congrArg (fun z => z * laplaceCoeff (3 / 2) 1 (a j / a k))
        (by simpa only [← mul_assoc] using pair)
  have entries (j k : Fin N) : A j k = A k j ∧ B j k = B k j := by
    by_cases he : j = k
    · subst k
      exact ⟨rfl, rfl⟩
    rcases lt_or_gt_of_ne (hinj.ne he) with h | h
    · exact ordered j k h
    · exact ⟨(ordered k j h).1.symm, (ordered k j h).2.symm⟩
  exact ⟨IsSymm.ext fun i j => (entries j i).1, IsSymm.ext fun i j => (entries j i).2⟩

/-- Apply `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary` after scaling the
coordinates by the square roots of the positive weights. -/
private lemma diagonalize (L : Fin N → ℝ) (hL : ∀ i, 0 < L i) (A : Matrix (Fin N) (Fin N) ℝ)
    (hs : (diagonal L * A).IsSymm) :
    ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * P = diagonal g ∧
      A.charpoly = ∏ i, (X - C (g i)) := by
  let d := fun i => Real.sqrt (L i)
  let D := diagonal d
  let E := diagonal fun i => (d i)⁻¹
  have hd (i) : 0 < d i := Real.sqrt_pos_of_pos (hL i)
  have de : D * E = 1 := by
    simp [D, E, diagonal_mul_diagonal, fun i => (hd i).ne']
  have ed : E * D = 1 := by
    simp [D, E, diagonal_mul_diagonal, fun i => (hd i).ne']
  let B := D * A * E
  have sym : B.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    intro i j
    have h := hs.apply i j
    rw [diagonal_mul, diagonal_mul] at h
    have si : d i ^ 2 = L i := Real.sq_sqrt (hL i).le
    have sj : d j ^ 2 = L j := Real.sq_sqrt (hL j).le
    rw [← si, ← sj] at h
    simp only [B, D, E, mul_diagonal, diagonal_mul]
    field_simp [(hd i).ne', (hd j).ne']
    linear_combination h
  let U := sym.eigenvectorUnitary.val
  have hu : star U * U = 1 := sym.eigenvectorUnitary.property.1
  have uh : U * star U = 1 := sym.eigenvectorUnitary.property.2
  refine ⟨E * U, star U * D, sym.eigenvalues, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, uh, one_mul, ed]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, de, one_mul, hu]
  · rw [Matrix.mul_assoc (star U) D, ← Matrix.mul_assoc _ E, Matrix.mul_assoc (star U)]
    exact sym.conjStarAlgAut_star_eigenvectorUnitary
  · have hb : B.charpoly = A.charpoly := by
      unfold B
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ed, one_mul]
    exact hb.symm.trans sym.charpoly_eq

private lemma scalar_mode (g : ℝ) (u v : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (g * v t) t) (hv : ∀ t, HasDerivAt v (-(g * u t)) t) :
    ∃ r β : ℝ, ∀ t, u t = r * Real.sin (g * t + β) ∧ v t = r * Real.cos (g * t + β) := by
  let z : ℂ := ⟨v 0, u 0⟩
  -- Rotate back by `g * t`. Neither the frequency nor the amplitude need be nonzero.
  let a := fun t => u t * Real.cos (g * t) - v t * Real.sin (g * t)
  let b := fun t => v t * Real.cos (g * t) + u t * Real.sin (g * t)
  have trig (t : ℝ) : HasDerivAt (fun s => g * s) g t := by
    simpa using (hasDerivAt_id t).const_mul g
  have ha (t) : HasDerivAt a 0 t := by
    convert ((hu t).mul (trig t).cos).sub ((hv t).mul (trig t).sin) using 1
    ring
  have hb (t) : HasDerivAt b 0 t := by
    convert ((hv t).mul (trig t).cos).add ((hu t).mul (trig t).sin) using 1
    ring
  refine ⟨‖z‖, z.arg, fun t => ?_⟩
  have h₁ := is_const_of_deriv_eq_zero (fun s => (ha s).differentiableAt)
    (fun s => (ha s).deriv) t 0
  have h₂ := is_const_of_deriv_eq_zero (fun s => (hb s).differentiableAt)
    (fun s => (hb s).deriv) t 0
  simp only [a, b, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, sub_zero, add_zero] at h₁ h₂
  have h₃ : ‖z‖ * Real.sin z.arg = u 0 := Complex.norm_mul_sin_arg z
  have h₄ : ‖z‖ * Real.cos z.arg = v 0 := Complex.norm_mul_cos_arg z
  rw [Real.sin_add, Real.cos_add]
  constructor
  · linear_combination -u t * Real.sin_sq_add_cos_sq (g * t) +
      Real.cos (g * t) * (h₁ - h₃) + Real.sin (g * t) * (h₂ - h₄)
  · linear_combination -v t * Real.sin_sq_add_cos_sq (g * t) -
      Real.sin (g * t) * (h₁ - h₃) + Real.cos (g * t) * (h₂ - h₄)

private lemma modes (A P Q : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ)
    (hp : P * Q = 1) (hd : Q * A * P = diagonal g)
    (x y : ℝ → Fin N → ℝ) (hx : ∀ t, HasDerivAt x (A *ᵥ y t) t)
    (hy : ∀ t, HasDerivAt y (-(A *ᵥ x t)) t) :
    ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
      x t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
      y t j = ∑ i, e j i * Real.cos (g i * t + β i) := by
  let F := Q.mulVecLin.toContinuousLinearMap
  have hQA : Q * A = diagonal g * Q := by
    rw [← hd, Matrix.mul_assoc (Q * A), hp, mul_one]
  have hF (w : Fin N → ℝ) (i : Fin N) : F (A *ᵥ w) i = g i * F w i := by
    change (Q *ᵥ (A *ᵥ w)) i = g i * (Q *ᵥ w) i
    rw [mulVec_mulVec, hQA, ← mulVec_mulVec, mulVec_diagonal]
  -- Each transformed coordinate rotates independently. Choose its phase only once.
  have hrot (i : Fin N) := scalar_mode (g i) (fun t => F (x t) i) (fun t => F (y t) i)
    (fun t => by
      rw [← hF]
      exact hasDerivAt_pi.mp (F.hasFDerivAt.comp_hasDerivAt t (hx t)) i)
    (fun t => by
      rw [← hF, ← Pi.neg_apply, ← map_neg]
      exact hasDerivAt_pi.mp (F.hasFDerivAt.comp_hasDerivAt t (hy t)) i)
  choose r β hrot using hrot
  have recover (w : Fin N → ℝ) : P *ᵥ F w = w := by
    change P *ᵥ (Q *ᵥ w) = w
    rw [mulVec_mulVec, hp, one_mulVec]
  refine ⟨fun j i => P j i * r i, β, fun t j => ⟨?_, ?_⟩⟩
  · refine (congrFun (recover (x t)) j).symm.trans ?_
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hrot i t).1, mul_assoc]
  · refine (congrFun (recover (y t)) j).symm.trans ?_
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hrot i t).2, mul_assoc]

private lemma conserved (L : Fin N → ℝ) (hL : ∀ i, 0 < L i) (A : Matrix (Fin N) (Fin N) ℝ)
    (hs : (diagonal L * A).IsSymm) (x y : ℝ → Fin N → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ y t) t) (hy : ∀ t, HasDerivAt y (-(A *ᵥ x t)) t) (t : ℝ) :
    (∑ j, L j * (x t j ^ 2 + y t j ^ 2)) = ∑ j, L j * (x 0 j ^ 2 + y 0 j ^ 2) ∧
    ∀ j, x t j ^ 2 + y t j ^ 2 ≤ (L j)⁻¹ * ∑ i, L i * (x 0 i ^ 2 + y 0 i ^ 2) := by
  let E := fun s => ∑ j, L j * (x s j ^ 2 + y s j ^ 2)
  have derivE (s : ℝ) : HasDerivAt E 0 s := by
    have hd (j : Fin N) : HasDerivAt (fun r => L j * (x r j ^ 2 + y r j ^ 2))
        (2 * (x s j * (L j * (A *ᵥ y s) j) - y s j * (L j * (A *ᵥ x s) j))) s := by
      convert (((hasDerivAt_pi.mp (hx s) j).fun_pow 2).add
        ((hasDerivAt_pi.mp (hy s) j).fun_pow 2)).const_mul (L j) using 1
      simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
    have hpair := hs.dotProduct_mulVec_comm (x := x s) (y := y s)
    simp only [← mulVec_mulVec, dotProduct, mulVec_diagonal] at hpair
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hpair, sub_self, mul_zero] at hsum
    exact hsum
  have he : E t = E 0 := is_const_of_deriv_eq_zero (fun s => (derivE s).differentiableAt)
    (fun s => (derivE s).deriv) t 0
  refine ⟨he, fun j => (le_inv_mul_iff₀ (hL j)).mpr ?_⟩
  refine le_trans ?_ he.le
  exact Finset.single_le_sum (f := fun i => L i * (x t i ^ 2 + y t i ^ 2))
    (fun i _ => mul_nonneg (hL i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (Finset.mem_univ j)

/-! ## 3. Stability of the linear secular system -/

/-- **Real normal modes of the Lagrange–Laplace system.** Assume positive `G`, stellar mass `M`,
planet masses `m`, distinct positive semi-major axes `a`, and positive mean motions `n` with
`n j ^ 2 * a j ^ 3 = G * (M + m j)`. The circular angular momenta symmetrize both secular
matrices. Each has mutually inverse real change-of-basis matrices giving a diagonal form.
Its characteristic polynomial splits into real linear factors. For each matrix `A`, every pair
solving `x' = A y`, `y' = -A x` on the real line expands in sines and cosines of these
frequencies, with one phase per mode and the same amplitudes in both components.
For simultaneous solutions the two weighted sums of squares are constant. Each planet's squared
eccentricity and inclination are bounded by the respective initial sum divided by its weight.

Also derived here from `OrbitalPorts.visViva`: at positive radius and negative specific energy
with gravitational parameter `G * (M + m j)` and semi-major axis `a j`, the squared speed is
`n j ^ 2 * a j ^ 3` times the difference of twice the reciprocal radius and the reciprocal axis. -/
public theorem lagrange_laplace_normal_modes {N : ℕ} (G M : ℝ)
    (m a n : Fin N → ℝ) (hG : 0 < G) (hM : 0 < M) (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (hinj : Function.Injective a) (hn : ∀ j, 0 < n j)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) :
    (∀ A ∈ ({secularA M m a n, secularB M m a n} : Set (Matrix (Fin N) (Fin N) ℝ)),
      ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ),
        P * Q = 1 ∧ Q * P = 1 ∧ Q * A * P = Matrix.diagonal d) ∧
    (∀ (j : Fin N) (x v : Fin 3 → ℝ), 0 < OrbitalPorts.radius x →
      OrbitalPorts.specificEnergy (G * (M + m j)) x v < 0 →
      OrbitalPorts.semiMajorAxis (G * (M + m j)) x v = a j →
      OrbitalPorts.speedSq v = n j ^ 2 * a j ^ 3 * (2 / OrbitalPorts.radius x - 1 / a j)) ∧
    (Matrix.diagonal (secularLambda m a n) * secularA M m a n).IsSymm ∧
    (Matrix.diagonal (secularLambda m a n) * secularB M m a n).IsSymm ∧
    (∃ g : Fin N → ℝ, (secularA M m a n).charpoly = ∏ i, (X - C (g i)) ∧
      ∀ hv kv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
        (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
        ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
          kv t j = ∑ i, e j i * Real.cos (g i * t + β i)) ∧
    (∃ s : Fin N → ℝ, (secularB M m a n).charpoly = ∏ i, (X - C (s i)) ∧
      ∀ pv qv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
        (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
        ∃ (I : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          pv t j = ∑ i, I j i * Real.sin (s i * t + β i) ∧
          qv t j = ∑ i, I j i * Real.cos (s i * t + β i)) ∧
    (∀ hv kv pv qv : ℝ → Fin N → ℝ,
      (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
      (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
      (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
      (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
      ∀ t,
        ∑ j, secularLambda m a n j * (hv t j ^ 2 + kv t j ^ 2) =
          ∑ j, secularLambda m a n j * (hv 0 j ^ 2 + kv 0 j ^ 2) ∧
        ∑ j, secularLambda m a n j * (pv t j ^ 2 + qv t j ^ 2) =
          ∑ j, secularLambda m a n j * (pv 0 j ^ 2 + qv 0 j ^ 2) ∧
        ∀ j,
          hv t j ^ 2 + kv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (hv 0 i ^ 2 + kv 0 i ^ 2) ∧
          pv t j ^ 2 + qv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (pv 0 i ^ 2 + qv 0 i ^ 2)) := by
  obtain ⟨hA, hB⟩ := weighted_symm G M m a n hM hm ha hinj hkep
  have hL (j) : 0 < secularLambda m a n j :=
    mul_pos (mul_pos (hm j) (hn j)) (pow_pos (ha j) 2)
  obtain ⟨P, Q, g, hp, hq, hd, hg⟩ := diagonalize _ hL _ hA
  obtain ⟨R, S, s, hr, hs, he, hchar⟩ := diagonalize _ hL _ hB
  refine ⟨?_, ?_, hA, hB, ⟨g, hg, modes _ P Q g hp hd⟩, ⟨s, hchar, modes _ R S s hr he⟩, ?_⟩
  · rintro A (rfl | h)
    · exact ⟨P, Q, g, hp, hq, hd⟩
    · rw [Set.mem_singleton_iff] at h
      subst A
      exact ⟨R, S, s, hr, hs, he⟩
  · intro j x v hx hE ha'
    rw [OrbitalPorts.visViva (mul_pos hG (add_pos hM (hm j))) hx hE, ha', hkep j]
  · intro hv kv pv qv hh hk hp' hq' t
    obtain ⟨ecc, hecc⟩ := conserved _ hL _ hA hv kv hh hk t
    obtain ⟨inc, hinc⟩ := conserved _ hL _ hB pv qv hp' hq' t
    exact ⟨ecc, inc, fun j => ⟨hecc j, hinc j⟩⟩

/-- **Lagrange–Laplace secular stability theorem.**
For $G > 0$, a star of mass $M > 0$ and planets of masses $m_j > 0$ with distinct semi-major axes
$a_j > 0$ and mean motions $n_j > 0$, $n_j^2 a_j^3 = G(M + m_j)$, let
$\alpha_{jk} = \min(a_j, a_k)/\max(a_j, a_k)$,
$\bar\alpha_{jk} = \alpha_{jk}$ if $a_j < a_k$ and $\bar\alpha_{jk} = 1$ otherwise,
$b_s^{(l)}(\alpha) = \frac{1}{\pi}\int_0^{2\pi}\frac{\cos(l\psi)}{\Delta^s}\,d\psi$ with
$\Delta = 1 - 2\alpha\cos\psi + \alpha^2$,
$c_{jk} = \frac{n_j}{4}\frac{m_k}{M + m_j}\alpha_{jk}\bar\alpha_{jk}$,
$A_{jj} = \sum_{k \ne j} c_{jk}b_{3/2}^{(1)}(\alpha_{jk})$, $B_{jj} = -A_{jj}$,
$A_{jk} = -c_{jk}b_{3/2}^{(2)}(\alpha_{jk})$ and $B_{jk} = c_{jk}b_{3/2}^{(1)}(\alpha_{jk})$ for
$j \ne k$, and $\Lambda_j = m_j n_j a_j^2$. The Lagrange–Laplace system $\dot h = Ak$,
$\dot k = -Ah$, $\dot p = Bq$, $\dot q = -Bp$ satisfies:
1. $\Lambda A$ and $\Lambda B$ are symmetric, $A$ and $B$ have real eigenvalues $g$, $s$, and every
   solution is $h_j = \sum_k e_{jk}\sin(g_k t + \beta_k)$,
   $k_j = \sum_k e_{jk}\cos(g_k t + \beta_k)$, and likewise for $(p, q)$ with frequencies $s_k$;
2. $\sum_j \Lambda_j(h_j^2 + k_j^2)$ and $\sum_j \Lambda_j(p_j^2 + q_j^2)$ are conserved;
3. $e_j(t)^2 \le \Lambda_j^{-1}\sum_k \Lambda_k e_k(0)^2$ and
   $I_j(t)^2 \le \Lambda_j^{-1}\sum_k \Lambda_k I_k(0)^2$ for all $t$, where $e_j^2 = h_j^2 + k_j^2$
   and $I_j^2 = p_j^2 + q_j^2$.

Sources:
- J.-L. Lagrange, Théorie des variations séculaires des éléments des planètes, Parts I and II,
  *Nouveaux Mémoires de l'Académie Royale des Sciences et Belles-Lettres de Berlin* (années 1781 and
  1782), credited for the linear secular equations, as presented in C. D. Murray and S. F. Dermott,
  *Solar System Dynamics*, Cambridge University Press (1999), Chapter 7 (Secular Perturbations),
  Sections 7.2 and 7.7, pp. 274-320,
  [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
- P.-S. Laplace, Mémoire sur les inégalités séculaires des planètes et des satellites, *Mémoires de
  l'Académie Royale des Sciences de Paris* (année 1784), credited for the conserved weighted sums
  and the resulting bounds on eccentricities and inclinations, as presented in S. Tremaine,
  *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press
  (2023), Section 5.2 (Lagrange–Laplace theory), pp. 267-276 (not read; unverified).
- C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999),
  Chapter 7 (Secular Perturbations), Section 7.7 (Generalised secular perturbations), pp.
  274-320, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817), for the
  coefficients $A_{jk}$ and $B_{jk}$ of the N-planet system (not read; unverified). -/
public theorem lagrange_laplace_secular_stability {N : ℕ} (G M : ℝ)
    (m a n : Fin N → ℝ) (hG : 0 < G) (hM : 0 < M) (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (hinj : Function.Injective a) (hn : ∀ j, 0 < n j)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) :
    (Matrix.diagonal (secularLambda m a n) * secularA M m a n).IsSymm ∧
    (Matrix.diagonal (secularLambda m a n) * secularB M m a n).IsSymm ∧
    (∃ g : Fin N → ℝ, (secularA M m a n).charpoly = ∏ i, (X - C (g i)) ∧
      ∀ hv kv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
        (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
        ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
          kv t j = ∑ i, e j i * Real.cos (g i * t + β i)) ∧
    (∃ s : Fin N → ℝ, (secularB M m a n).charpoly = ∏ i, (X - C (s i)) ∧
      ∀ pv qv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
        (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
        ∃ (I : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          pv t j = ∑ i, I j i * Real.sin (s i * t + β i) ∧
          qv t j = ∑ i, I j i * Real.cos (s i * t + β i)) ∧
    (∀ hv kv pv qv : ℝ → Fin N → ℝ,
      (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
      (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
      (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
      (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
      ∀ t,
        ∑ j, secularLambda m a n j * (hv t j ^ 2 + kv t j ^ 2) =
          ∑ j, secularLambda m a n j * (hv 0 j ^ 2 + kv 0 j ^ 2) ∧
        ∑ j, secularLambda m a n j * (pv t j ^ 2 + qv t j ^ 2) =
          ∑ j, secularLambda m a n j * (pv 0 j ^ 2 + qv 0 j ^ 2) ∧
        ∀ j,
          hv t j ^ 2 + kv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (hv 0 i ^ 2 + kv 0 i ^ 2) ∧
          pv t j ^ 2 + qv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (pv 0 i ^ 2 + qv 0 i ^ 2)) := by
  exact (lagrange_laplace_normal_modes G M m a n hG hM hm ha hinj hn hkep).2.2

end

end WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted
