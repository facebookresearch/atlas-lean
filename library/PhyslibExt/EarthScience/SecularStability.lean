/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PhyslibExt.EarthScience.SecularStability.Coefficients
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Lagrange–Laplace secular stability

Eccentricity and inclination stay bounded along every solution of the linear secular model.

## i. Overview

The same circular weights make the eccentricity and inclination matrices symmetric
after row scaling. Each system admits a real modal basis. Its two coordinates in
each mode rotate with a single phase. The weighted sums of squares are constant,
so each pair of components has a bound uniform in time.

## ii. Key results

- `lagrange_laplace_secular_stability` proves the two symmetries, the characteristic
  polynomial factorizations, the modal expansions and the bounds in the linear system.

## iii. Table of contents

- A. Diagonalization with the circular weights
- B. Rotation and reconstruction of the secular modes
- C. Conservation and component bounds
- D. The two secular systems

## iv. References

- [R. Fitzpatrick, *Introduction to Celestial Mechanics*
  (2nd ed., Secular evolution of planetary orbits, (10.59)–(10.76))][fitzpatricksecular]
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary` for diagonalization,
  `Matrix.charpoly_mul_comm` and `Matrix.charpoly_diagonal` for the characteristic polynomial,
  `Complex.norm_mul_sin_arg` and `Complex.norm_mul_cos_arg` for phase reconstruction,
  and `Matrix.dotProduct_transpose_mulVec` for the weighted pairing.
-/

open Matrix Polynomial PhyslibExt.EarthScience.SecularStability

namespace WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted

/-! ## A. Diagonalization with the circular weights -/

private lemma symmetric_scaling {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (hA : (Matrix.diagonal w * A).IsSymm) :
    ∃ D E : Matrix (Fin N) (Fin N) ℝ, D * E = 1 ∧ E * D = 1 ∧ (D * A * E).IsHermitian := by
  let D := Matrix.diagonal fun j => Real.sqrt (w j)
  let E := Matrix.diagonal fun j => (Real.sqrt (w j))⁻¹
  have hDD : D * D = Matrix.diagonal w := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j => Real.mul_self_sqrt (hw j).le)
  have hED : E * D = 1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j => inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw j)).ne')
  have hDE : D * E = 1 := by
    have hc : Commute D E := Matrix.commute_diagonal _ _
    exact hc.eq.trans hED
  have hE : E.IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_diagonal _)
  have hs := isHermitian_mul_mul_conjTranspose E (isHermitian_iff_isSymm.mpr hA)
  rw [hE.eq, ← hDD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hED, one_mul] at hs
  exact ⟨D, E, hDE, hED, hs⟩

-- The same frequencies factor the characteristic polynomial and rotate the modal coordinates.
private lemma weighted_spectral {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (hA : (Matrix.diagonal w * A).IsSymm) :
    ∃ g : Fin N → ℝ, A.charpoly = ∏ i, (X - C (g i)) ∧
      ∃ P Q : Matrix (Fin N) (Fin N) ℝ,
        P * Q = 1 ∧ Q * P = 1 ∧ Q * A = Matrix.diagonal g * Q := by
  obtain ⟨D, E, hDE, hED, hs⟩ := symmetric_scaling A w hw hA
  let U : Matrix (Fin N) (Fin N) ℝ := hs.eigenvectorUnitary
  let V := star U
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hs.eigenvectorUnitary
  let P := E * U
  let Q := V * D
  have hPQ : P * Q = 1 := by
    unfold P Q
    rw [← Matrix.mul_assoc, Matrix.mul_assoc E U V, hUV, mul_one, hED]
  have hQP : Q * P = 1 := by
    unfold P Q
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V D E, hDE, mul_one, hVU]
  have hdiag : Q * A * P = Matrix.diagonal hs.eigenvalues := by
    have h := hs.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    calc
      Q * A * P = V * (D * A * E) * U := by simp only [P, Q, Matrix.mul_assoc]
      _ = _ := h
  refine ⟨hs.eigenvalues, ?_, P, Q, hPQ, hQP, ?_⟩
  · calc
      A.charpoly = (P * (Q * A)).charpoly := by rw [← Matrix.mul_assoc, hPQ, one_mul]
      _ = (Q * A * P).charpoly := Matrix.charpoly_mul_comm _ _
      _ = _ := by rw [hdiag, Matrix.charpoly_diagonal]
  · rw [← hdiag, Matrix.mul_assoc (Q * A) P Q, hPQ, mul_one]

/-! ## B. Rotation and reconstruction of the secular modes -/

-- Rotating from the intermediate time s to a fixed time t gives a constant first component.
private lemma first_component (g : ℝ) (x y : ℝ → ℝ)
    (hx : ∀ s, HasDerivAt x (g * y s) s) (hy : ∀ s, HasDerivAt y (-(g * x s)) s) (t : ℝ) :
    x t = x 0 * Real.cos (g * t) + y 0 * Real.sin (g * t) := by
  let f (s : ℝ) := x s * Real.cos (g * (t - s)) + y s * Real.sin (g * (t - s))
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hθ := ((hasDerivAt_id' s).const_sub t).const_mul g
    convert ((hx s).mul hθ.cos).add ((hy s).mul hθ.sin) using 1
    ring
  have h := is_const_of_deriv_eq_zero (f := f) (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  simpa [f] using h

private lemma single_mode (g : ℝ) (x y : ℝ → ℝ)
    (hx : ∀ s, HasDerivAt x (g * y s) s) (hy : ∀ s, HasDerivAt y (-(g * x s)) s) :
    ∃ a b : ℝ, ∀ t, x t = a * Real.sin (g * t + b) ∧ y t = a * Real.cos (g * t + b) := by
  let z : ℂ := ⟨y 0, x 0⟩
  have hs : ‖z‖ * Real.sin z.arg = x 0 := Complex.norm_mul_sin_arg z
  have hc : ‖z‖ * Real.cos z.arg = y 0 := Complex.norm_mul_cos_arg z
  refine ⟨‖z‖, z.arg, fun t => ?_⟩
  constructor
  · rw [first_component g x y hx hy t, ← hs, ← hc, Real.sin_add]
    ring
  · have h := first_component (-g) y x (fun s => by simpa using hy s)
      (fun s => by simpa using hx s) t
    rw [h, neg_mul, Real.cos_neg, Real.sin_neg, ← hs, ← hc, Real.cos_add]
    ring

private lemma row_derivative {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    {v : ℝ → Fin N → ℝ} {d : Fin N → ℝ} {t : ℝ} (hd : HasDerivAt v d t) :
    HasDerivAt (fun s => (Q *ᵥ v s) i) ((Q *ᵥ d) i) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun j s => Q i j * v s j)
    (A' := fun j => Q i j * d j) fun j _ => (hasDerivAt_pi.mp hd j).const_mul (Q i j)

-- Each mode has a single phase, including repeated and stationary modes.
private lemma modal_expansion {N : ℕ} (A P Q : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ)
    (hPQ : P * Q = 1) (hQA : Q * A = Matrix.diagonal g * Q) (hv kv : ℝ → Fin N → ℝ)
    (hh : ∀ t, HasDerivAt hv (A *ᵥ kv t) t) (hk : ∀ t, HasDerivAt kv (-(A *ᵥ hv t)) t) :
    ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
      hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
      kv t j = ∑ i, e j i * Real.cos (g i * t + β i) := by
  have project (v : Fin N → ℝ) (i : Fin N) : (Q *ᵥ A *ᵥ v) i = g i * (Q *ᵥ v) i := by
    rw [mulVec_mulVec, hQA, ← mulVec_mulVec, mulVec_diagonal]
  have modes (i : Fin N) : ∃ a b : ℝ, ∀ t,
      (Q *ᵥ hv t) i = a * Real.sin (g i * t + b) ∧
      (Q *ᵥ kv t) i = a * Real.cos (g i * t + b) := by
    apply single_mode (g i) (fun t => (Q *ᵥ hv t) i) (fun t => (Q *ᵥ kv t) i)
    · intro t
      have h := row_derivative Q i (hh t)
      rwa [project] at h
    · intro t
      have h := row_derivative Q i (hk t)
      rwa [mulVec_neg, Pi.neg_apply, project] at h
  choose r β h using modes
  refine ⟨fun j i => P j i * r i, β, fun t j => ?_⟩
  have recover (v : Fin N → ℝ) : v j = ∑ i, P j i * (Q *ᵥ v) i := by
    change v j = (P *ᵥ Q *ᵥ v) j
    rw [mulVec_mulVec, hPQ, one_mulVec]
  constructor
  · rw [recover (hv t)]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i t).1, mul_assoc]
  · rw [recover (kv t)]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i t).2, mul_assoc]

private lemma modes_of_symmetry {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hA : (diagonal w * A).IsSymm) :
    ∃ g : Fin N → ℝ, A.charpoly = ∏ i, (X - C (g i)) ∧
      ∀ hv kv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt hv (A *ᵥ kv t) t) →
        (∀ t, HasDerivAt kv (-(A *ᵥ hv t)) t) →
        ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
          kv t j = ∑ i, e j i * Real.cos (g i * t + β i) := by
  obtain ⟨g, hchar, P, Q, hPQ, _, hQA⟩ := weighted_spectral A w hw hA
  exact ⟨g, hchar, modal_expansion A P Q g hPQ hQA⟩

/-! ## C. Conservation and component bounds -/

private lemma weighted_pairing {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ}
    (hA : (diagonal w * A).IsSymm) (x y : Fin N → ℝ) :
    ∑ j, x j * (w j * (A *ᵥ y) j) = ∑ j, y j * (w j * (A *ᵥ x) j) := by
  have h := dotProduct_transpose_mulVec (diagonal w * A) x y
  rw [hA.eq] at h
  simpa only [← mulVec_mulVec, dotProduct, mulVec_diagonal] using h

-- The weighted sum is constant, so it bounds each individual nonnegative term.
private lemma weighted_energy {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (hw : ∀ j, 0 < w j) (hA : (Matrix.diagonal w * A).IsSymm) (hv kv : ℝ → Fin N → ℝ)
    (hh : ∀ t, HasDerivAt hv (A *ᵥ kv t) t) (hk : ∀ t, HasDerivAt kv (-(A *ᵥ hv t)) t) :
    ∀ t, (∑ j, w j * (hv t j ^ 2 + kv t j ^ 2)) =
      (∑ j, w j * (hv 0 j ^ 2 + kv 0 j ^ 2)) ∧
      ∀ j, hv t j ^ 2 + kv t j ^ 2 ≤
        (w j)⁻¹ * ∑ i, w i * (hv 0 i ^ 2 + kv 0 i ^ 2) := by
  let E (t : ℝ) := ∑ j, w j * (hv t j ^ 2 + kv t j ^ 2)
  have hd (s : ℝ) : HasDerivAt E 0 s := by
    have h (j : Fin N) : HasDerivAt (fun t => w j * (hv t j ^ 2 + kv t j ^ 2))
        (2 * (hv s j * (w j * (A *ᵥ kv s) j) - kv s j * (w j * (A *ᵥ hv s) j))) s := by
      have dh := hasDerivAt_pi.mp (hh s) j
      have dk := hasDerivAt_pi.mp (hk s) j
      simp only [pow_two]
      apply (((dh.mul dh).add (dk.mul dk)).const_mul (w j)).congr_deriv
      rw [Pi.neg_apply]
      ring
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)
    rwa [← Finset.mul_sum, Finset.sum_sub_distrib, weighted_pairing hA, sub_self, mul_zero] at hs
  intro t
  have he : E t = E 0 := is_const_of_deriv_eq_zero (f := E)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  refine ⟨he, fun j => (le_inv_mul_iff₀ (hw j)).mpr ?_⟩
  apply le_trans _ he.le
  exact Finset.single_le_sum (f := fun i => w i * (hv t i ^ 2 + kv t i ^ 2))
    (fun i _ => mul_nonneg (hw i).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Finset.mem_univ j)

/-! ## D. The two secular systems -/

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

The positive gravitational constant and distinct semi-major axes specify the physical
regime. Distinct axes keep each off-diagonal ratio below one, so the Laplace integrals
are nonsingular. The symmetry proof uses Kepler's equality without requiring the sign
of $G$. It uses the same Laplace coefficient in both orders without evaluating the integral.

Sources:
- [R. Fitzpatrick, *Introduction to Celestial Mechanics*
  (2nd ed., Secular evolution of planetary orbits, (10.59)–(10.76))][fitzpatricksecular]
  gives the matrices and mode formulas for eight planets. That convention uses the sine
  of the inclination in the two inclination components. Here the size is defined by
  the two components in the linear model. The general finite-dimensional decomposition,
  conservation laws and bounds are derived here.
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
    (m a n : Fin N → ℝ) (_hG : 0 < G) (hM : 0 < M) (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (_hinj : Function.Injective a) (hn : ∀ j, 0 < n j)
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
  have hw := secularLambda_pos hm ha hn
  obtain ⟨hA, hB⟩ := weighted_symmetry hM hm ha hkep
  refine ⟨hA, hB, modes_of_symmetry hw hA, modes_of_symmetry hw hB, ?_⟩
  intro hv kv pv qv hh hk hp hq t
  obtain ⟨ha₀, ha₁⟩ := weighted_energy _ _ hw hA hv kv hh hk t
  obtain ⟨hb₀, hb₁⟩ := weighted_energy _ _ hw hB pv qv hp hq t
  exact ⟨ha₀, hb₀, fun j => ⟨ha₁ j, hb₁ j⟩⟩

end WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted
