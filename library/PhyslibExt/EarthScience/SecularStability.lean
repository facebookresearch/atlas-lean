/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.SecularStability.Coefficients
public import PhyslibExt.EarthScience.SecularStability.Energy
public import PhyslibExt.EarthScience.SecularStability.Modes
public import PhyslibExt.EarthScience.SecularStability.Spectral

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

- A. Solutions of one weighted system
- B. The two secular systems

## iv. References

- [R. Fitzpatrick, *Introduction to Celestial Mechanics*
  (2nd ed., Secular evolution of planetary orbits, (10.59)–(10.76))][fitzpatricksecular]
-/

open Matrix Polynomial PhyslibExt.EarthScience.SecularStability

namespace WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted

/-! ## A. Solutions of one weighted system -/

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

/-! ## B. The two secular systems -/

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
