/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.DelayedKuramoto.CharacteristicMatrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# Linear stability of the synchronized state of the delayed Kuramoto network

For the fixed-delay Kuramoto network, if $\cos(\Omega\tau_{ij}) > 0$ on every connected pair,
then every zero $\lambda \ne 0$ of the characteristic determinant at slope $\Omega$ has negative
real part: the synchronized state with frequency $\Omega$ is linearly stable.

## Main results

* `Network.re_neg_of_det_characteristicMatrix_eq_zero`: the statement above.

## References

* [S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white matter
  network model with adaptive state-dependent delays* (Section Synchronized state and stability
  with plastic delays, Eqs. (15)–(17) (the non-plastic case $\kappa = 0$))][park2020synchronization]
  (not read; unverified)
-/

public section

namespace Domains.Biology.Neuroscience.DelayedKuramoto.Network

open MathlibExt.Analysis.ODE.DelayInstability Matrix

variable {N : ℕ} (G : Network N)

/-- **Positive coupling cosines place the nonzero characteristic roots of the delayed Kuramoto
network in the open left half-plane.** Let $N \ge 2$ phase oscillators with common natural
frequency $\omega_0 \in \mathbb R$, coupling gain $g > 0$, adjacency coefficients
$a_{ij} \in \{0,1\}$ with no self-coupling ($a_{ii} = 0$ for every $i$) and fixed conduction delays
$\tau^0_{ij} \ge 0$ evolve by

$$
\frac{d\theta_i}{dt}(t) = \omega_0 + \frac{g}{N}\sum_{j=1}^N a_{ij}\,
  \sin\bigl(\theta_j(t-\tau^0_{ij}) - \theta_i(t)\bigr), \qquad 1 \le i \le N.
$$

The synchronized state $\theta_i(t) = \Omega t$ is linearly stable if every characteristic root
$\lambda$ (a zero of $\det M_\lambda$) other than the neutral root $\lambda = 0$ has
$\operatorname{Re}\lambda < 0$; a sufficient condition is $\cos(\Omega\tau^0_{ij}) > 0$ for all
connected pairs.

Here the network is main's `Network` `G` (natural frequency, gain, incoming sets for the
$a_{ij}$, and lags), $M_\lambda$ is main's `characteristicMatrix` at slope $\Omega$, and the
synchronized state is main's `inPhase N Ω 0`, a solution of the delay equation. The connected
pairs are the $j$ in `G.incoming i`. The hypotheses $N \ge 2$, no self-coupling and that
$\Omega t$ is a solution are kept because the page states them; the proof does not use them, and
the root bound holds at every slope $\Omega$.

Proved by a maximum-modulus argument on the characteristic matrix; the source uses a Lyapunov
functional.

Source: as stated on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/kuramoto-networks-with-plastic-conduction-delays/`
`global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md`, which credits
[S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white matter
network model with adaptive state-dependent delays* (Section Synchronized state and stability
with plastic delays, Eqs. (15)–(17) (the non-plastic case $\kappa = 0$))][park2020synchronization]
(not read; unverified). -/
theorem re_neg_of_det_characteristicMatrix_eq_zero (_hN : 2 ≤ N)
    (_hloop : ∀ i, i ∉ G.incoming i) {Ω : ℝ}
    (_hsync : IsSolution G.radius G.field (inPhase N Ω 0))
    (hcos : ∀ i, ∀ j ∈ G.incoming i, 0 < Real.cos (Ω * G.lag i j)) :
    ∀ z : ℂ, (G.characteristicMatrix Ω z).det = 0 → z ≠ 0 → z.re < 0 := by
  intro z hz hz0
  by_contra hre
  replace hre := not_lt.mp hre
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨i0, Finset.mem_univ _⟩
  have hvi : 0 < ‖v i‖ := (norm_pos_iff.2 hi0).trans_le (hi i0 (Finset.mem_univ _))
  set c : Fin N → ℝ := fun j => G.gain / N * Real.cos (Ω * G.lag i j) with hc
  have hcnn : ∀ j ∈ G.incoming i, 0 ≤ c j := fun j hj =>
    mul_nonneg (div_nonneg G.gain_pos.le (Nat.cast_nonneg N)) (hcos i j hj).le
  set W : ℝ := ∑ j ∈ G.incoming i, c j with hW
  have hWnn : 0 ≤ W := Finset.sum_nonneg hcnn
  have hrow : (z + W) * v i =
      ∑ j ∈ G.incoming i, (c j : ℂ) * Complex.exp (-(G.lag i j : ℝ) * z) * v j := by
    have h := congrFun hv i
    rw [characteristicMatrix, Matrix.sub_mulVec] at h
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter] at h
    rw [sub_eq_zero] at h
    rw [hW, Complex.ofReal_sum]
    convert h using 1
  have hbound : ‖z + W‖ * ‖v i‖ ≤ W * ‖v i‖ := by
    rw [← norm_mul, hrow]
    calc ‖∑ j ∈ G.incoming i, (c j : ℂ) * Complex.exp (-(G.lag i j : ℝ) * z) * v j‖
        ≤ ∑ j ∈ G.incoming i, ‖(c j : ℂ) * Complex.exp (-(G.lag i j : ℝ) * z) * v j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ G.incoming i, c j * ‖v i‖ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcnn j hj),
            Complex.norm_exp]
          have hexp : Real.exp ((-(G.lag i j : ℝ) * z : ℂ).re) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : (-(G.lag i j : ℝ) * z : ℂ).re = -(G.lag i j : ℝ) * z.re := by simp
            rw [this]
            nlinarith [(G.lag i j).coe_nonneg]
          calc c j * Real.exp ((-(G.lag i j : ℝ) * z : ℂ).re) * ‖v j‖
              ≤ c j * 1 * ‖v i‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (hcnn j hj))
                  (hi j (Finset.mem_univ _)) (norm_nonneg _) (by simpa using hcnn j hj)
            _ = c j * ‖v i‖ := by ring
      _ = W * ‖v i‖ := by rw [hW, Finset.sum_mul]
  have hle : ‖z + W‖ ≤ W := le_of_mul_le_mul_right hbound hvi
  have hre0 : z.re = 0 := by
    have h := Complex.re_le_norm (z + W)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    linarith
  have him0 : z.im = 0 := by
    have hsq : ‖z + W‖ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, hre0,
      zero_add, add_zero] at hsq
    nlinarith
  exact hz0 (Complex.ext hre0 him0)

end Domains.Biology.Neuroscience.DelayedKuramoto.Network
