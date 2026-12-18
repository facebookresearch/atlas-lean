/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Ground energies and finite-size limits of the critical periodic Ising chain

## i. Overview

For N = n + 1 ≥ 2, the original periodic N-qubit Hamiltonian is
H = −J(Σ_{j=0}^{N−2} X_jX_{j+1} + X_{N−1}X_0) − hΣ_j Z_j.
Both directed bonds of the two-site ring are included. At h = J ≥ 0 this
module proves its global ground energy and an attained physical odd-parity
sector minimum, then derives their finite-size limits. Odd N and J = 0 are included.

Write q = 0 for `odd = false` and q = 1 for `odd = true`, with momenta
p₀,k = (2k+1)π/N and p₁,k = 2πk/N for representatives 0 ≤ k < N.
The band energy is ε_q,k = 4J sin(p_q,k/2). An occupation σ has energy
E_q(σ) = Σ_{k:σ_k=true} ε_q,k − (1/2)Σ_k ε_q,k. At criticality its original-spin
physical projection is nonzero exactly when |σ| mod 2 = q. Thus the
antiperiodic empty configuration is physical; the periodic empty one is not.
Occupying the periodic zero mode restores odd physical parity at no energy cost.

With a = π/(2N), the two attained minima are E_NS = −2J/sin a and
E_R = −2J cos a/sin a. Positivity of H − E_NS I proves the global lower bound.
Their separation is 2J tan(π/(4N)). As N tends to infinity,
E_NS/N → −4J/π, N(E_NS + 4JN/π) → −πJ/6 and
N(E_R − E_NS) → πJ/2.

The theorems prove finite-lattice limits. The PR description records a conditional
comparison with the CFT cylinder coefficient; no conformal scaling limit is constructed.
The N = 1 term
in the asymptotic sequences is the occupation formula, not a claim about
the one-spin self-bond Hamiltonian.

## ii. Key results

* `critical_spin_ground_certificate`: an attaining nonzero spin eigenprojection
  and positivity of the Hamiltonian above the exact ground energy.
* `critical_periodic_spin_exact_eigenprojection`: the periodic minimum is
  attained by a nonzero projection in the physical odd-spin-parity sector.
* `critical_sector_separation`: the exact difference of these occupation energies.
* `critical_ground_energy_density_tendsto`: the bulk energy density.
* `critical_ground_energy_casimir_tendsto`: the ground-energy Casimir coefficient.
* `critical_sector_separation_tendsto`: the scaled physical-sector separation.

## iii. Structure

* A. Critical momentum sums and physical occupation parity.
* B. Critical bands and finite occupation energies.
* C. Original-spin ground-energy certificate.
* D. Physical periodic zero-mode minimum.
* E. Finite sector separation and asymptotic limits.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3.1, (66)–(74), pp. 17–19;
(78), p. 20)][mbeng2024quantumIsing]. The source uses even lengths and
positive J; the odd-length and J = 0 cases follow from the finite spin
occupation resolution used here.

[J. Cardy, *Conformal Field Theory and Statistical Mechanics*
(§5.1, (19), pp. 18–19)][cardy2008cftStatisticalMechanics]. The continuum
interpretation requires a conformal scaling limit and subtraction of the bulk energy.
-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace PhyslibExt.CondensedMatter.QuantumIsingCritical

/-! ## A. Critical momentum sums and physical occupation parity -/

variable {N : ℕ} [NeZero N]

/-- For a natural number $N$, the real number $\pi/(2N)$; for $N=0$ it is $0$, by the convention
$x/0=0$.

Source: derived here. -/
noncomputable def halfAngle (N : ℕ) : ℝ := Real.pi / (2 * N)

/-- For $N\ge1$, $\pi/(2N)>0$.

Source: derived here. -/
lemma halfAngle_pos : 0 < halfAngle N := by
  unfold halfAngle
  exact div_pos Real.pi_pos (mul_pos (by norm_num) (by exact_mod_cast NeZero.pos N))

/- For N ≥ 1, the critical half-step a = π/(2N) is strictly less than π. -/
private lemma halfAngle_lt_pi : halfAngle N < Real.pi := by
  unfold halfAngle
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mpr
  nlinarith [Real.pi_pos]

/-- For $N\ge1$, $\sin(\pi/(2N))>0$.

Source: derived here. -/
lemma sin_halfAngle_pos : 0 < Real.sin (halfAngle N) :=
  Real.sin_pos_of_pos_of_lt_pi halfAngle_pos halfAngle_lt_pi

/- For N ≥ 1, Σ_{k=0}^{N−1} sin(πk/N + π/(2N)) = 1/sin(π/(2N)).
This finite sine identity is derived using Mathlib's `Real.sin_mul_sum_sin`. -/
private lemma critical_sine_sum_antiperiodic :
    ∑ k ∈ Finset.range N, Real.sin (Real.pi / N * k + halfAngle N) =
      1 / Real.sin (halfAngle N) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := Real.sin_mul_sum_sin N (Real.pi / N) (halfAngle N)
  have ha : Real.pi / (N : ℝ) / 2 = halfAngle N := by unfold halfAngle; ring
  have hb : (N : ℝ) * (Real.pi / N) / 2 = Real.pi / 2 := by field_simp
  have hc : ((N : ℝ) - 1) * (Real.pi / N) / 2 + halfAngle N = Real.pi / 2 := by
    unfold halfAngle
    field_simp
    ring
  rw [ha, hb, hc, Real.sin_pi_div_two, one_mul] at h
  apply (eq_div_iff (ne_of_gt sin_halfAngle_pos)).mpr
  simpa [mul_comm] using h

/- For N ≥ 1, Σ_{k=0}^{N−1} sin(πk/N) = cos(π/(2N))/sin(π/(2N)).
The k = 0 term is included. The proof uses Mathlib's `Real.sin_mul_sum_sin`. -/
private lemma critical_sine_sum_periodic :
    ∑ k ∈ Finset.range N, Real.sin (Real.pi / N * k) =
      Real.cos (halfAngle N) / Real.sin (halfAngle N) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := Real.sin_mul_sum_sin N (Real.pi / N) 0
  have ha : Real.pi / (N : ℝ) / 2 = halfAngle N := by unfold halfAngle; ring
  have hb : (N : ℝ) * (Real.pi / N) / 2 = Real.pi / 2 := by field_simp
  have hc : ((N : ℝ) - 1) * (Real.pi / N) / 2 = Real.pi / 2 - halfAngle N := by
    unfold halfAngle
    field_simp
  simp only [add_zero] at h
  rw [ha, hb, hc, Real.sin_pi_div_two, one_mul, Real.sin_pi_div_two_sub] at h
  apply (eq_div_iff (ne_of_gt sin_halfAngle_pos)).mpr
  simpa [mul_comm] using h

open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov
  QuantumIsingOccupations QuantumIsingPhysicalParity QuantumIsingVacuumParity
  QuantumIsingPhysicalSelection

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. For $J\ge0$, let $w_{q,k}=2J(1-\cos
p_{q,k})+2iJ\sin p_{q,k}$. Then $\operatorname{Re} w_{q,k}\ge0$.

Source: derived here. -/
lemma bandVector_re_nonneg_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) (k : ZMod N) :
    0 ≤ (bandVector J J odd k).re := by
  have hr := Complex.re_le_norm (modePhase odd k)
  rw [modePhase_norm] at hr
  have hp := mul_nonneg hJ (sub_nonneg.mpr hr)
  simp only [bandVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
  nlinarith

/- For N ≥ 1 and h = J ≥ 0, neither momentum sector has a partner-fixed
label with negative real band vector, so its count m_q is zero. The partner
maps are κ₀(k)=−k−1 and κ₁(k)=−k for q=0,1. Zero energy is not counted. -/
private lemma negativeFixedCount_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) :
    negativeFixedCount (N := N) J J odd = 0 := by
  classical
  unfold negativeFixedCount
  have he : (Finset.univ.filter fun k : ZMod N =>
      partner odd k = k ∧ (bandVector J J odd k).re < 0) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k _ hk
    exact not_lt_of_ge (bandVector_re_nonneg_critical J hJ odd k) hk.2
  rw [he]
  rfl

/- For N ≥ 1 and h = J ≥ 0, the canonical vacuum sign δ_q=(−1)^m_q
is +1 in both momentum sectors. This sign alone does not imply that the
empty configuration satisfies the prescribed original-spin parity. -/
private lemma vacuumSign_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) :
    vacuumSign (N := N) J J odd = 1 := by
  rw [vacuumSign_eq_neg_one_pow, negativeFixedCount_critical J hJ]
  simp

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. Let $J\ge0$, $w_{q,k}=2J(1-\cos
p_{q,k})+2iJ\sin p_{q,k}$ and $\kappa_q(k)=-k-1$ for $q=0$ or $-k$ for $q=1$, modulo $N$. Define
$m_q=\#\{k:\kappa_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$. For an occupation $\sigma:\mathbb
Z/N\mathbb Z\to\{0,1\}$ put $|\sigma|=\sum_k\sigma(k)$. Then $(m_q+|\sigma|)\bmod2=q$ if and
only if $|\sigma|\bmod2=q$.

Source: derived here. -/
lemma physicalConfiguration_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool)
    (config : ZMod N → Bool) :
    physicalConfiguration J J odd config ↔
      occupationCount config % 2 = if odd then 1 else 0 := by
  unfold physicalConfiguration
  rw [negativeFixedCount_critical J hJ]
  simp

/-- For $N\ge1$, real $J,h$ and a sector $q\in\{0,1\}$, work on the complex $2^N$-dimensional space
of $N$ qubits. Let $X_j,Y_j,Z_j$ be the Pauli matrices on qubit $j$, with $Z_j=+1$ on
$\lvert0\rangle$, and put $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$. Put
$\theta_{0,k}=(2k+1)\pi/N$, $\theta_{1,k}=2\pi k/N$ and $\tilde
c_k=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta_{q,k}}c_j$. Let $\bar k=-k-1$ for $q=0$ and $\bar k=-k$
for $q=1$, modulo $N$. Define $w_k=2(h-J\cos\theta_{q,k})+2iJ\sin\theta_{q,k}$, $u_k=\cos(\arg
w_k/2)$, $v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_k\tilde c_k-iv_k\tilde c_{\bar k}^{\dagger}$,
where $\arg0=0$ and $\arg w=\pi$ for negative real $w$. Put $n_k=\gamma_k^{\dagger}\gamma_k$ and
$P_q=\frac12(I+(-1)^q\prod_{j=0}^{N-1}Z_j)$. At $h=J\ge0$ and $q=0$, the matrix
$P_0\prod_{k=0}^{N-1}(I-n_k)$ is nonzero.

Source: derived here. -/
lemma critical_even_vacuum_nonzero (J : ℝ) (hJ : 0 ≤ J) :
    physicalStateProjector (N := N) J J false (fun _ => false) ≠ 0 := by
  apply (physicalStateProjector_ne_zero_iff J J false (fun _ => false)).mpr
  rw [physicalConfiguration_critical J hJ]
  simp [occupationCount]

/- For N ≥ 1 and h = J ≥ 0, the periodic empty projection
Q₁(∅)=P₁E₁(∅) vanishes on the original N-qubit space, because
P₁=(I−∏_j Z_j)/2 requires an odd occupation count at criticality. -/
private lemma critical_odd_vacuum_zero (J : ℝ) (hJ : 0 ≤ J) :
    physicalStateProjector (N := N) J J true (fun _ => false) = 0 := by
  classical
  have hc : ¬ physicalConfiguration (N := N) J J true (fun _ => false) := by
    rw [physicalConfiguration_critical J hJ]
    simp [occupationCount]
  simp [physicalStateProjector_eq_ite, hc]

/- For N ≥ 1 and arbitrary real J,h, every canonical occupation energy
E_q(σ)=Σ_{k:σ_k=true}ε_q,k−(1/2)Σ_kε_q,k is at least E_q(∅).
The band energies ε_q,k are nonnegative norms. No physical-parity selection
is required for this scalar inequality. -/
private lemma occupationEnergy_lower_bound (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    occupationEnergy (N := N) J h odd (fun _ => false) ≤ occupationEnergy J h odd config := by
  have hs : 0 ≤ ∑ k : ZMod N, if config k then bandEnergy J h odd k else 0 := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact bandEnergy_nonneg J h odd k
    · exact le_rfl
  simp only [occupationEnergy, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero, zero_sub]
  linarith

/- For N=n+1≥2 and h=J≥0, a nonzero Hermitian idempotent Q on the
original N-qubit space satisfies H Q = E₀(∅) Q. This is attainment of the
even empty occupation energy; its global lower bound is proved separately. -/
private lemma critical_even_spin_eigenprojection (n : ℕ) (hn : 1 ≤ n) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ Q : Operator (n + 1), Q ≠ 0 ∧ Q * Q = Q ∧ Q.IsHermitian ∧
      spinHamiltonian n J J * Q =
        (occupationEnergy (N := n + 1) J J false (fun _ => false) : ℂ) • Q := by
  refine ⟨physicalStateProjector J J false (fun _ => false),
    critical_even_vacuum_nonzero J hJ,
    physicalStateProjector_idempotent J J false (fun _ => false),
    physicalStateProjector_hermitian J J false (fun _ => false), ?_⟩
  exact spinHamiltonian_physicalStateProjector n hn J J false (fun _ => false)

/-! ## B. Critical bands and finite occupation energies -/

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. The real number $p_{q,k}/2$: $\pi
k/N+\pi/(2N)$ in the antiperiodic sector $q=0$, and $\pi k/N$ in the periodic sector $q=1$.

Source: derived here. -/
noncomputable def halfMomentum (odd : Bool) (k : ZMod N) : ℝ :=
  Real.pi / N * k.val + if odd then 0 else halfAngle N

/- For N ≥ 1, every fundamental half-momentum p_q,k/2 is nonnegative,
for both q=0 (antiperiodic) and q=1 (periodic) and all labels k:ZMod N. -/
private lemma halfMomentum_nonneg (odd : Bool) (k : ZMod N) : 0 ≤ halfMomentum odd k := by
  cases odd
  · dsimp [halfMomentum]
    exact add_nonneg (by positivity) (le_of_lt halfAngle_pos)
  · dsimp [halfMomentum]
    positivity

/- For N ≥ 1, every fundamental half-momentum p_q,k/2 is at most π,
for both q=0 (antiperiodic) and q=1 (periodic) and all labels k:ZMod N. -/
private lemma halfMomentum_le_pi (odd : Bool) (k : ZMod N) : halfMomentum odd k ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hN
  have he : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hN.ne'
  cases odd
  · dsimp [halfMomentum]
    have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_iff.mpr k.val_lt
    have ha : halfAngle N = Real.pi / (N : ℝ) / 2 := by unfold halfAngle; ring
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left hk hs.le]
  · dsimp [halfMomentum]
    have hk : (k.val : ℝ) ≤ N := by exact_mod_cast k.val_le
    nlinarith [mul_le_mul_of_nonneg_left hk hs.le]

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. Let $t_0=e^{i\pi/N}$, $t_1=1$ and
$\lambda_{q,k}=t_q e^{2\pi i k/N}$. Then $\lambda_{q,k}=e^{ip_{q,k}}$.

Source: derived here. -/
lemma modePhase_eq_exp (odd : Bool) (k : ZMod N) :
    modePhase odd k = Complex.exp ((2 * halfMomentum odd k : ℝ) * Complex.I) := by
  let δ : ℝ := if odd then 0 else Real.pi / N
  have hδ : (boundaryTwist N odd : ℂ) = Complex.exp ((δ : ℂ) * Complex.I) := by
    cases odd <;> simp [δ, boundaryTwist, Circle.coe_exp]
  rw [modePhase, hδ, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_add]
  congr 1
  cases odd
  · dsimp [δ, halfMomentum, halfAngle]
    push_cast
    ring
  · dsimp [δ, halfMomentum]
    push_cast
    ring

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. Let $\lambda_{0,k}=e^{i\pi/N}e^{2\pi i
k/N}$ and $\lambda_{1,k}=e^{2\pi i k/N}$. Then $\operatorname{Re}\lambda_{q,k}=\cos p_{q,k}$.

Source: derived here. -/
lemma modePhase_re (odd : Bool) (k : ZMod N) :
    (modePhase odd k).re = Real.cos (2 * halfMomentum odd k) := by
  rw [modePhase_eq_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. Let $\lambda_{0,k}=e^{i\pi/N}e^{2\pi i
k/N}$ and $\lambda_{1,k}=e^{2\pi i k/N}$. Then $\operatorname{Im}\lambda_{q,k}=\sin p_{q,k}$.

Source: derived here. -/
lemma modePhase_im (odd : Bool) (k : ZMod N) :
    (modePhase odd k).im = Real.sin (2 * halfMomentum odd k) := by
  rw [modePhase_eq_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. For $J\ge0$, let
$\epsilon_{q,k}=|2J(1-\cos p_{q,k})+2iJ\sin p_{q,k}|$. Then $\epsilon_{q,k}=4J\sin(p_{q,k}/2)$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55), p. 15; §3.1.1, (81), p. 21)][mbeng2024quantumIsing], for the band energy and its
critical form; the half-angle identity is derived here. -/
lemma bandEnergy_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) (k : ZMod N) :
    bandEnergy J J odd k = 4 * J * Real.sin (halfMomentum odd k) := by
  have ht : (1 - Real.cos (2 * halfMomentum odd k)) ^ 2 +
      Real.sin (2 * halfMomentum odd k) ^ 2 = 4 * Real.sin (halfMomentum odd k) ^ 2 := by
    calc
      _ = (Real.cos (2 * halfMomentum odd k) ^ 2 +
          Real.sin (2 * halfMomentum odd k) ^ 2) + 1 -
          2 * Real.cos (2 * halfMomentum odd k) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, Real.cos_two_mul_eq_one_sub]; ring
  have he : bandEnergy J J odd k ^ 2 = (4 * J * Real.sin (halfMomentum odd k)) ^ 2 := by
    rw [bandEnergy_sq, modePhase_re, modePhase_im]
    calc
      _ = 4 * J ^ 2 * ((1 - Real.cos (2 * halfMomentum odd k)) ^ 2 +
          Real.sin (2 * halfMomentum odd k) ^ 2) := by ring
      _ = _ := by rw [ht]; ring
  have hp : 0 ≤ 4 * J * Real.sin (halfMomentum odd k) := by
    apply mul_nonneg (by positivity)
    exact Real.sin_nonneg_of_nonneg_of_le_pi (halfMomentum_nonneg odd k)
      (halfMomentum_le_pi odd k)
  nlinarith [bandEnergy_nonneg J J odd k]

/-- For $N \ge 1$, a sector $q \in \{0,1\}$ and a residue $k$ modulo $N$ represented by $0 \le k <
N$, put $p_{0,k}=(2k+1)\pi/N$ and $p_{1,k}=2\pi k/N$. With $a=\pi/(2N)$,
$\sum_{k=0}^{N-1}\sin(p_{q,k}/2)$ is $1/\sin a$ for $q=0$ and $\cos a/\sin a$ for $q=1$.

Source: derived here. -/
lemma halfMomentum_sine_sum (odd : Bool) :
    ∑ k : ZMod N, Real.sin (halfMomentum odd k) =
      (if odd then Real.cos (halfAngle N) else 1) / Real.sin (halfAngle N) := by
  have he : (∑ k : ZMod N, Real.sin (halfMomentum odd k)) =
      ∑ k ∈ Finset.range N, Real.sin (Real.pi / N * k + if odd then 0 else halfAngle N) := by
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_range.mpr k.val_lt
    · intro k _ l _ h
      exact ZMod.val_injective N h
    · intro k hk
      refine ⟨(k : ZMod N), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro k _
      rfl
  rw [he]
  cases odd
  · simpa using (critical_sine_sum_antiperiodic (N := N))
  · simpa using (critical_sine_sum_periodic (N := N))

/- For N ≥ 1 and h=J≥0, Σ_k ε_q,k is 4J/sin a for odd=false
and 4J cos a/sin a for odd=true, where a=π/(2N). All N labels are summed,
including the periodic zero mode. This is the derived finite band sum. -/
private lemma bandEnergy_sum_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) :
    ∑ k : ZMod N, bandEnergy J J odd k =
      4 * J * (if odd then Real.cos (halfAngle N) else 1) / Real.sin (halfAngle N) := by
  simp_rw [bandEnergy_critical J hJ]
  rw [← Finset.mul_sum, halfMomentum_sine_sum]
  ring

/-- For $N \ge 1$ and $J \ge 0$, put $\lambda_{0,k}=e^{i(2k+1)\pi/N}$, $\lambda_{1,k}=e^{2\pi i
k/N}$ and $\epsilon_{q,k}=2J\lvert 1-\lambda_{q,k}\rvert$ for $q\in\{0,1\}$ and
$k=0,\ldots,N-1$. Put $E_q(\varnothing)=-\frac12\sum_{k=0}^{N-1}\epsilon_{q,k}$ and
$a=\pi/(2N)$. Then $E_0(\varnothing)=-2J/\sin a$ and $E_1(\varnothing)=-2J\cos a/\sin a$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (67) and (73), pp. 17–18)][mbeng2024quantumIsing], for the sector energies as sums at
even $N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
lemma emptyEnergy_critical (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) :
    occupationEnergy (N := N) J J odd (fun _ => false) =
      -(2 * J * (if odd then Real.cos (halfAngle N) else 1) / Real.sin (halfAngle N)) := by
  simp only [occupationEnergy, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero, zero_sub]
  rw [bandEnergy_sum_critical J hJ]
  ring

/-- Let $N=n+1\ge 2$, $J\ge 0$ and $a=\pi/(2N)$. On the $2^N$-dimensional complex space of $N$
qubits, let $X_j,Z_j$ be the Pauli matrices on qubit $j$ and
$H=-J\bigl(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\bigr)-J\sum_{j=0}^{N-1}Z_j$. For $N=2$ the
closing bond is also counted, so both $X_0X_1$ and $X_1X_0$ occur. There is a nonzero complex
$2^N\times2^N$ matrix $Q$ such that $Q^2=Q$, $Q^*=Q$ and $HQ=-\frac{2J}{\sin a}Q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (66)–(67), p. 17)][mbeng2024quantumIsing], for the energy as a sum over momenta at even
$N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
lemma critical_even_spin_exact_eigenprojection (n : ℕ) (hn : 1 ≤ n) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ Q : Operator (n + 1), Q ≠ 0 ∧ Q * Q = Q ∧ Q.IsHermitian ∧
      spinHamiltonian n J J * Q =
        ((-(2 * J / Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) • Q := by
  obtain ⟨Q, hQ, hI, hH, he⟩ := critical_even_spin_eigenprojection n hn J hJ
  refine ⟨Q, hQ, hI, hH, ?_⟩
  rw [emptyEnergy_critical J hJ false] at he
  simpa using he

/- For N ≥ 1 and h=J≥0, the antiperiodic empty energy E₀(∅)
is at most the empty energy in either momentum sector. The periodic empty
configuration need not be physically selected for this scalar comparison. -/
private lemma critical_empty_energy_order (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) :
    occupationEnergy (N := N) J J false (fun _ => false) ≤
      occupationEnergy (N := N) J J odd (fun _ => false) := by
  rw [emptyEnergy_critical J hJ false, emptyEnergy_critical J hJ odd]
  cases odd
  · exact le_rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [← neg_div, ← neg_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt sin_halfAngle_pos)
    have hp : (0 : ℝ) ≤ 2 * J := mul_nonneg (by norm_num) hJ
    simpa only [mul_one] using
      neg_le_neg (mul_le_mul_of_nonneg_left (Real.cos_le_one (halfAngle N)) hp)

/- For N ≥ 1, h=J≥0 and any σ:ZMod N→Bool in either momentum sector,
−2J/sin(π/(2N)) ≤ E_q(σ). The inequality holds whether or not σ satisfies
physical parity, and follows from the finite band energies. -/
private lemma critical_occupation_lower_bound (J : ℝ) (hJ : 0 ≤ J) (odd : Bool)
    (config : ZMod N → Bool) :
    -(2 * J / Real.sin (halfAngle N)) ≤ occupationEnergy J J odd config := by
  calc
    _ = occupationEnergy (N := N) J J false (fun _ => false) := by
      rw [emptyEnergy_critical J hJ false]
      simp
    _ ≤ occupationEnergy (N := N) J J odd (fun _ => false) :=
      critical_empty_energy_order J hJ odd
    _ ≤ _ := occupationEnergy_lower_bound J J odd config

/-! ## C. Original-spin ground-energy certificate -/

/- For N ≥ 1, arbitrary real J,h and σ:ZMod N→Bool, the original-spin
projection Q_q(σ)=P_qE_q(σ) is positive semidefinite, including when it is zero.
Here q=0,1 for odd=false,true, P_q=(I+(−1)^q∏_j Z_j)/2 and E_q(σ)
is the canonical occupation projection. This follows from Hermitian idempotence. -/
private lemma physicalStateProjector_posSemidef (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    (physicalStateProjector J h odd config).PosSemidef := by
  have hQ := Matrix.posSemidef_conjTranspose_mul_self
    (physicalStateProjector J h odd config)
  rw [physicalStateProjector_hermitian, physicalStateProjector_idempotent] at hQ
  exact hQ

/-- For $N\ge1$, real $J,h$ and a sector $q\in\{0,1\}$, work on the complex $2^N$-dimensional space
of $N$ qubits. Let $X_j,Y_j,Z_j$ be the Pauli matrices on qubit $j$, with $Z_j=+1$ on
$\lvert0\rangle$, and put $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$. Put
$\theta_{0,k}=(2k+1)\pi/N$, $\theta_{1,k}=2\pi k/N$ and $\tilde
c_k=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta_{q,k}}c_j$. Let $\bar k=-k-1$ for $q=0$ and $\bar k=-k$
for $q=1$, modulo $N$. Define $w_k=2(h-J\cos\theta_{q,k})+2iJ\sin\theta_{q,k}$, $u_k=\cos(\arg
w_k/2)$, $v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_k\tilde c_k-iv_k\tilde c_{\bar k}^{\dagger}$,
where $\arg0=0$ and $\arg w=\pi$ for negative real $w$. Put $n_k=\gamma_k^{\dagger}\gamma_k$ and
$P_q=\frac12(I+(-1)^q\prod_{j=0}^{N-1}Z_j)$. For an occupation $\sigma:\mathbb Z/N\mathbb
Z\to\{0,1\}$ let $E_q(\sigma)=\prod_{k=0}^{N-1}\bigl(\sigma(k)n_k+(1-\sigma(k))(I-n_k)\bigr)$
and $Q_q(\sigma)=P_qE_q(\sigma)$. Then $P_qQ_q(\sigma)=Q_q(\sigma)$.

Source: derived here. -/
lemma parityProjector_physicalStateProjector (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    parityProjector N odd * physicalStateProjector J h odd config =
      physicalStateProjector J h odd config := by
  rw [physicalStateProjector, ← Matrix.mul_assoc, parity_projector_square]

/- For N=n+1≥2 and arbitrary real J,h,e, the original-spin matrix
H−eI equals Σ_q Σ_σ (E_q(σ)−e) Q_q(σ), with both physical parity sectors
and all Boolean occupation configurations included. Nonphysical configurations
contribute zero projections. This shifted finite resolution is derived here. -/
private lemma spinHamiltonian_shifted_physical_resolution (n : ℕ) (hn : 1 ≤ n)
    (J h e : ℝ) :
    spinHamiltonian n J h - (e : ℂ) • (1 : Operator (n + 1)) =
      (∑ config : ZMod (n + 1) → Bool,
        ((occupationEnergy J h false config - e : ℝ) : ℂ) •
          physicalStateProjector J h false config) +
      (∑ config : ZMod (n + 1) → Bool,
        ((occupationEnergy J h true config - e : ℝ) : ℂ) •
          physicalStateProjector J h true config) := by
  classical
  rw [spinHamiltonian_physical_resolution n hn]
  simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, physicalStateProjector_sum]
  have he : (e : ℂ) • (1 : Operator (n + 1)) =
      (e : ℂ) • parityProjector (n + 1) false +
        (e : ℂ) • parityProjector (n + 1) true := by
    rw [← smul_add, parity_projectors_add]
  rw [he]
  abel

/-- Let $N=n+1\ge 2$, $J\ge 0$ and $a=\pi/(2N)$. On the $2^N$-dimensional complex space of $N$
qubits, let $X_j,Z_j$ be the Pauli matrices on qubit $j$ and
$H=-J\bigl(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\bigr)-J\sum_{j=0}^{N-1}Z_j$. For $N=2$ the
closing bond is also counted, so both $X_0X_1$ and $X_1X_0$ occur. Then $H+\frac{2J}{\sin a}I$
is positive semidefinite.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (66)–(67), p. 17)][mbeng2024quantumIsing], for the energy as a sum over momenta at even
$N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
theorem critical_spin_ground_posSemidef (n : ℕ) (hn : 1 ≤ n) (J : ℝ) (hJ : 0 ≤ J) :
    (spinHamiltonian n J J -
      ((-(2 * J / Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) •
        (1 : Operator (n + 1))).PosSemidef := by
  classical
  let e : ℝ := -(2 * J / Real.sin (halfAngle (n + 1)))
  rw [spinHamiltonian_shifted_physical_resolution n hn J J]
  have hs (odd : Bool) :
      (∑ config : ZMod (n + 1) → Bool,
        ((occupationEnergy J J odd config - e : ℝ) : ℂ) •
          physicalStateProjector J J odd config).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro config _
    have hc : ((occupationEnergy J J odd config - e : ℝ) : ℂ) •
        physicalStateProjector J J odd config =
          (occupationEnergy J J odd config - e) •
            physicalStateProjector J J odd config :=
      IsScalarTower.algebraMap_smul ℂ (occupationEnergy J J odd config - e)
        (physicalStateProjector J J odd config)
    rw [hc]
    apply (physicalStateProjector_posSemidef J J odd config).smul
    exact sub_nonneg.mpr (critical_occupation_lower_bound J hJ odd config)
  exact (hs false).add (hs true)

/-- **Ground energy of the critical periodic Ising chain.** Let $N=n+1\ge 2$, $J\ge 0$ and
$a=\pi/(2N)$. On the $2^N$-dimensional complex space of $N$ qubits, let $X_j,Z_j$ be the Pauli
matrices on qubit $j$ and
$H=-J\bigl(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\bigr)-J\sum_{j=0}^{N-1}Z_j$. For $N=2$ the
closing bond is also counted, so both $X_0X_1$ and $X_1X_0$ occur. There is a nonzero complex
$2^N\times2^N$ matrix $Q$ with $Q^2=Q$, $Q^*=Q$ and $HQ=-\frac{2J}{\sin a}Q$, and
$H+\frac{2J}{\sin a}I$ is positive semidefinite.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (66)–(67), p. 17)][mbeng2024quantumIsing], for the energy as a sum over momenta at even
$N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
theorem critical_spin_ground_certificate (n : ℕ) (hn : 1 ≤ n) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ Q : Operator (n + 1), Q ≠ 0 ∧ Q * Q = Q ∧ Q.IsHermitian ∧
      spinHamiltonian n J J * Q =
        ((-(2 * J / Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) • Q ∧
      (spinHamiltonian n J J -
        ((-(2 * J / Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) •
          (1 : Operator (n + 1))).PosSemidef := by
  obtain ⟨Q, hQ, hI, hH, he⟩ := critical_even_spin_exact_eigenprojection n hn J hJ
  exact ⟨Q, hQ, hI, hH, he, critical_spin_ground_posSemidef n hn J hJ⟩

/-! ## D. Physical periodic zero-mode minimum -/

/-- For $N\ge1$, the occupation of residues modulo $N$ that occupies $k=0$ and no other residue.

Source: derived here. -/
def periodicZeroOccupation : ZMod N → Bool := fun k => decide (k = 0)

/- For N ≥ 1, the configuration occupying only the periodic label k=0
has exactly one occupied label, including for N=1. -/
private lemma periodicZeroOccupation_count :
    occupationCount (periodicZeroOccupation (N := N)) = 1 := by
  classical
  simp [occupationCount, periodicZeroOccupation]

/- For N ≥ 1 and h=J≥0, the periodic label k=0 has band energy zero.
This follows from ε₁,0=4J sin 0. -/
private lemma critical_periodic_zero_band (J : ℝ) (hJ : 0 ≤ J) :
    bandEnergy (N := N) J J true 0 = 0 := by
  rw [bandEnergy_critical J hJ]
  simp [halfMomentum]

/- For N ≥ 1 and h=J≥0, occupying only the periodic zero-momentum label
is a physical odd-spin-parity configuration: its occupation count is one
and the negative fixed-mode count is zero. -/
private lemma periodicZeroOccupation_physical (J : ℝ) (hJ : 0 ≤ J) :
    physicalConfiguration J J true (periodicZeroOccupation (N := N)) := by
  rw [physicalConfiguration_critical J hJ]
  simp [periodicZeroOccupation_count]

/-- For $N \ge 1$ and $J \ge 0$, put $\lambda_{0,k}=e^{i(2k+1)\pi/N}$, $\lambda_{1,k}=e^{2\pi i
k/N}$ and $\epsilon_{q,k}=2J\lvert 1-\lambda_{q,k}\rvert$ for $q\in\{0,1\}$ and
$k=0,\ldots,N-1$. Let $E_{\mathrm R}(N)=\epsilon_{1,0}-\frac12\sum_{k=0}^{N-1}\epsilon_{1,k}$,
the energy of the periodic occupation of mode $0$ alone. With $a=\pi/(2N)$, $E_{\mathrm
R}(N)=-2J\cos a/\sin a$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (71)–(73), p. 18)][mbeng2024quantumIsing], for the periodic energy as a sum over momenta
at even $N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
lemma periodicZeroOccupation_energy (J : ℝ) (hJ : 0 ≤ J) :
    occupationEnergy J J true (periodicZeroOccupation (N := N)) =
      -(2 * J * Real.cos (halfAngle N) / Real.sin (halfAngle N)) := by
  have he : occupationEnergy J J true (periodicZeroOccupation (N := N)) =
      occupationEnergy (N := N) J J true (fun _ => false) := by
    simp [occupationEnergy, periodicZeroOccupation, critical_periodic_zero_band J hJ]
  rw [he, emptyEnergy_critical J hJ true]
  simp only [↓reduceIte]

/- For N ≥ 1, h=J≥0 and any periodic σ:ZMod N→Bool, its canonical
energy is at least −2J cos a/sin a, where a=π/(2N). The bound holds
even without physical selection and is attained by the physical zero-mode occupation. -/
private lemma critical_periodic_occupation_lower_bound (J : ℝ) (hJ : 0 ≤ J)
    (config : ZMod N → Bool) :
    -(2 * J * Real.cos (halfAngle N) / Real.sin (halfAngle N)) ≤
      occupationEnergy J J true config := by
  have he := occupationEnergy_lower_bound J J true config
  rw [emptyEnergy_critical J hJ true] at he
  simpa only [↓reduceIte, neg_mul, neg_div] using he

/-- Let $N=n+1\ge 2$, $J\ge 0$ and $a=\pi/(2N)$. On the $2^N$-dimensional complex space of $N$
qubits, let $X_j,Z_j$ be the Pauli matrices on qubit $j$ and
$H=-J\bigl(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\bigr)-J\sum_{j=0}^{N-1}Z_j$. For $N=2$ the
closing bond is also counted, so both $X_0X_1$ and $X_1X_0$ occur. Put
$P_1=\frac12(I-\prod_{j=0}^{N-1}Z_j)$. There is a nonzero complex $2^N\times2^N$ matrix $Q$ with
$Q^2=Q$, $Q^*=Q$, $P_1Q=Q$ and $HQ=-\frac{2J\cos a}{\sin a}Q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (71)–(73), p. 18)][mbeng2024quantumIsing], for the periodic energy as a sum over momenta
at even $N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
theorem critical_periodic_spin_exact_eigenprojection (n : ℕ) (hn : 1 ≤ n)
    (J : ℝ) (hJ : 0 ≤ J) :
    ∃ Q : Operator (n + 1), Q ≠ 0 ∧ Q * Q = Q ∧ Q.IsHermitian ∧
      parityProjector (n + 1) true * Q = Q ∧
      spinHamiltonian n J J * Q =
        ((-(2 * J * Real.cos (halfAngle (n + 1)) /
          Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) • Q := by
  let config : ZMod (n + 1) → Bool := periodicZeroOccupation
  refine ⟨physicalStateProjector J J true config,
    (physicalStateProjector_ne_zero_iff J J true config).mpr
      (periodicZeroOccupation_physical J hJ),
    physicalStateProjector_idempotent J J true config,
    physicalStateProjector_hermitian J J true config,
    parityProjector_physicalStateProjector J J true config, ?_⟩
  have he := spinHamiltonian_physicalStateProjector n hn J J true config
  rw [show occupationEnergy J J true config =
    -(2 * J * Real.cos (halfAngle (n + 1)) / Real.sin (halfAngle (n + 1))) from
      periodicZeroOccupation_energy J hJ] at he
  exact he

/-! ## E. Finite sector separation and asymptotic limits -/

open Filter Set
open scoped Topology

private lemma tendsto_cosine_quadratic_remainder :
    Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hd : Tendsto (fun x : ℝ => Real.sin x / (2 * x))
      (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    simpa only [div_div, mul_comm] using
      Real.tendsto_sin_div_nhdsNE_zero.div_const (2 : ℝ)
  refine HasDerivAt.lhopital_zero_nhdsNE ?_ ?_ ?_ ?_ ?_ hd
  · exact Eventually.of_forall fun x => by
      simpa [Pi.sub_def] using
        (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
  · exact Eventually.of_forall fun x => by
      simpa [Pi.pow_def] using (hasDerivAt_id x).pow 2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) hx
  · simpa [Pi.sub_def] using
      (((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub
        Real.continuous_cos).tendsto 0).mono_left nhdsWithin_le_nhds
  · simpa [Pi.pow_def] using
      ((continuous_id.pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma tendsto_sine_cubic_remainder :
    Tendsto (fun x : ℝ => (x - Real.sin x) / x ^ 3)
      (𝓝[≠] 0) (𝓝 (1 / 6 : ℝ)) := by
  have hd : Tendsto (fun x : ℝ => (1 - Real.cos x) / (3 * x ^ 2))
      (𝓝[≠] 0) (𝓝 (1 / 6 : ℝ)) := by
    have h := tendsto_cosine_quadratic_remainder.div_const (3 : ℝ)
    norm_num at h
    simpa only [div_div, mul_comm] using h
  refine HasDerivAt.lhopital_zero_nhdsNE ?_ ?_ ?_ ?_ ?_ hd
  · exact Eventually.of_forall fun x =>
      (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
  · exact Eventually.of_forall fun x => by
      simpa [Pi.pow_def] using (hasDerivAt_id x).pow 3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  · simpa [Pi.sub_def] using ((continuous_id.sub Real.continuous_sin).tendsto 0).mono_left
      nhdsWithin_le_nhds
  · simpa [Pi.pow_def] using
      ((continuous_id.pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma halfAngle_tendsto_zero :
    Tendsto (fun n : ℕ => halfAngle (n + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.pi / 2) / (n + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2))
  simpa only [halfAngle, div_div] using h

private lemma halfAngle_tendsto_punctured_zero :
    Tendsto (fun n : ℕ => halfAngle (n + 1)) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨halfAngle_tendsto_zero, ?_⟩
  exact Eventually.of_forall fun _ => ne_of_gt halfAngle_pos

/-- For $N \ge 1$ and $J \ge 0$, put $\lambda_{0,k}=e^{i(2k+1)\pi/N}$, $\lambda_{1,k}=e^{2\pi i
k/N}$ and $\epsilon_{q,k}=2J\lvert 1-\lambda_{q,k}\rvert$ for $q\in\{0,1\}$ and
$k=0,\ldots,N-1$. Let $E_{\mathrm{NS}}(N)=-\frac12\sum_{k=0}^{N-1}\epsilon_{0,k}$, the empty
antiperiodic occupation energy. Let $E_{\mathrm
R}(N)=\epsilon_{1,0}-\frac12\sum_{k=0}^{N-1}\epsilon_{1,k}$, the energy of the periodic
occupation of mode $0$ alone. Then $E_{\mathrm R}(N)-E_{\mathrm{NS}}(N)=2J\tan(\pi/(4N))$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3.1, (67) and (73), pp. 17–18)][mbeng2024quantumIsing], for the sector energies as sums at
even $N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here. -/
theorem critical_sector_separation (J : ℝ) (hJ : 0 ≤ J) :
    occupationEnergy J J true (periodicZeroOccupation (N := N)) -
      occupationEnergy (N := N) J J false (fun _ => false) =
        2 * J * Real.tan (halfAngle N / 2) := by
  have hh : 2 * (halfAngle N / 2) = halfAngle N := by ring
  have hc : Real.cos (halfAngle N) = 1 - 2 * Real.sin (halfAngle N / 2) ^ 2 := by
    simpa only [hh] using Real.cos_two_mul_eq_one_sub (halfAngle N / 2)
  have hs : Real.sin (halfAngle N) =
      2 * Real.sin (halfAngle N / 2) * Real.cos (halfAngle N / 2) := by
    simpa only [hh] using Real.sin_two_mul (halfAngle N / 2)
  have hp : 2 * Real.sin (halfAngle N / 2) * Real.cos (halfAngle N / 2) ≠ 0 := by
    rw [← hs]
    exact ne_of_gt sin_halfAngle_pos
  have hc0 := (mul_ne_zero_iff.mp hp).2
  have hs0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2
  rw [periodicZeroOccupation_energy J hJ, emptyEnergy_critical J hJ false]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Real.tan_eq_sin_div_cos, hc, hs]
  field_simp [hc0, hs0]
  ring

/-- For $N \ge 1$ and $J \ge 0$, put $\lambda_{0,k}=e^{i(2k+1)\pi/N}$, $\lambda_{1,k}=e^{2\pi i
k/N}$ and $\epsilon_{q,k}=2J\lvert 1-\lambda_{q,k}\rvert$ for $q\in\{0,1\}$ and
$k=0,\ldots,N-1$. Let $E_{\mathrm{NS}}(N)=-\frac12\sum_{k=0}^{N-1}\epsilon_{0,k}$, the empty
antiperiodic occupation energy. For each fixed $J\ge0$, $E_{\mathrm{NS}}(N)/N\to-4J/\pi$ as
$N\to\infty$.

Source: derived here, from the antiperiodic energy as a sum in [G. B. Mbeng, A. Russomanno and
G. E. Santoro, *The quantum Ising chain for beginners* (§3.1, (67), p.
17)][mbeng2024quantumIsing]. -/
theorem critical_ground_energy_density_tendsto (J : ℝ) (hJ : 0 ≤ J) :
    Tendsto (fun n : ℕ =>
      occupationEnergy (N := n + 1) J J false (fun _ => false) / (n + 1 : ℕ))
      atTop (𝓝 (-4 * J / Real.pi)) := by
  have hs := Real.tendsto_sin_div_nhdsNE_zero.comp halfAngle_tendsto_punctured_zero
  have h := (tendsto_const_nhds (x := -4 * J / Real.pi)).div hs (by norm_num)
  have hi (n : ℕ) :
      occupationEnergy (N := n + 1) J J false (fun _ => false) / (n + 1 : ℕ) =
        (-4 * J / Real.pi) /
          (Real.sin (halfAngle (n + 1)) / halfAngle (n + 1)) := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs0 := ne_of_gt (sin_halfAngle_pos (N := n + 1))
    rw [emptyEnergy_critical J hJ false]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    unfold halfAngle at hs0 ⊢
    field_simp [hn, Real.pi_ne_zero, hs0]
    ring
  simpa only [div_one] using h.congr' (Eventually.of_forall fun n => (hi n).symm)

/-- For $N \ge 1$ and $J \ge 0$, put $\lambda_{0,k}=e^{i(2k+1)\pi/N}$, $\lambda_{1,k}=e^{2\pi i
k/N}$ and $\epsilon_{q,k}=2J\lvert 1-\lambda_{q,k}\rvert$ for $q\in\{0,1\}$ and
$k=0,\ldots,N-1$. Let $E_{\mathrm{NS}}(N)=-\frac12\sum_{k=0}^{N-1}\epsilon_{0,k}$, the empty
antiperiodic occupation energy. For each fixed $J\ge0$, $N(E_{\mathrm{NS}}(N)+4JN/\pi)\to-\pi
J/6$ as $N\to\infty$.

Source: derived here, from the antiperiodic ground energy as a sum in [G. B. Mbeng, A.
Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1, (67), p.
17)][mbeng2024quantumIsing]. -/
theorem critical_ground_energy_casimir_tendsto (J : ℝ) (hJ : 0 ≤ J) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (occupationEnergy (N := n + 1) J J false (fun _ => false) -
        ((n + 1 : ℕ) : ℝ) * (-4 * J / Real.pi)))
      atTop (𝓝 (-Real.pi * J / 6)) := by
  have hs := Real.tendsto_sin_div_nhdsNE_zero.comp halfAngle_tendsto_punctured_zero
  have hr := tendsto_sine_cubic_remainder.comp halfAngle_tendsto_punctured_zero
  have h := ((tendsto_const_nhds (x := -Real.pi * J)).mul hr).div hs (by norm_num)
  have hi (n : ℕ) : ((n + 1 : ℕ) : ℝ) *
      (occupationEnergy (N := n + 1) J J false (fun _ => false) -
        ((n + 1 : ℕ) : ℝ) * (-4 * J / Real.pi)) =
      (-Real.pi * J) *
        ((halfAngle (n + 1) - Real.sin (halfAngle (n + 1))) /
          halfAngle (n + 1) ^ 3) /
        (Real.sin (halfAngle (n + 1)) / halfAngle (n + 1)) := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs0 := ne_of_gt (sin_halfAngle_pos (N := n + 1))
    rw [emptyEnergy_critical J hJ false]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    have ha0 := ne_of_gt (halfAngle_pos (N := n + 1))
    have hp : Real.pi = 2 * ((n + 1 : ℕ) : ℝ) * halfAngle (n + 1) := by
      unfold halfAngle
      field_simp [hn]
    rw [hp]
    field_simp [hn, hs0, ha0]
    ring
  have hfinal := h.congr' (Eventually.of_forall fun n => (hi n).symm)
  have hc : (-Real.pi * J) * (1 / 6 : ℝ) / 1 = -Real.pi * J / 6 := by ring
  rw [hc] at hfinal
  exact hfinal

/-- For $N \ge 1$ and $J \ge 0$, put $\lambda_{0,k}=e^{i(2k+1)\pi/N}$, $\lambda_{1,k}=e^{2\pi i
k/N}$ and $\epsilon_{q,k}=2J\lvert 1-\lambda_{q,k}\rvert$ for $q\in\{0,1\}$ and
$k=0,\ldots,N-1$. Let $E_{\mathrm{NS}}(N)=-\frac12\sum_{k=0}^{N-1}\epsilon_{0,k}$, the empty
antiperiodic occupation energy. Let $E_{\mathrm
R}(N)=\epsilon_{1,0}-\frac12\sum_{k=0}^{N-1}\epsilon_{1,k}$, the energy of the periodic
occupation of mode $0$ alone. For each fixed $J\ge0$, $N(E_{\mathrm
R}(N)-E_{\mathrm{NS}}(N))\to\pi J/2$ as $N\to\infty$.

Source: derived here for every $J\ge0$ and odd $N$; [G. B. Mbeng, A. Russomanno and G. E.
Santoro, *The quantum Ising chain for beginners* (§3.1, p. 19)][mbeng2024quantumIsing] gives
critical splitting proportional to $\pi/(2N)$ for the normalized coupling and even length. -/
theorem critical_sector_separation_tendsto (J : ℝ) (hJ : 0 ≤ J) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (occupationEnergy J J true (periodicZeroOccupation (N := n + 1)) -
        occupationEnergy (N := n + 1) J J false (fun _ => false)))
      atTop (𝓝 (Real.pi * J / 2)) := by
  have hs := Real.tendsto_sin_div_nhdsNE_zero.comp halfAngle_tendsto_punctured_zero
  have hr := tendsto_cosine_quadratic_remainder.comp halfAngle_tendsto_punctured_zero
  have h := ((tendsto_const_nhds (x := Real.pi * J)).mul hr).div hs (by norm_num)
  have hi (n : ℕ) : ((n + 1 : ℕ) : ℝ) *
      (occupationEnergy J J true (periodicZeroOccupation (N := n + 1)) -
        occupationEnergy (N := n + 1) J J false (fun _ => false)) =
      (Real.pi * J) * ((1 - Real.cos (halfAngle (n + 1))) / halfAngle (n + 1) ^ 2) /
        (Real.sin (halfAngle (n + 1)) / halfAngle (n + 1)) := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs0 := ne_of_gt (sin_halfAngle_pos (N := n + 1))
    rw [periodicZeroOccupation_energy J hJ, emptyEnergy_critical J hJ false]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    unfold halfAngle at hs0 ⊢
    field_simp [hn, Real.pi_ne_zero, hs0]
    ring
  have hfinal := h.congr' (Eventually.of_forall fun n => (hi n).symm)
  have hc : (Real.pi * J) * (1 / 2 : ℝ) / 1 = Real.pi * J / 2 := by ring
  rw [hc] at hfinal
  exact hfinal

end PhyslibExt.CondensedMatter.QuantumIsingCritical
