/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PhaseTypeSpeciation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean-field equations for phase-type dwell times

Individuals enter a state at a continuous rate $I(t)$ and stay for a phase-type time with initial
phase probabilities $\alpha$ summing to $1$ and transient generator $A$. Counting from a time
$t_0$ with amounts $x_0$ in the phases, the mean-field amounts are

$$x(t) = x_0^{\mathsf T} e^{A (t - t_0)} +
  \int_{t_0}^t I(s)\, \alpha^{\mathsf T} e^{A (t - s)}\, ds .$$

They solve the linear system $\dot x = \alpha I(t) + A^{\mathsf T} x$, and they are its only
solution with $x(t_0) = x_0$. Each phase loses individuals out of the state at its absorption rate,
so the total amount changes at the rate $I(t) - (-A \mathbf 1)^{\mathsf T} x$. For a hypoexponential
dwell time the system is the linear chain $\dot x_1 = I - r_1 x_1$,
$\dot x_i = r_{i-1} x_{i-1} - r_i x_i$. Competing exponential exits with routing probabilities give
the same mean-field fluxes as a single exponential exit at the total rate.

## Main results

* `meanField_phaseType`: the mean-field equations, their uniqueness, the per-phase balance and the
  total outflow.
* `meanField_hypoexponential`: the linear chain for a hypoexponential dwell time.
* `competingExits_flux`: competing exponential exits as one exponential exit.

## References

* [P. J. Hurtado and C. Richards, *Finding Reproduction Numbers for Epidemic Models and
  Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick*
  (Section 2.1, Theorem 1, Corollary 1 and Theorem 2 (Section 2.2), Theorems 5 and 6
  (appendices))][hurtado2020finding] (not read; unverified)
-/

public section

namespace Domains.Biology.Epidemiology.PhaseTypeLinearChainTrick

open Matrix WantedExt.Biology.PhaseTypeSpeciationWanted

set_option backward.isDefEq.respectTransparency false in
/-- The entries of $s \mapsto e^{s A}$ have derivative the entries of $e^{t A} A$. -/
private theorem hasDerivAt_exp_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  open scoped Matrix.Norms.Operator in
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
  convert! h using 1

/-- Product rule for $s \mapsto v(s)^{\mathsf T} e^{s A}$. -/
private theorem hasDerivAt_vecMul_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => v s ᵥ* NormedSpace.exp (s • A))
      (v' ᵥ* NormedSpace.exp (t • A) + (v t ᵥ* NormedSpace.exp (t • A)) ᵥ* A) t := by
  rw [hasDerivAt_pi]
  intro j
  have h : HasDerivAt (fun s => ∑ i, v s i * NormedSpace.exp (s • A) i j)
      (∑ i, (v' i * NormedSpace.exp (t • A) i j +
        v t i * (NormedSpace.exp (t • A) * A) i j)) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hv i).mul (hasDerivAt_exp_entry A i j t)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, vecMul, dotProduct, Matrix.mul_apply, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- $e^{s(-A)} e^{t A} = e^{(t - s) A}$. -/
private theorem exp_neg_mul_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • -A) * NormedSpace.exp (t • A) = NormedSpace.exp ((t - s) • A) := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).neg_left).smul_left s |>.smul_right t)]
  congr 1
  rw [smul_neg, ← neg_smul, ← add_smul]
  ring_nf

/-- The mean-field amounts solve $\dot x = \alpha I + A^{\mathsf T} x$. -/
private theorem hasDerivAt_meanField {n : ℕ} (α : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (I : ℝ → ℝ) (hI : Continuous I) (t₀ : ℝ) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, x t = x₀ ᵥ* NormedSpace.exp ((t - t₀) • A) +
      ∫ s in t₀..t, I s • (α ᵥ* NormedSpace.exp ((t - s) • A))) :
    ∀ t, HasDerivAt x (I t • α + x t ᵥ* A) t := by
  -- The integrand of the entries, with the time `t` factored out.
  set g : ℝ → Fin n → ℝ := fun s => I s • (α ᵥ* NormedSpace.exp (s • -A)) with hg_def
  have hexpNeg : ∀ (w : Fin n → ℝ) s, HasDerivAt (fun u => w ᵥ* NormedSpace.exp (u • -A))
      ((w ᵥ* NormedSpace.exp (s • -A)) ᵥ* -A) s := fun w s =>
    (hasDerivAt_vecMul_exp (-A) (hasDerivAt_const s w)).congr_deriv
      (by rw [zero_vecMul, zero_add])
  have hg : Continuous g :=
    hI.smul (continuous_iff_continuousAt.2 fun s => (hexpNeg α s).continuousAt)
  set v : ℝ → Fin n → ℝ := fun t => x₀ ᵥ* NormedSpace.exp (t₀ • -A) + ∫ s in t₀..t, g s
    with hv_def
  have hv : ∀ t, HasDerivAt v (g t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _
  -- The entries are `v t` carried by `e^{t A}`.
  have hxv : ∀ t, x t = v t ᵥ* NormedSpace.exp (t • A) := by
    intro t
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w => w ᵥ* NormedSpace.exp (t • A)
        map_add' := fun w w' => add_vecMul _ w w'
        map_smul' := fun c w => smul_vecMul c w _ }
    have hint : ∫ s in t₀..t, I s • (α ᵥ* NormedSpace.exp ((t - s) • A)) =
        (∫ s in t₀..t, g s) ᵥ* NormedSpace.exp (t • A) := by
      have h : ∫ s in t₀..t, g s ᵥ* NormedSpace.exp (t • A) =
          (∫ s in t₀..t, g s) ᵥ* NormedSpace.exp (t • A) :=
        L.toContinuousLinearMap.intervalIntegral_comp_comm
          (hg.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hg_def, smul_vecMul, vecMul_vecMul, exp_neg_mul_exp]
    rw [hx t, hint, hv_def, add_vecMul, vecMul_vecMul, exp_neg_mul_exp]
  intro t
  have h := hasDerivAt_vecMul_exp A (hv t)
  rw [show x = fun s => v s ᵥ* NormedSpace.exp (s • A) from funext hxv]
  convert h using 1
  simp only [hg_def, smul_vecMul, vecMul_vecMul, exp_neg_mul_exp, sub_self, zero_smul,
    NormedSpace.exp_zero, vecMul_one]

/-- **Mean-field equations for phase-type dwell times.** Let individuals enter a state at a
continuous rate $I(t)$ and stay there for a phase-type time with $n$ transient phases: initial
phase probabilities $\alpha_j \ge 0$ with $\sum_j \alpha_j = 1$, and a transient generator $A$
with nonnegative off-diagonal entries, negative diagonal entries and nonpositive row sums, which
is invertible and from which absorption is certain, $\alpha^{\mathsf T} e^{A t} \mathbf 1 \to 0$
as $t \to \infty$. Let $x(t)$ be the mean-field amounts in the phases, written as row vectors:

$$x(t) = x_0^{\mathsf T} e^{A (t - t_0)} +
  \int_{t_0}^t I(s)\, \alpha^{\mathsf T} e^{A (t - s)}\, ds ,$$

where $x_0$ are the amounts at a time $t_0$ and $(\alpha^{\mathsf T} e^{A u})_j$ is
the probability of being in phase $j$ a time $u$ after entry. Write $a = -A \mathbf 1$ for the
absorption rates. Then:

1. $\dot x(t) = \alpha I(t) + A^{\mathsf T} x(t)$ for every $t$;
2. every solution $y$ of this system with $y(t_0) = x_0$ is $x$;
3. for each phase $j$,
   $\dot x_j = \alpha_j I + \sum_{i \ne j} A_{ij} x_i - \bigl(\sum_{l \ne j} A_{jl}\bigr) x_j -
   a_j x_j$: phase $j$ receives the entries into it and the transfers from the other phases,
   and loses its transfers to the other phases and the outflow $a_j x_j$ out of the state;
4. the total amount changes at the rate $I(t) - a^{\mathsf T} x(t)$, so the total outflow is
   $a^{\mathsf T} x$.

Taking the mean-field amounts to be the convolution above, with the phase occupation probabilities
given by the matrix exponential rather than derived from the Markov chain, and starting the count
at a time $t_0$ with amounts $x_0$, is introduced here.

Source: Derived here from the repository page
[Generalized linear chain trick for phase-type dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/generalized-linear-chain-trick/generalized-linear-chain-trick-for-phase-type-dwell-times.md),
which credits [P. J. Hurtado and C. Richards, *Finding Reproduction Numbers for Epidemic Models
and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick*
(Section 2.1, Theorem 1, Corollary 1 and Theorem 2 (Section 2.2), Theorems 5 and 6
(appendices))][hurtado2020finding] (not read; unverified). -/
theorem meanField_phaseType {n : ℕ} (α : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hPH : IsValidPH α A) (I : ℝ → ℝ) (hI : Continuous I) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, x t = x₀ ᵥ* NormedSpace.exp ((t - t₀) • A) +
      ∫ s in t₀..t, I s • (α ᵥ* NormedSpace.exp ((t - s) • A))) :
    (∀ t, HasDerivAt x (I t • α + x t ᵥ* A) t) ∧
      (∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ → (∀ t, HasDerivAt y (I t • α + y t ᵥ* A) t) → y = x) ∧
      (∀ t j, HasDerivAt (fun s => x s j)
        (α j * I t + ∑ i ∈ Finset.univ.erase j, A i j * x t i -
          (∑ l ∈ Finset.univ.erase j, A j l) * x t j - phaseExitRates A j * x t j) t) ∧
      (∀ t, HasDerivAt (fun s => ∑ j, x s j) (I t - x t ⬝ᵥ phaseExitRates A) t) := by
  have hode := hasDerivAt_meanField α A I hI t₀ x₀ x hx
  have hcomp : ∀ t j, HasDerivAt (fun s => x s j) ((I t • α + x t ᵥ* A) j) t := fun t j =>
    hasDerivAt_pi.1 (hode t) j
  refine ⟨hode, ?_, ?_, ?_⟩
  · -- Uniqueness, by the integrating factor `e^{-t A}`.
    intro y hy0 hy
    have hz : ∀ t, HasDerivAt (fun s => y s - x s) ((y t - x t) ᵥ* A) t := fun t => by
      convert (hy t).sub (hode t) using 1
      rw [sub_vecMul]
      abel
    have hw : ∀ t, HasDerivAt (fun s => (y s - x s) ᵥ* NormedSpace.exp (s • -A)) 0 t := by
      intro t
      convert hasDerivAt_vecMul_exp (-A) (hz t) using 1
      have hc : Commute A (NormedSpace.exp (t • -A)) :=
        ((Commute.refl A).neg_right.smul_right t).exp_right
      rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_neg, vecMul_neg, hc.eq, add_neg_cancel]
    have hconst := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
      fun t => (hw t).deriv
    have hx₀ : x t₀ = x₀ := by
      rw [hx t₀, sub_self, zero_smul, NormedSpace.exp_zero, vecMul_one,
        intervalIntegral.integral_same, add_zero]
    funext t
    have h0 : (y t - x t) ᵥ* NormedSpace.exp (t • -A) = 0 := by
      rw [hconst t t₀, hy0, hx₀, sub_self, zero_vecMul]
    have h1 := congrArg (· ᵥ* NormedSpace.exp (t • A)) h0
    simp only [vecMul_vecMul, exp_neg_mul_exp, sub_self, zero_smul, NormedSpace.exp_zero,
      vecMul_one, zero_vecMul] at h1
    exact sub_eq_zero.mp h1
  · -- The balance of each phase.
    intro t j
    convert hcomp t j using 1
    have hdiag : A j j = -phaseExitRates A j - ∑ l ∈ Finset.univ.erase j, A j l := by
      rw [phaseExitRates, neg_neg, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag]
    simp only [mul_comm (x t _)]
    ring
  · -- The total amount.
    intro t
    have h := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hcomp t j
    convert h using 1
    have hα : ∑ j, α j = 1 := hPH.1.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hα, vecMul, dotProduct, phaseExitRates]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
    ring

/-- **Linear chain for a hypoexponential dwell time.** Let the dwell time be hypoexponential with
positive phase rates $r_1, \dots, r_n$: every individual enters the first phase, so the initial
phase probabilities are $\alpha = (1, 0, \dots, 0)$, and phase $i$ is left at rate $r_i$ for
phase $i + 1$, or out of the state from the last phase, so the transient generator $A$ has
diagonal $-r_i$ and entries $A_{i, i+1} = r_i$, all others $0$. Let individuals enter at a
continuous rate $I(t)$, and let

$$x(t) = x_0^{\mathsf T} e^{A (t - t_0)} +
  \int_{t_0}^t I(s)\, \alpha^{\mathsf T} e^{A (t - s)}\, ds$$

be the mean-field amounts in the phases, as row vectors, where $x_0$ are the amounts at a time
$t_0$. Then

$$\dot x_1 = I(t) - r_1 x_1, \qquad \dot x_i = r_{i-1} x_{i-1} - r_i x_i \quad (i \ge 2).$$

Taking the mean-field amounts to be the convolution above, with the phase occupation probabilities
given by the matrix exponential rather than derived from the Markov chain, and starting the count
at a time $t_0$ with amounts $x_0$, is introduced here.

Source: Derived here from the repository page
[Generalized linear chain trick for phase-type dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/generalized-linear-chain-trick/generalized-linear-chain-trick-for-phase-type-dwell-times.md),
which credits [P. J. Hurtado and C. Richards, *Finding Reproduction Numbers for Epidemic Models
and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick*
(Section 2.1, Theorem 1, Corollary 1 and Theorem 2 (Section 2.2), Theorems 5 and 6
(appendices))][hurtado2020finding] (not read; unverified). -/
theorem meanField_hypoexponential {n : ℕ} (α : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (rate : Fin n → ℝ) (hC : IsCoxian α A rate fun _ => 1) (I : ℝ → ℝ) (hI : Continuous I)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, x t = x₀ ᵥ* NormedSpace.exp ((t - t₀) • A) +
      ∫ s in t₀..t, I s • (α ᵥ* NormedSpace.exp ((t - s) • A))) :
    (∀ t (j : Fin n), j.val = 0 → HasDerivAt (fun s => x s j) (I t - rate j * x t j) t) ∧
      ∀ t (i j : Fin n), j.val = i.val + 1 →
        HasDerivAt (fun s => x s j) (rate i * x t i - rate j * x t j) t := by
  obtain ⟨hα, hA, -, -⟩ := hC
  have hcomp : ∀ t j, HasDerivAt (fun s => x s j) ((I t • α + x t ᵥ* A) j) t := fun t j =>
    hasDerivAt_pi.1 (hasDerivAt_meanField α A I hI t₀ x₀ x hx t) j
  refine ⟨fun t j hj => ?_, fun t i j hij => ?_⟩
  · convert hcomp t j using 1
    have hAj : ∀ b, A b j = if b = j then -rate b else 0 := by
      intro b
      rw [hA b j]
      by_cases hbj : b = j
      · simp [hbj]
      · have : ¬j.val = b.val + 1 := by omega
        simp [hbj, this]
    have hsum : (x t ᵥ* A) j = -(rate j * x t j) := by
      simp only [vecMul, dotProduct, hAj, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum, hα j, hj, ite_true]
    ring
  · convert hcomp t j using 1
    have hne : i ≠ j := fun h => by subst h; omega
    have hAj : ∀ b, A b j = (if b = j then -rate b else 0) + (if b = i then rate b else 0) := by
      intro b
      rw [hA b j]
      by_cases hbj : b = j
      · subst hbj
        simp [Ne.symm hne]
      · by_cases hbi : b = i
        · subst hbi
          simp [hbj, hij]
        · have : ¬j.val = b.val + 1 := fun h => hbi (Fin.ext (by omega))
          simp [hbj, hbi, this]
    have hsum : (x t ᵥ* A) j = rate i * x t i - rate j * x t j := by
      simp only [vecMul, dotProduct, hAj, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hj0 : ¬j.val = 0 := by omega
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum, hα j, hj0, ite_false]
    ring

/-- **Competing exponential exits as one exit.** Let individuals leave a state by competing
exponential exits with rates $r_1, \dots, r_k$ of positive total $r = \sum_i r_i$, an individual
leaving by exit $i$ going to state $Y_\ell$ with probability $p_{i \ell}$, where
$\sum_\ell p_{i \ell} = 1$ for each $i$. With amount $x$ in the state, the mean-field flux into
$Y_\ell$ is $\sum_i r_i p_{i \ell} x$. Set $p_\ell = \sum_i p_{i \ell} r_i / r$. Then
$p_1, \dots, p_m$ sum to $1$, and the flux into each $Y_\ell$ is $r p_\ell x$: the mean-field model
is that of a single exponential exit at rate $r$ followed by the routing probabilities $p_\ell$.

Source: Derived here from the repository page
[Generalized linear chain trick for phase-type dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/generalized-linear-chain-trick/generalized-linear-chain-trick-for-phase-type-dwell-times.md),
which credits [P. J. Hurtado and C. Richards, *Finding Reproduction Numbers for Epidemic Models
and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick*
(Section 2.1, Theorem 1, Corollary 1 and Theorem 2 (Section 2.2), Theorems 5 and 6
(appendices))][hurtado2020finding] (not read; unverified). -/
theorem competingExits_flux {k m : ℕ} (r : Fin k → ℝ) (p : Fin k → Fin m → ℝ)
    (hr : 0 < ∑ i, r i) (hp : ∀ i, ∑ ℓ, p i ℓ = 1) (x : ℝ) :
    ∑ ℓ, (∑ i, p i ℓ * r i) / ∑ i, r i = 1 ∧
      ∀ ℓ, ∑ i, r i * p i ℓ * x = (∑ i, r i) * ((∑ i, p i ℓ * r i) / ∑ i, r i) * x := by
  refine ⟨?_, fun ℓ => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_comm, div_eq_one_iff_eq hr.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hp i, one_mul]
  · rw [mul_div_cancel₀ _ hr.ne', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Domains.Biology.Epidemiology.PhaseTypeLinearChainTrick
