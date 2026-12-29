/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Universality of feedback-linearizable circuits

The state coordinates and circuit hypotheses are
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.State`,
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.chainDrift`,
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.chainInput`, and
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.IsFeedbackLinearizable`.
Trajectories are described by
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.jet`,
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.IsTargetSolution`, and
`WantedExt.Biology.FeedbackLinearizableUniversalityWanted.Emulates`.

## Main results

* `WantedExt.Biology.FeedbackLinearizableUniversalityWanted.universality_of_feedback_linearizable_circuits` (https://doi.org/10.1371/journal.pcbi.0020165):
  smooth memoryless feedback, exact emulation after initialization, and bounded compensation.

## References

* W. Maass, P. Joshi, E. D. Sontag, "Computational aspects of feedback in neural circuits",
  PLoS Computational Biology (2007), Theoretical Analysis, Theorem 1 and the bounded-feedback
  paragraph after it, and Methods, "Definition of feedback equivalence", "Definition of the class
  S_n", and Corollary 3, https://doi.org/10.1371/journal.pcbi.0020165.
* E. D. Sontag, Mathematical Control Theory, second edition (1998),
  Definition 5.3.1 and Lemma 5.3.5.
-/

@[expose] public section

namespace WantedExt.Biology.FeedbackLinearizableUniversalityWanted

open scoped ContDiff

/-- Jet coordinates for `k` equations with positive orders `n i`. -/
abbrev State (k : ℕ) (n : Fin k → ℕ) := (i : Fin k) → Fin (n i) → ℝ

/-- Drift of the simultaneous integrator chains. -/
def chainDrift (k : ℕ) (n : Fin k → ℕ) (x : State k n) : State k n :=
  fun i j => if h : j.val + 1 < n i then x i ⟨j.val + 1, h⟩ else 0

/-- Each input acts on the last coordinate of its chain. -/
def chainInput (k : ℕ) (n : Fin k → ℕ) (v : Fin k → ℝ) : State k n :=
  fun i j => if j.val + 1 = n i then v i else 0

/-- Global feedback equivalence to simultaneous integrator chains. For one channel,
the invertible input transformation is multiplication by an everywhere nonzero scalar. -/
def IsFeedbackLinearizable (k : ℕ) (n : Fin k → ℕ)
    (f : State k n → State k n) (g : Fin k → State k n → State k n) : Prop :=
  ∃ T : State k n ≃ State k n,
    ∃ α : State k n → (Fin k → ℝ),
      ∃ β : State k n → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)),
        ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧
        ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
        (∀ x, Function.Bijective (β x)) ∧
        (∀ x, fderiv ℝ T x (f x + ∑ j, α x j • g j x) = chainDrift k n (T x)) ∧
        (∀ x v, fderiv ℝ T x (∑ j, (β x v) j • g j x) = chainInput k n v)

/-- The jet of scalar trajectories on the forward half-line, using right derivatives at zero. -/
noncomputable def jet (k : ℕ) (n : Fin k → ℕ)
    (z : Fin k → ℝ → ℝ) (t : ℝ) : State k n :=
  fun i j => iteratedDerivWithin j.val (z i) (Set.Ici 0) t

/-- For `k` scalar trajectories $z_i$ of orders $n_i$, a map `G` from states to $\mathbb{R}^k$ and
an input `u`: classical solutions on $[0, \infty)$ of the coupled system
$z_i^{(n_i)} = G(\mathrm{jet}\,k\,n\,z)_i + u_i$: at every $t \ge 0$, each derivative of $z_i$ of
order $j < n_i$ has the derivative of order $j + 1$ as its derivative within $[0, \infty)$ (a right
derivative at zero), and the derivative of order $n_i$ at $t$ equals
$G(\mathrm{jet}\,k\,n\,z\,t)_i + u(t)_i$. -/
def IsTargetSolution (k : ℕ) (n : Fin k → ℕ)
    (G : State k n → (Fin k → ℝ)) (u : ℝ → (Fin k → ℝ))
    (z : Fin k → ℝ → ℝ) : Prop :=
  (∀ i (j : Fin (n i)) t, 0 ≤ t →
    HasDerivWithinAt (iteratedDerivWithin j.val (z i) (Set.Ici 0))
      (iteratedDerivWithin (j.val + 1) (z i) (Set.Ici 0) t) (Set.Ici 0) t) ∧
  (∀ i t, 0 ≤ t →
    iteratedDerivWithin (n i) (z i) (Set.Ici 0) t = G (jet k n z t) i + u t i)

/-- Exact emulation from the zero circuit state with an initialization input
vanishing at and after time one. -/
def Emulates (k : ℕ) (n : Fin k → ℕ)
    (f : State k n → State k n) (g : Fin k → State k n → State k n)
    (K : State k n × (Fin k → ℝ) → (Fin k → ℝ))
    (h : State k n → (Fin k → ℝ)) (u u₀ : ℝ → (Fin k → ℝ))
    (z : Fin k → ℝ → ℝ) (x : ℝ → State k n) : Prop :=
  (∀ t, 1 ≤ t → u₀ t = 0) ∧ x 0 = 0 ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt x
    (f (x t) + ∑ j, K (x t, u t + u₀ t) j • g j (x t)) (Set.Ici 0) t) ∧
  (∀ t, 1 ≤ t → ∀ i, h (x t) i = z i t)

private theorem smooth_feedback (k : ℕ) (n : Fin k → ℕ)
    (T : State k n → State k n) (α : State k n → (Fin k → ℝ))
    (β : State k n → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)))
    (G : State k n → (Fin k → ℝ))
    (hT : ContDiff ℝ ∞ T) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : State k n × (Fin k → ℝ) =>
      α p.1 + β p.1 (G (T p.1) + p.2)) :=
  (hα.comp contDiff_fst).add
    ((hβ.comp contDiff_fst).clm_apply
      ((hG.comp (hT.comp contDiff_fst)).add contDiff_snd))

private theorem linearized_feedback (k : ℕ) (n : Fin k → ℕ)
    (T : State k n → State k n) (α : State k n → (Fin k → ℝ))
    (β : State k n → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)))
    (f : State k n → State k n) (g : Fin k → State k n → State k n)
    (hα : ∀ x, fderiv ℝ T x (f x + ∑ j, α x j • g j x) = chainDrift k n (T x))
    (hβ : ∀ x v, fderiv ℝ T x (∑ j, (β x v) j • g j x) = chainInput k n v)
    (x : State k n) (v : Fin k → ℝ) :
    fderiv ℝ T x (f x + ∑ j, (α x + β x v) j • g j x) =
      chainDrift k n (T x) + chainInput k n v := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [← add_assoc, map_add, hα, hβ]

private theorem target_jet_derivative (k : ℕ) (n : Fin k → ℕ)
    (G : State k n → (Fin k → ℝ)) (u : ℝ → (Fin k → ℝ))
    (z : Fin k → ℝ → ℝ) (hz : IsTargetSolution k n G u z)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (jet k n z)
      (chainDrift k n (jet k n z t) + chainInput k n (G (jet k n z t) + u t))
      (Set.Ici 0) t := by
  apply (hasDerivWithinAt_pi).2
  intro i
  apply (hasDerivWithinAt_pi).2
  intro j
  have hj := hz.1 i j t ht
  dsimp [chainDrift, chainInput, jet] at *
  by_cases h : j.val + 1 < n i
  · simpa [h, Nat.ne_of_lt h] using hj
  · have heq : j.val + 1 = n i := by omega
    simpa [h, heq, hz.2 i t ht] using hj

private theorem smooth_saturation (k : ℕ) (n : Fin k → ℕ)
    (K : State k n × (Fin k → ℝ) → (Fin k → ℝ)) (hK : ContDiff ℝ ∞ K)
    (b : ℝ) (hb : 0 < b) :
    ∃ q : ℝ, b < q ∧ ∃ P : State k n × (Fin k → ℝ) → (Fin k → ℝ),
      ContDiff ℝ ∞ P ∧ (∀ p i, |q * Real.tanh (P p i)| ≤ q) ∧
      (∀ p, (∀ i, |K p i| ≤ b) → ∀ i, q * Real.tanh (P p i) = K p i) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨b, b + 1, hb, by linarith⟩
  let q : ℝ := b + 2
  have hq : 0 < q := by dsimp [q]; linarith
  let s : State k n × (Fin k → ℝ) → (Fin k → ℝ) :=
    fun p i => χ (K p i) * K p i / q
  have hs : ∀ p i, |s p i| < 1 := by
    intro p i
    have hbound : |χ (K p i) * K p i| ≤ b + 1 := by
      by_cases hi : |K p i| < b + 1
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans hi.le
      · have hzero : χ (K p i) = 0 :=
          χ.zero_of_le_dist (by simpa [Real.dist_eq, χ] using le_of_not_gt hi)
        simp only [hzero, zero_mul, abs_zero]
        linarith
    dsimp [s]
    rw [abs_div, abs_of_pos hq, div_lt_one hq]
    exact hbound.trans_lt (by dsimp [q]; linarith)
  have hsmooth : ∀ i, ContDiff ℝ ∞ (fun p => s p i) := by
    intro i
    exact ((χ.contDiff.comp (contDiff_pi.1 hK i)).mul (contDiff_pi.1 hK i)).div_const q
  let P : State k n × (Fin k → ℝ) → (Fin k → ℝ) :=
    fun p i => (1 / 2 : ℝ) * Real.log ((1 + s p i) / (1 - s p i))
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.2
    intro i
    have hi := hsmooth i
    have hpos : ∀ p, 0 < (1 + s p i) / (1 - s p i) := by
      intro p
      have h := abs_lt.mp (hs p i)
      exact div_pos (by linarith) (by linarith)
    exact contDiff_const.mul (((contDiff_const.add hi).div (contDiff_const.sub hi)
      (fun p => ne_of_gt (by have h := abs_lt.mp (hs p i); linarith))).log
        (fun p => ne_of_gt (hpos p)))
  have hPeq : ∀ p i, P p i = Real.artanh (s p i) := by
    intro p i
    exact (Real.artanh_eq_half_log (by
      have h := abs_lt.mp (hs p i)
      exact ⟨h.1.le, h.2.le⟩)).symm
  refine ⟨q, by dsimp [q]; linarith, P, hP, ?_, ?_⟩
  · intro p i
    rw [abs_mul, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one _).le hq.le).trans_eq
      (mul_one q)
  · intro p hp i
    have hχ : χ (K p i) = 1 :=
      χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, χ] using hp i)
    rw [hPeq, Real.tanh_artanh (abs_lt.mp (hs p i))]
    dsimp [s]
    rw [hχ, one_mul, mul_div_cancel₀ _ hq.ne']

private noncomputable def initialBasis (r : ℕ) (t : ℝ) : ℝ :=
  (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t *
    (t ^ r / (r.factorial : ℝ))

private theorem initialBasis_smooth (r : ℕ) : ContDiff ℝ ∞ (initialBasis r) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  change ContDiff ℝ ∞ (fun t => χ t * (t ^ r / (r.factorial : ℝ)))
  exact χ.contDiff.mul ((contDiff_id.pow r).div_const _)

private theorem initialBasis_initial (r j : ℕ) :
    iteratedDeriv j (initialBasis r) 0 = if j = r then 1 else 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have heq : initialBasis r =ᶠ[nhds 0] (fun t : ℝ => t ^ r / (r.factorial : ℝ)) := by
    filter_upwards [χ.eventuallyEq_one] with t ht
    change χ t * (t ^ r / (r.factorial : ℝ)) = t ^ r / (r.factorial : ℝ)
    change χ t = 1 at ht
    rw [ht, one_mul]
  rw [heq.iteratedDeriv_eq j]
  simp only [div_eq_mul_inv, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp [Nat.factorial_ne_zero]

private theorem initialBasis_terminal (r j : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    iteratedDeriv j (initialBasis r) t = 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have heq : initialBasis r =ᶠ[nhds t] 0 := by
    have hmem : t ∈ Set.Ioi (1 / 2 : ℝ) := by change (1 / 2 : ℝ) < t; linarith
    filter_upwards [isOpen_Ioi.mem_nhds hmem] with s hs
    change (1 / 2 : ℝ) < s at hs
    have hzero : χ s = 0 := χ.zero_of_le_dist (by
      simp only [Real.dist_eq, sub_zero, χ]
      exact (by linarith : (1 / 2 : ℝ) ≤ s).trans (le_abs_self s))
    change χ s * (s ^ r / (r.factorial : ℝ)) = 0
    rw [hzero, zero_mul]
  simpa using heq.iteratedDeriv_eq j

private noncomputable def correction (k : ℕ) (n : Fin k → ℕ)
    (a : State k n) (t : ℝ) : State k n :=
  fun i j => ∑ r : Fin (n i), a i r * iteratedDeriv j.val (initialBasis r.val) t

private noncomputable def correctionInput (k : ℕ) (n : Fin k → ℕ)
    (a : State k n) (t : ℝ) : Fin k → ℝ :=
  fun i => ∑ r : Fin (n i), a i r * iteratedDeriv (n i) (initialBasis r.val) t

private theorem correction_initial (k : ℕ) (n : Fin k → ℕ) (a : State k n) :
    correction k n a 0 = a := by
  funext i j
  simp [correction, initialBasis_initial, Fin.val_inj]

private theorem correction_terminal (k : ℕ) (n : Fin k → ℕ) (a : State k n)
    (t : ℝ) (ht : 1 ≤ t) : correction k n a t = 0 ∧ correctionInput k n a t = 0 := by
  constructor <;> ext <;> simp [correction, correctionInput, initialBasis_terminal _ _ t ht]

private theorem correction_derivative (k : ℕ) (n : Fin k → ℕ) (a : State k n) (t : ℝ) :
    HasDerivAt (correction k n a)
      (chainDrift k n (correction k n a t) + chainInput k n (correctionInput k n a t)) t := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  have hd : HasDerivAt (fun t => ∑ r : Fin (n i),
      a i r * iteratedDeriv j.val (initialBasis r.val) t)
      (∑ r : Fin (n i), a i r * iteratedDeriv (j.val + 1) (initialBasis r.val) t) t := by
    apply HasDerivAt.fun_sum
    intro r hr
    have h := ((initialBasis_smooth r.val).differentiable_iteratedDeriv j.val
      (by norm_cast; exact ENat.natCast_lt_top _) t).hasDerivAt
    simpa only [← iteratedDeriv_succ] using h.const_mul (a i r)
  by_cases h : j.val + 1 < n i
  · simpa [correction, chainDrift, chainInput, h, Nat.ne_of_lt h] using hd
  · have heq : j.val + 1 = n i := by omega
    simpa [correction, chainDrift, chainInput, correctionInput, h, heq] using hd

/-- For a chain `i` and an order `m`, the sum `∑ r, a i r * iteratedDeriv m (initialBasis r) t`
over `r < n i` is jointly continuous in `(a, t)`. -/
private theorem correction_sum_continuous (k : ℕ) (n : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    Continuous (fun p : State k n × ℝ =>
      ∑ r : Fin (n i), p.1 i r * iteratedDeriv m (initialBasis r.val) p.2) :=
  continuous_finsetSum _ (fun r _ =>
    ((continuous_apply r).comp ((continuous_apply i).comp
      (continuous_fst : Continuous (fun p : State k n × ℝ => p.1)))).mul
      (((initialBasis_smooth r.val).continuous_iteratedDeriv m (by simp)).comp
        continuous_snd))

private theorem correction_continuous (k : ℕ) (n : Fin k → ℕ) :
    Continuous (fun p : State k n × ℝ => correction k n p.1 p.2) ∧
      Continuous (fun p : State k n × ℝ => correctionInput k n p.1 p.2) :=
  ⟨continuous_pi fun i => continuous_pi fun j => correction_sum_continuous k n i j.val,
    continuous_pi fun i => correction_sum_continuous k n i (n i)⟩

private theorem inverse_derivative (k : ℕ) (n : Fin k → ℕ)
    (T : State k n ≃ State k n) (hT : ContDiff ℝ ∞ T) (hTi : ContDiff ℝ ∞ T.symm)
    (x v : State k n) :
    fderiv ℝ T.symm (T x) (fderiv ℝ T x v) = v := by
  have h := ((hTi.differentiable (by simp) (T x)).hasFDerivAt).comp x
    ((hT.differentiable (by simp) x).hasFDerivAt)
  have heq : T.symm ∘ T = (id : State k n → State k n) := by funext y; simp
  rw [heq] at h
  have hd := h.fderiv
  rw [fderiv_id] at hd
  have hv := congrArg (fun L : State k n →L[ℝ] State k n => L v) hd
  simpa using hv.symm

/-- A globally feedback-linearizable circuit emulates every smooth input-driven higher-order
system with static smooth feedback and readout chosen before the input and target trajectory.
The auxiliary input vanishes at and after time one; the circuit starts at zero and exactly
reproduces the target thereafter. A single bound function works for the selected trajectories
when inputs and all lower target derivatives are bounded. For each positive bound, smooth
static compensation followed by a bounded `q * tanh` channel preserves the feedback exactly
throughout that range, hence preserves those same trajectories.

The simultaneous-chain formulation covers coupled equations of orders `n i`, with one
memoryless feedback per equation. Its one-channel instance is the scalar theorem for `S_n`.
Solutions are classical on `[0, ∞)`, with right derivatives at zero; inputs are unrestricted
functions for which such a target solution exists. No fading-memory hypothesis is needed.

Neither `0 < k` nor separate smoothness hypotheses on `f` and `g` are needed beyond
`IsFeedbackLinearizable k n f g`.

Source: W. Maass, P. Joshi, E. D. Sontag, "Computational aspects of feedback in neural circuits",
PLoS Computational Biology (2007), Theoretical Analysis, Theorem 1 and the bounded-feedback
paragraph after it, and Methods, "Definition of feedback equivalence", "Definition of the class
S_n", and Corollary 3, https://doi.org/10.1371/journal.pcbi.0020165.

Source: E. D. Sontag, Mathematical Control Theory, second edition (1998),
Definition 5.3.1 and Lemma 5.3.5. -/
public theorem universality_of_feedback_linearizable_circuits
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (f : State k n → State k n) (g : Fin k → State k n → State k n)
    (hlinear : IsFeedbackLinearizable k n f g)
    (G : State k n → (Fin k → ℝ)) (hG : ContDiff ℝ ∞ G) :
    ∃ K : State k n × (Fin k → ℝ) → (Fin k → ℝ),
      ∃ h : State k n → (Fin k → ℝ),
        ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ h ∧
        ∃ B : ℝ → ℝ,
          (∀ c, 0 < c → 0 < B c) ∧
          (∀ c, 0 < c → ∃ q : ℝ, B c < q ∧
            ∃ P : State k n × (Fin k → ℝ) → (Fin k → ℝ),
              ContDiff ℝ ∞ P ∧
              (∀ p i, |q * Real.tanh (P p i)| ≤ q) ∧
              (∀ p, (∀ i, |K p i| ≤ B c) →
                ∀ i, q * Real.tanh (P p i) = K p i)) ∧
          ∀ (u : ℝ → (Fin k → ℝ)) (z : Fin k → ℝ → ℝ),
            IsTargetSolution k n G u z →
            ∃ u₀ : ℝ → (Fin k → ℝ), ∃ x : ℝ → State k n,
              Emulates k n f g K h u u₀ z x ∧
              ∀ c, 0 < c →
                (∀ t, 0 ≤ t → ∀ i, |u t i| ≤ c) →
                (∀ t, 0 ≤ t → ∀ i (j : Fin (n i)), |jet k n z t i j| ≤ c) →
                ∀ t, 0 ≤ t → ∀ i, |K (x t, u t + u₀ t) i| ≤ B c
    := by
  classical
  obtain ⟨T, α, β, hT, hTi, hα, hβ, _, hdrift, hinput⟩ := hlinear
  let K : State k n × (Fin k → ℝ) → (Fin k → ℝ) :=
    fun p => α p.1 + β p.1 (G (T p.1) + p.2)
  let h : State k n → (Fin k → ℝ) := fun x i => T x i ⟨0, hn i⟩
  have hK : ContDiff ℝ ∞ K := smooth_feedback k n T α β G hT hα hβ hG
  have hh : ContDiff ℝ ∞ h := by
    apply contDiff_pi.2
    intro i
    exact contDiff_pi.1 (contDiff_pi.1 hT i) ⟨0, hn i⟩
  let F : State k n × (State k n × ((Fin k → ℝ) × ℝ)) → (Fin k → ℝ) := fun p =>
    let y := p.2.1 + correction k n (T 0 - p.1) p.2.2.2
    α (T.symm y) + β (T.symm y)
      (G p.2.1 + p.2.2.1 + correctionInput k n (T 0 - p.1) p.2.2.2)
  have hF : Continuous F := by
    have ha : Continuous (fun p : State k n × (State k n × ((Fin k → ℝ) × ℝ)) =>
        (T 0 - p.1, p.2.2.2)) :=
      (continuous_const.sub continuous_fst).prodMk continuous_snd.snd.snd
    have hy : Continuous (fun p : State k n × (State k n × ((Fin k → ℝ) × ℝ)) =>
        T.symm (p.2.1 + correction k n (T 0 - p.1) p.2.2.2)) :=
      hTi.continuous.comp (continuous_snd.fst.add ((correction_continuous k n).1.comp ha))
    exact (hα.continuous.comp hy).add ((hβ.continuous.comp hy).clm_apply
      (((hG.continuous.comp continuous_snd.fst).add continuous_snd.snd.fst).add
        ((correction_continuous k n).2.comp ha)))
  have hbounds : ∀ c : ℝ, ∃ C : ℝ, ∀ p,
      ‖p‖ ≤ max c 1 → ‖F p‖ ≤ C := by
    intro c
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : State k n ×
      (State k n × ((Fin k → ℝ) × ℝ))) (max c 1)).exists_bound_of_continuousOn
        hF.continuousOn
    exact ⟨C, fun p hp => hC p (by simpa using hp)⟩
  let C : ℝ → ℝ := fun c => Classical.choose (hbounds c)
  have hC : ∀ c p, ‖p‖ ≤ max c 1 → ‖F p‖ ≤ C c :=
    fun c => Classical.choose_spec (hbounds c)
  let B : ℝ → ℝ := fun c => |C c| + 1
  refine ⟨K, h, hK, hh, B, ?_, ?_, ?_⟩
  · intro c hc
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  · intro c hc
    exact smooth_saturation k n K hK (B c)
      (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
  · intro u z hz
    let a : State k n := T 0 - jet k n z 0
    let y : ℝ → State k n := fun t => jet k n z t + correction k n a t
    let u₀ : ℝ → (Fin k → ℝ) := fun t =>
      G (jet k n z t) - G (y t) + correctionInput k n a t
    let x : ℝ → State k n := fun t => T.symm (y t)
    have hcontrol : ∀ t, G (y t) + (u t + u₀ t) =
        G (jet k n z t) + u t + correctionInput k n a t := by
      intro t
      dsimp [u₀]
      abel
    have hTx : ∀ t, T (x t) = y t := fun t => T.apply_symm_apply _
    refine ⟨u₀, x, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        have hterminal := correction_terminal k n a t ht
        simp [u₀, y, hterminal.1, hterminal.2]
      · simp [x, y, correction_initial, a]
      · intro t ht
        have hy : HasDerivWithinAt y
            (chainDrift k n (y t) + chainInput k n (G (y t) + (u t + u₀ t)))
            (Set.Ici 0) t := by
          rw [hcontrol]
          convert (target_jet_derivative k n G u z hz t ht).add
            (correction_derivative k n a t).hasDerivWithinAt using 1
          funext i j
          dsimp [chainDrift, chainInput, y]
          split_ifs <;> abel
        have hx := ((hTi.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivWithinAt t hy
        have hlin := linearized_feedback k n T α β f g hdrift hinput
          (x t) (G (T (x t)) + (u t + u₀ t))
        have hd : fderiv ℝ T.symm (y t)
            (chainDrift k n (y t) + chainInput k n (G (y t) + (u t + u₀ t))) =
            f (x t) + ∑ j, K (x t, u t + u₀ t) j • g j (x t) := by
          rw [← hTx t, ← hlin]
          exact inverse_derivative k n T hT hTi _ _
        apply hasDerivWithinAt_pi.2
        intro l
        apply hasDerivWithinAt_pi.2
        intro j
        let L : State k n →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj j : (Fin (n l) → ℝ) →L[ℝ] ℝ).comp
            (ContinuousLinearMap.proj l : State k n →L[ℝ] (Fin (n l) → ℝ))
        have hcoord := L.hasFDerivAt.comp_hasDerivWithinAt t hx
        simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          Function.comp_def, x, hd] using hcoord
      · intro t ht i
        have hterminal := (correction_terminal k n a t ht).1
        simp [h, x, y, hterminal, jet]
    · intro c hc hu hzbound t ht i
      have ha : ‖jet k n z 0‖ ≤ c := by
        apply (pi_norm_le_iff_of_nonneg hc.le).2
        intro l
        apply (pi_norm_le_iff_of_nonneg hc.le).2
        intro j
        exact hzbound 0 le_rfl l j
      have hb : ‖jet k n z t‖ ≤ c := by
        apply (pi_norm_le_iff_of_nonneg hc.le).2
        intro l
        apply (pi_norm_le_iff_of_nonneg hc.le).2
        intro j
        exact hzbound t ht l j
      have hu' : ‖u t‖ ≤ c := by
        apply (pi_norm_le_iff_of_nonneg hc.le).2
        intro l
        exact hu t ht l
      have htime : ‖min t 1‖ ≤ (1 : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht zero_le_one)]
        exact min_le_right _ _
      have hp : ‖(jet k n z 0, jet k n z t, u t, min t 1)‖ ≤ max c 1 := by
        simp only [Prod.norm_def]
        exact max_le (ha.trans (le_max_left _ _))
          (max_le (hb.trans (le_max_left _ _))
            (max_le (hu'.trans (le_max_left _ _)) (htime.trans (le_max_right _ _))))
      have hR : correction k n a (min t 1) = correction k n a t ∧
          correctionInput k n a (min t 1) = correctionInput k n a t := by
        by_cases ht1 : t ≤ 1
        · simp [min_eq_left ht1]
        · have ht1' : 1 ≤ t := le_of_not_ge ht1
          rw [min_eq_right ht1']
          have h1 := correction_terminal k n a 1 le_rfl
          have ht' := correction_terminal k n a t ht1'
          exact ⟨h1.1.trans ht'.1.symm, h1.2.trans ht'.2.symm⟩
      have hKF : K (x t, u t + u₀ t) = F (jet k n z 0, jet k n z t, u t, min t 1) := by
        dsimp [K, F, x]
        rw [hR.1, hR.2]
        simp only [Equiv.apply_symm_apply]
        rw [hcontrol]
      have hnorm := hC c _ hp
      rw [← hKF] at hnorm
      exact (norm_le_pi_norm (K (x t, u t + u₀ t)) i).trans
        (hnorm.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

end WantedExt.Biology.FeedbackLinearizableUniversalityWanted
