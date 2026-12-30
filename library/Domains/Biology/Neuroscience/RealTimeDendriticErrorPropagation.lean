/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.NeuronalLeastActionDynamics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Real-time dendritic error propagation

For nonnegative nudging in a finite network with positive time constant, `C²` transfer, locally
integrable signals, measure-filtered inputs and weak rate and error filters, the gradient decay
equation gives a transient correction on a weight-differentiable branch in a nonempty open domain.
The causal boundary condition removes this correction; right differentiability at a free equilibrium
and convergence to a weight-differentiable branch whose outputs equal the target voltages give the
weak and strong nudging limits.

## References

* [W. Senn et al., *A neuronal least-action principle for real-time learning in cortical circuits*
  (Results, Eq. (8), Theorem 1; Methods, “Proving Theorem 1”)][senn2024leastaction]
  (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.RealTimeDendriticErrorPropagationWanted

open MeasureTheory Filter Topology
open scoped ContDiff
open WantedExt.Biology.NeuronalLeastActionWanted

/-- **Weight matrix.**
A real matrix with one row per network neuron and one column per presynaptic neuron, the $m$ input
neurons and the $n$ network neurons indexed separately; it combines the input weights
$W_{\mathrm{in}}$ and the recurrent weights $W_{\mathrm{net}}$ column-wise. -/
abbrev Weights (n m : ℕ) := Matrix (Fin n) (Fin m ⊕ Fin n) ℝ

/-- **Network at given weights and nudging.**
For a network $M$, a nudging strength $\beta$ and a weight matrix $W$, the network whose input
weights are the input columns of $W$, whose recurrent weights are its network columns and whose
nudging strength is $\beta$; the transfer function, time constant, output neurons, input voltages
and target voltages are those of $M$. -/
def networkAt {n m : ℕ} (M : Network n m) (β : ℝ) (W : Weights n m) : Network n m :=
  { M with
    inputWeights := fun i j => W i (Sum.inl j)
    recurrentWeights := fun i j => W i (Sum.inr j)
    beta := β }

/-- **Presynaptic rates.**
For a network with transfer function $\rho$, network voltages $v$ and a time $t$, the vector of
low-pass filtered presynaptic rates $\bar r$: entry $\rho(u_{\mathrm{in},j}(t))$ for input neuron
$j$ and entry $\rho(v_j)$ for network neuron $j$. -/
def presynapticRate {n m : ℕ} (M : Network n m) (v : Fin n → ℝ)
    (t : ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun j => M.transfer (M.inputVoltage t j)) (fun j => M.transfer (v j))

/-- **Local plasticity update.**
For network voltages $v$ at time $t$, the matrix $\bar e\,\bar r^{\mathsf T}$ with entries
$\bar e_i\,\bar r_j$. Here $\bar e_i = v_i - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_i -
(W_{\mathrm{net}}\,\rho(v))_i$ is the somato-dendritic mismatch error of network neuron $i$, and
$\bar r_j$ is the presynaptic rate of input or network neuron $j$. The plasticity rule
$\dot W = \eta\,\bar e\,\bar r^{\mathsf T}$ is its multiple by the learning rate $\eta$. -/
noncomputable def localUpdate {n m : ℕ} (M : Network n m) (v : Fin n → ℝ)
    (t : ℝ) : Weights n m :=
  fun i j => mismatch M t v i * presynapticRate M v t j

/-- **Output cost.**
For target voltages $u^*$, output neurons $O$, network voltages $v$ and a time $t$, the cost
$C = \tfrac12 \sum_{o \in O} \big(u^*_o(t) - v_o\big)^2$. -/
noncomputable def outputCost {n m : ℕ} (M : Network n m) (t : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  (∑ i ∈ M.outputs, (M.targetVoltage t i - v i) ^ 2) / 2

/-- **Partial derivative in one weight.**
For a real function $f$ of the weight matrix, a weight matrix $W$, a network neuron $i$ and an input
or network neuron $j$, the Fréchet derivative of $f$ at $W$ applied to the matrix with $1$ in entry
$(i, j)$ and $0$ elsewhere, that is $\partial f/\partial W_{ij}$; by convention it is $0$ when $f$
is not differentiable at $W$. Composing an objective with the voltage response before applying this
definition gives a total derivative. -/
noncomputable def weightDerivative {n m : ℕ} (f : Weights n m → ℝ)
    (W : Weights n m) (i : Fin n) (j : Fin m ⊕ Fin n) : ℝ :=
  fderiv ℝ f W (Matrix.single i j 1)

/-- **Filtered input.**
For $\tau \in \mathbb{R}$, a pair of measures $(\mu_1, \mu_2)$ on $\mathbb{R}$ (the input encoded as
the difference $\mu_1 - \mu_2$, so that it may contain Dirac masses) and
$r : \mathbb{R} \to \mathbb{R}$, the statement that $r$ is locally integrable, that for every $t$
the function $s \mapsto e^{-(t-s)/\tau}$ is integrable on $(-\infty, t]$ for $\mu_1$ and for
$\mu_2$, and that for every $t$, $r(t) = \frac{1}{\tau}\big(\int_{(-\infty, t]}
e^{-(t-s)/\tau}\,d\mu_1(s) - \int_{(-\infty, t]} e^{-(t-s)/\tau}\,d\mu_2(s)\big)$. The closed
interval fixes the right-continuous convention at atoms. -/
def IsFilteredInput (tau : ℝ) (μ : Measure ℝ × Measure ℝ) (r : ℝ → ℝ) : Prop :=
  LocallyIntegrable r ∧
  (∀ t, IntegrableOn (fun s => Real.exp (-(t - s) / tau)) (Set.Iic t) μ.1 ∧
    IntegrableOn (fun s => Real.exp (-(t - s) / tau)) (Set.Iic t) μ.2) ∧
  ∀ t, r t = ((∫ s in Set.Iic t, Real.exp (-(t - s) / tau) ∂μ.1) -
    (∫ s in Set.Iic t, Real.exp (-(t - s) / tau) ∂μ.2)) / tau

/-- **Weak voltage dynamics.**
For a network with input weights $W_{\mathrm{in}}$, recurrent weights $W_{\mathrm{net}}$ and time
constant $\tau$, input rates given as differences of measures $\mu_{j,1} - \mu_{j,2}$, functionals
$r_{\mathrm{net},j}$ and $e_i$ on test functions (independent of $u$), and a voltage path $u$: the
statement that for every network neuron $i$ and every infinitely differentiable, compactly supported
$\varphi$, $-\tau \int u_i\,\varphi'\,dt = -\int u_i\,\varphi\,dt + \sum_j
W_{\mathrm{in},ij}\big(\int \varphi\,d\mu_{j,1} - \int \varphi\,d\mu_{j,2}\big) + \sum_j
W_{\mathrm{net},ij}\,r_{\mathrm{net},j}(\varphi) + e_i(\varphi)$, the weak form of $\tau\dot u =
-u + W_{\mathrm{in}} r_{\mathrm{in}} + W_{\mathrm{net}} r_{\mathrm{net}} + e$. By convention the
integral of a non-integrable function is $0$. -/
def WeakVoltageDynamics {n m : ℕ} (M : Network n m) (μ : Fin m → Measure ℝ × Measure ℝ)
    (rNet e : Fin n → (ℝ → ℝ) → ℝ) (u : ℝ → Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -M.tau * (∫ t, u t i * deriv φ t) =
      -(∫ t, u t i * φ t) +
      (∑ j, M.inputWeights i j * ((∫ t, φ t ∂(μ j).1) - (∫ t, φ t ∂(μ j).2))) +
      (∑ j, M.recurrentWeights i j * rNet j φ) + e i φ

open Set
open scoped Matrix.Norms.Elementwise

-- Pair a cumulative integral with a test derivative; the closed endpoint includes atoms of μ.
private theorem primitive_pairing {μ : Measure ℝ} [SFinite μ] {q φ : ℝ → ℝ}
    (hq : Integrable q μ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => (∫ s in Iic t, q s ∂μ) * deriv φ t) ∧
    (∫ t, (∫ s in Iic t, q s ∂μ) * deriv φ t) = -(∫ s, q s * φ s ∂μ) := by
  have hd : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  let F (p : ℝ × ℝ) := if p.1 ≤ p.2 then q p.1 * deriv φ p.2 else 0
  have hi : Integrable F (μ.prod volume) := (hq.mul_prod hd).indicator
    (measurableSet_le measurable_fst measurable_snd)
  have hs := integral_integral_swap (f := fun s t => F (s, t)) hi
  have hleft (s : ℝ) : (∫ t, F (s, t)) = -(q s * φ s) := by
    change (∫ t, (Ici s).indicator (fun t => q s * deriv φ t) t) = _
    rw [integral_indicator measurableSet_Ici, integral_const_mul, integral_Ici_eq_integral_Ioi,
      hc.integral_Ioi_deriv_eq hφ, mul_neg]
  have hright (t : ℝ) : (∫ s, F (s, t) ∂μ) = (∫ s in Iic t, q s ∂μ) * deriv φ t := by
    change (∫ s, (Iic t).indicator (fun s => q s * deriv φ t) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic, integral_mul_const]
  exact ⟨hi.integral_prod_right.congr (.of_forall hright),
    by simpa only [hleft, hright, integral_neg] using hs.symm⟩

private theorem window_integrable {μ : Measure ℝ} {τ : ℝ}
    (h : ∀ t, IntegrableOn (fun s => Real.exp (-(t - s) / τ)) (Iic t) μ) (b : ℝ) :
    Integrable ((Iic b).indicator (fun s => Real.exp (s / τ))) μ := by
  apply (integrable_indicator_iff measurableSet_Iic).2
  exact ((h b).const_mul (Real.exp (b / τ))).congr (.of_forall fun s => by
    dsimp
    rw [← Real.exp_add]
    congr 1
    ring)

private theorem locallyFinite_of_kernel {μ : Measure ℝ} {τ : ℝ}
    (h : ∀ t, IntegrableOn (fun s => Real.exp (-(t - s) / τ)) (Iic t) μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  let c := Real.exp (x / τ) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hx : c < Real.exp (x / τ) := by dsimp [c]; linarith [Real.exp_pos (x / τ)]
  refine ⟨_, ?_, (window_integrable h (x + 1)).measure_ge_lt_top hc⟩
  have hcont : Continuous (fun s : ℝ => Real.exp (s / τ)) := by fun_prop
  filter_upwards [gt_mem_nhds (show x < x + 1 by linarith),
    (hcont.continuousAt (x := x)).tendsto (lt_mem_nhds hx)] with s hs hs'
  change c ≤ (Iic (x + 1)).indicator _ s
  rw [indicator_of_mem hs.le]
  exact hs'.le

private noncomputable def kernelPath (μ : Measure ℝ) (τ t : ℝ) : ℝ :=
  ∫ s in Iic t, Real.exp (-(t - s) / τ) ∂μ

private theorem kernel_pairing {μ : Measure ℝ} {τ : ℝ}
    (h : ∀ t, IntegrableOn (fun s => Real.exp (-(t - s) / τ)) (Iic t) μ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    let f := fun t => kernelPath μ τ t * (φ t / τ - deriv φ t)
    Integrable f ∧ (∫ t, f t) = ∫ s, φ s ∂μ := by
  let instLocallyFinite : IsLocallyFiniteMeasure μ := locallyFinite_of_kernel h
  obtain ⟨b, hb⟩ := hc.bddAbove
  -- Only the past up to the upper end of the test support enters the integral.
  let q := (Iic b).indicator (fun s => Real.exp (s / τ))
  let ψ := fun t => Real.exp (-(t / τ)) * φ t
  have hψ : ContDiff ℝ 1 ψ := by dsimp [ψ]; fun_prop
  have hcψ : HasCompactSupport ψ := hc.mul_left
  have hD (t : ℝ) : deriv ψ t = Real.exp (-(t / τ)) * (deriv φ t - φ t / τ) := by
    have hd := (((hasDerivAt_id t).div_const τ).neg.exp).fun_mul
      ((hφ.differentiable one_ne_zero t).hasDerivAt)
    exact hd.deriv.trans (by dsimp; ring)
  have hpair := primitive_pairing (q := q) (window_integrable h b) hψ hcψ
  have hF (t : ℝ) : kernelPath μ τ t * (φ t / τ - deriv φ t) =
      -((∫ s in Iic t, q s ∂μ) * deriv ψ t) := by
    rw [hD]
    by_cases ht : t ≤ b
    · have hk : kernelPath μ τ t = (∫ s in Iic t, q s ∂μ) * Real.exp (-(t / τ)) := by
        rw [kernelPath, ← integral_mul_const]
        apply setIntegral_congr_fun measurableSet_Iic
        intro s hs
        change Real.exp _ = q s * Real.exp _
        rw [show q s = Real.exp (s / τ) from indicator_of_mem (hs.trans ht) _, ← Real.exp_add]
        congr 1
        ring
      rw [hk]
      ring
    · have hn : t ∉ tsupport φ := fun hm => ht (hb hm)
      rw [image_eq_zero_of_notMem_tsupport hn,
        image_eq_zero_of_notMem_tsupport (fun hm => hn (tsupport_deriv_subset hm))]
      ring
  have hqψ (s : ℝ) : q s * ψ s = φ s := by
    by_cases hs : s ≤ b
    · rw [show q s = Real.exp (s / τ) from indicator_of_mem hs _]
      simp [ψ, ← mul_assoc, ← Real.exp_add]
    · have hn : φ s = 0 := image_eq_zero_of_notMem_tsupport fun hm => hs (hb hm)
      simp [ψ, hn]
  constructor
  · exact hpair.1.neg.congr (.of_forall fun t => (hF t).symm)
  · simp only [hF, integral_neg, hpair.2, neg_neg, hqψ]

private theorem input_pairing {μ : Measure ℝ × Measure ℝ} {τ : ℝ} (hτ : 0 < τ)
    {f φ : ℝ → ℝ} (hf : IsFilteredInput τ μ f) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    (∫ t, f t * (φ t - τ * deriv φ t)) = (∫ t, φ t ∂μ.1) - ∫ t, φ t ∂μ.2 := by
  have h₁ := kernel_pairing (fun t => (hf.2.1 t).1) hφ hc
  have h₂ := kernel_pairing (fun t => (hf.2.1 t).2) hφ hc
  rw [← h₁.2, ← h₂.2, ← integral_sub h₁.1 h₂.1]
  apply integral_congr_ae (.of_forall fun t => ?_)
  rw [hf.2.2]
  change (_ - _) / τ * _ = kernelPath μ.1 τ t * _ - kernelPath μ.2 τ t * _
  unfold kernelPath
  field_simp

private theorem pair_parts {τ : ℝ} {f φ : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ t, f t * (φ t - τ * deriv φ t)) =
      (∫ t, f t * φ t) - τ * ∫ t, f t * deriv φ t := by
  have h₁ : Integrable (fun t => f t * φ t) :=
    hf.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have h₂ : Integrable (fun t => f t * deriv φ t) :=
    hf.integrable_smul_right_of_hasCompactSupport (hφ.continuous_deriv le_rfl) hc.deriv
  rw [← integral_const_mul, ← integral_sub h₁ (h₂.const_mul τ)]
  exact integral_congr_ae (.of_forall fun t => by dsimp; ring)

private theorem pair_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ → ℝ)
    {χ : ℝ → ℝ} (hi : ∀ j, Integrable (fun t => f j t * χ t)) :
    (∫ t, (∑ j, w j * f j t) * χ t) = ∑ j, w j * ∫ t, f j t * χ t := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (w j))]
  simp_rw [integral_const_mul]

private theorem weak_voltage {n m : ℕ} (M : Network n m) {μ r e u}
    (hτ : 0 < M.tau) (hin : ∀ j, IsFilteredInput M.tau (μ j)
      (fun t => M.transfer (M.inputVoltage t j)))
    (hu : ∀ i, LocallyIntegrable (fun t => u t i) ∧
      LocallyIntegrable (fun t => M.transfer (u t i)))
    (hr : ∀ j φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → r j φ =
      (∫ t, M.transfer (u t j) * φ t) - M.tau * ∫ t, M.transfer (u t j) * deriv φ t)
    (he : ∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → e i φ =
      (∫ t, mismatch M t (u t) i * φ t) - M.tau * ∫ t, mismatch M t (u t) i * deriv φ t) :
    WeakVoltageDynamics M μ r e u := by
  intro i φ hφ hc
  have h₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let χ := fun t => φ t - M.tau * deriv φ t
  have hχ : Continuous χ := hφ.continuous.sub (continuous_const.mul (h₁.continuous_deriv le_rfl))
  have hcχ : HasCompactSupport χ := hc.sub (hc.deriv.mul_left (f := fun _ => M.tau))
  let a : Fin m → ℝ → ℝ := fun j t => M.transfer (M.inputVoltage t j)
  let b : Fin n → ℝ → ℝ := fun j t => M.transfer (u t j)
  have hsum {ι : Type} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ → ℝ)
      (hf : ∀ j, LocallyIntegrable (f j)) : LocallyIntegrable (fun t => ∑ j, w j * f j t) :=
    locallyIntegrable_finsetSum _ fun j _ => (hf j).continuous_smul (continuous_const (y := w j))
  have ha := hsum (M.inputWeights i) a (fun j => (hin j).1)
  have hb := hsum (M.recurrentWeights i) b (fun j => (hu j).2)
  have hm : LocallyIntegrable (fun t => mismatch M t (u t) i) := (hu i).1.sub (ha.add hb)
  have hI {f : ℝ → ℝ} (hf : LocallyIntegrable f) : Integrable (fun t => f t * χ t) :=
    hf.integrable_smul_right_of_hasCompactSupport hχ hcχ
  have herr := (he i φ hφ hc).trans (pair_parts hm h₁ hc).symm
  change e i φ = ∫ t, (u t i - ((∑ j, M.inputWeights i j * a j t) +
    ∑ j, M.recurrentWeights i j * b j t)) * χ t at herr
  simp_rw [sub_mul, add_mul] at herr
  rw [integral_sub (hI (hu i).1) ((hI ha).fun_add (hI hb)), integral_add (hI ha) (hI hb),
    pair_sum _ a (fun j => hI (hin j).1), pair_sum _ b (fun j => hI (hu j).2)] at herr
  have hA j : (∫ t, a j t * χ t) = _ := input_pairing hτ (hin j) h₁ hc
  have hB j : (∫ t, b j t * χ t) = r j φ := (pair_parts (hu j).2 h₁ hc).trans (hr j φ hφ hc).symm
  simp only [hA, hB] at herr
  rw [show (∫ t, u t i * χ t) = _ from pair_parts (τ := M.tau) (hu i).1 h₁ hc] at herr
  linarith

variable {n m : ℕ}

private noncomputable def voltageDiff (M : Network n m) (W : Weights n m)
    (v d : Fin n → ℝ) (i : Fin n) : ℝ :=
  d i - ∑ k, W i (.inr k) * (deriv M.transfer (v k) * d k)

private noncomputable def adjointDiff (M : Network n m) (W : Weights n m)
    (v z : Fin n → ℝ) (i : Fin n) : ℝ :=
  z i - deriv M.transfer (v i) * ∑ k, W k (.inr i) * z k

private theorem transpose_pairing (M : Network n m) (W : Weights n m) (v z d : Fin n → ℝ) :
    ∑ k, z k * voltageDiff M W v d k = ∑ k, adjointDiff M W v z k * d k := by
  simp only [voltageDiff, adjointDiff, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem mismatch_curve (M : Network n m) {β t x : ℝ} {P : ℝ → Weights n m}
    {v : ℝ → Fin n → ℝ} {D : Weights n m} {d : Fin n → ℝ} (hρ : Differentiable ℝ M.transfer)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (D i j) x)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (d i) x) (i : Fin n) :
    HasDerivAt (fun s => mismatch (networkAt M β (P s)) t (v s) i)
      (voltageDiff M (P x) (v x) d i - D.mulVec (presynapticRate M (v x) t) i) x := by
  have hin j := (hP i (.inl j)).mul_const (M.transfer (M.inputVoltage t j))
  have hnet j := (hP i (.inr j)).fun_mul ((hρ (v x j)).hasDerivAt.comp x (hv j))
  refine ((hv i).fun_sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hin j)).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hnet j)))).congr_deriv ?_
  simp only [voltageDiff, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, presynapticRate,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Finset.sum_add_distrib]
  ring

private theorem cost_curve (M : Network n m) {t x : ℝ} {v : ℝ → Fin n → ℝ} {d : Fin n → ℝ}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (d i) x) :
    HasDerivAt (fun s => outputCost M t (v s)) (-(∑ i, targetError M t (v x) i * d i)) x := by
  have h i := (((hv i).const_sub (M.targetVoltage t i)).fun_pow 2)
  refine ((HasDerivAt.fun_sum (u := M.outputs) (fun j _ => h j)).div_const 2).congr_deriv ?_
  simp only [targetError, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem energy_curve (M : Network n m) {β t x : ℝ} {P : ℝ → Weights n m}
    {v : ℝ → Fin n → ℝ} {D : Weights n m} {d : Fin n → ℝ} (hρ : Differentiable ℝ M.transfer)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (D i j) x)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (d i) x) :
    let e := mismatch (networkAt M β (P x)) t (v x)
    HasDerivAt (fun s => lagrangian (networkAt M β (P s)) t (v s))
      ((∑ k, (adjointDiff M (P x) (v x) e k - β * targetError M t (v x) k) * d k) -
        ∑ k, e k * D.mulVec (presynapticRate M (v x) t) k) x := by
  let e := mismatch (networkAt M β (P x)) t (v x)
  have h i := (mismatch_curve (β := β) (t := t) M hρ hP hv i).fun_pow 2
  have hc := (cost_curve (t := t) M hv).const_mul β
  have hh := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).div_const 2).fun_add hc
  have eqL s : lagrangian (networkAt M β (P s)) t (v s) =
      (∑ i, mismatch (networkAt M β (P s)) t (v s) i ^ 2) / 2 + β * outputCost M t (v s) := by
    unfold lagrangian outputCost networkAt
    dsimp
    ring
  simp_rw [eqL]
  apply hh.congr_deriv
  change (∑ i, _ * _ * _) / 2 + β * _ = _
  have hs : (∑ i, (2 : ℝ) * e i ^ (2 - 1) * (voltageDiff M (P x) (v x) d i -
      D.mulVec (presynapticRate M (v x) t) i)) / 2 =
      (∑ i, e i * voltageDiff M (P x) (v x) d i) -
      ∑ i, e i * D.mulVec (presynapticRate M (v x) t) i := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  dsimp only [e] at hs
  push_cast
  rw [hs, transpose_pairing]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_neg, mul_assoc]
  ring

private theorem coordinate_gradient (M : Network n m) (hρ : Differentiable ℝ M.transfer)
    (β : ℝ) (W : Weights n m) (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    gradient (networkAt M β W) u t i = errorResidual (networkAt M β W) u t i := by
  have h := energy_curve (P := fun _ => W) (D := 0) (β := β) (t := t) M hρ
    (fun k j => hasDerivAt_const _ (W k j)) (hasDerivAt_pi.mp (hasDerivAt_update (u t) i (u t i)))
  change deriv _ _ = adjointDiff M W (u t) (mismatch (networkAt M β W) t (u t)) i -
    β * targetError M t (u t) i
  simpa [Pi.single_apply, mul_ite] using h.deriv

private theorem weight_line (W D : Weights n m) (i : Fin n) (j : Fin m ⊕ Fin n) :
    HasDerivAt (fun s : ℝ => (W + s • D) i j) (D i j) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D i j)).const_add (W i j)

private theorem single_pair (z : Fin n → ℝ) (r : Fin m ⊕ Fin n → ℝ) (i : Fin n)
    (j : Fin m ⊕ Fin n) : (∑ k, z k * (Matrix.single i j 1).mulVec r k) = z i * r j := by
  simp [Matrix.single_mulVec_eq, Pi.single_apply, mul_ite]

private theorem weight_chain (M : Network n m) (hρ : Differentiable ℝ M.transfer)
    (β t : ℝ) {v : Weights n m → Fin n → ℝ} {W : Weights n m} (hv : DifferentiableAt ℝ v W)
    (i : Fin n) (j : Fin m ⊕ Fin n) :
    weightDerivative (fun V => lagrangian (networkAt M β V) t (v V)) W i j =
      (∑ k, errorResidual (networkAt M β W) (fun _ => v W) t k *
        (fderiv ℝ v W (Matrix.single i j 1)) k) - localUpdate (networkAt M β W) (v W) t i j := by
  let D : Weights n m := Matrix.single i j 1
  have h := energy_curve (β := β) (t := t) M hρ (weight_line W D)
    (hasDerivAt_pi.mp (hv.hasFDerivAt.hasLineDerivAt D))
  have hL : DifferentiableAt ℝ (fun V => lagrangian (networkAt M β V) t (v V)) W := by
    unfold lagrangian mismatch filteredDrive networkAt Matrix.mulVec dotProduct
    dsimp
    fun_prop
  have heq := HasDerivAt.unique (hL.hasFDerivAt.hasLineDerivAt D) h
  simp only [zero_smul, add_zero, D, single_pair] at heq
  exact heq

private theorem free_response (M : Network n m) (hρ : Differentiable ℝ M.transfer)
    {Ω : Set (Weights n m)} (hΩ : IsOpen Ω) {W : Weights n m} (hW : W ∈ Ω)
    (t : ℝ) {v : Weights n m → Fin n → ℝ} (hv : DifferentiableAt ℝ v W)
    (hf : ∀ V ∈ Ω, ∀ k, mismatch (networkAt M 0 V) t (v V) k = 0)
    (D : Weights n m) (k : Fin n) :
    voltageDiff M W (v W) (fderiv ℝ v W D) k = D.mulVec (presynapticRate M (v W) t) k := by
  have h := mismatch_curve (β := 0) (t := t) M hρ (weight_line W D)
    (hasDerivAt_pi.mp (hv.hasFDerivAt.hasLineDerivAt D)) k
  have hn : ∀ᶠ s : ℝ in 𝓝 0, W + s • D ∈ Ω :=
    (HasDerivAt.continuousAt ((hasFDerivAt_id (𝕜 := ℝ) W).hasLineDerivAt D)).tendsto
      (hΩ.mem_nhds (by simpa using hW))
  have hz := h.congr_of_eventuallyEq (f₁ := fun _ => 0) (hn.mono fun s hs => (hf _ hs k).symm)
  have heq := sub_eq_zero.mp (hz.unique (hasDerivAt_const 0 0))
  simp only [zero_smul, add_zero] at heq
  exact heq

private theorem cost_weights (M : Network n m) (t : ℝ) {v : Weights n m → Fin n → ℝ}
    {W : Weights n m} (hv : DifferentiableAt ℝ v W) (i : Fin n) (j : Fin m ⊕ Fin n) :
    -weightDerivative (fun V => outputCost M t (v V)) W i j =
      ∑ k, targetError M t (v W) k * (fderiv ℝ v W (Matrix.single i j 1)) k := by
  let D : Weights n m := Matrix.single i j 1
  have h := cost_curve (t := t) M (hasDerivAt_pi.mp (hv.hasFDerivAt.hasLineDerivAt D))
  have hc : DifferentiableAt ℝ (fun V => outputCost M t (v V)) W := by
    unfold outputCost
    fun_prop
  have heq := HasDerivAt.unique (hc.hasFDerivAt.hasLineDerivAt D) h
  simp only [zero_smul, add_zero] at heq
  exact neg_eq_iff_eq_neg.mpr heq

private theorem integrating_factor {τ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (-g t / τ) t) (t s : ℝ) :
    Real.exp (t / τ) * g t = Real.exp (s / τ) * g s := by
  have h (x : ℝ) : HasDerivAt (fun y => Real.exp (y / τ) * g y) 0 x := by
    apply ((((hasDerivAt_id x).div_const τ).exp).fun_mul (hg x)).congr_deriv
    dsimp
    ring
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t s

private theorem transient {τ : ℝ} {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (-g t / τ) t)
    (s t : ℝ) : g t = g s * Real.exp (-(t - s) / τ) := by
  apply mul_left_cancel₀ (Real.exp_ne_zero (t / τ))
  rw [integrating_factor hg t s, mul_left_comm, ← Real.exp_add, mul_comm (Real.exp _)]
  congr 2
  ring

private theorem causal_zero {τ : ℝ} {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (-g t / τ) t)
    (hb : Tendsto (fun t => Real.exp (t / τ) * g t) atBot (𝓝 0)) (t : ℝ) : g t = 0 := by
  have h := hb.congr (fun s => integrating_factor hg s t)
  exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)).resolve_left
    (Real.exp_ne_zero _)

private theorem clamped_hidden (M : Network n m) (hρ : ContDiff ℝ 2 M.transfer)
    (W : Weights n m) (t : ℝ) {v : ℝ → Fin n → ℝ} {c : Fin n → ℝ}
    (hv : Tendsto v atTop (𝓝 c)) (k : Fin n) (hk : k ∉ M.outputs)
    (h : ∀ β, 0 ≤ β → adjointDiff M W (v β) (mismatch (networkAt M 0 W) t (v β)) k =
      β * targetError M t (v β) k) :
    adjointDiff M W c (mismatch (networkAt M 0 W) t c) k = 0 := by
  have hder := hρ.continuous_deriv (by norm_num)
  have htr := hρ.continuous
  have hc : Continuous (fun y => adjointDiff M W y (mismatch (networkAt M 0 W) t y) k) := by
    unfold adjointDiff mismatch filteredDrive networkAt Matrix.mulVec dotProduct
    dsimp
    fun_prop
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hv)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  simpa [hk, targetError] using (h β hβ).symm

private theorem clamped_output {Ω : Set (Weights n m)} (hΩ : IsOpen Ω)
    {W : Weights n m} (hW : W ∈ Ω) {v : Weights n m → Fin n → ℝ}
    (hv : DifferentiableAt ℝ v W) (k : Fin n) {c : ℝ} (hc : ∀ V ∈ Ω, v V k = c)
    (D : Weights n m) : (fderiv ℝ v W D) k = 0 := by
  have h := hasDerivAt_pi.mp (hv.hasFDerivAt.hasLineDerivAt D) k
  have hn : ∀ᶠ s : ℝ in 𝓝 0, W + s • D ∈ Ω :=
    (HasDerivAt.continuousAt ((hasFDerivAt_id (𝕜 := ℝ) W).hasLineDerivAt D)).tendsto
      (hΩ.mem_nhds (by simpa using hW))
  exact (h.congr_of_eventuallyEq (f₁ := fun _ => c) (hn.mono fun s hs => (hc _ hs).symm)).unique
    (hasDerivAt_const 0 c)

private theorem rate_continuous (M : Network n m) (hρ : Continuous M.transfer)
    (t : ℝ) (j : Fin m ⊕ Fin n) : Continuous (fun y => presynapticRate M y t j) := by
  cases j with
  | inl j => exact continuous_const
  | inr j => exact hρ.comp (continuous_apply j)

private theorem clamped_update (M : Network n m) (hρ : Differentiable ℝ M.transfer)
    (W : Weights n m) (t : ℝ) {v : ℝ → Fin n → ℝ} {c : Weights n m → Fin n → ℝ}
    (hv : Tendsto v atTop (𝓝 (c W))) (hc : DifferentiableAt ℝ c W)
    (hh : ∀ k, k ∉ M.outputs → errorResidual (networkAt M 0 W) (fun _ => c W) t k = 0)
    (ho : ∀ k, k ∈ M.outputs → ∀ D, (fderiv ℝ c W D) k = 0)
    (i : Fin n) (j : Fin m ⊕ Fin n) :
    Tendsto (fun β => localUpdate (networkAt M β W) (v β) t i j) atTop
      (𝓝 (-weightDerivative (fun V => lagrangian (networkAt M 0 V) t (c V)) W i j)) := by
  have he := weight_chain M hρ 0 t hc i j
  have hs (k : Fin n) : errorResidual (networkAt M 0 W) (fun _ => c W) t k *
      (fderiv ℝ c W (Matrix.single i j 1)) k = 0 := by
    by_cases h : k ∈ M.outputs
    · rw [ho k h, mul_zero]
    · rw [hh k h, zero_mul]
  simp only [hs, Finset.sum_const_zero, zero_sub] at he
  rw [he, neg_neg]
  have htr := hρ.continuous
  have hm : Continuous (fun y => mismatch (networkAt M 0 W) t y i) := by
    unfold mismatch filteredDrive networkAt Matrix.mulVec dotProduct
    dsimp
    fun_prop
  exact ((hm.mul (rate_continuous M htr t j)).continuousAt.tendsto.comp hv)

private theorem scaled_adjoint (M : Network n m) (hρ : ContDiff ℝ 2 M.transfer)
    (W : Weights n m) (t : ℝ) {v e : ℝ → Fin n → ℝ} {z : Fin n → ℝ}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (v 0)))
    (hz : ∀ k, Tendsto (fun β => β⁻¹ * e β k) (𝓝[>] 0) (𝓝 (z k)))
    (h : ∀ β, 0 < β → ∀ k, adjointDiff M W (v β) (e β) k = β * targetError M t (v β) k)
    (k : Fin n) : adjointDiff M W (v 0) z k = targetError M t (v 0) k := by
  let q := fun β k => β⁻¹ * e β k
  have heq (β : ℝ) (hβ : 0 < β) : adjointDiff M W (v β) (q β) k = targetError M t (v β) k := by
    have ha := h β hβ k
    have hs : (∑ l, W l (.inr k) * q β l) = β⁻¹ * ∑ l, W l (.inr k) * e β l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by dsimp [q]; ring
    unfold adjointDiff at ha ⊢
    rw [hs]
    dsimp only [q]
    calc
      _ = β⁻¹ * (e β k - deriv M.transfer (v β k) * ∑ l, W l (.inr k) * e β l) := by ring
      _ = _ := by rw [ha, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  have hlim : Tendsto (fun β => adjointDiff M W (v β) (q β) k) (𝓝[>] 0)
      (𝓝 (adjointDiff M W (v 0) z k)) := by
    apply (hz k).sub
    apply ((hρ.continuous_deriv (by norm_num)).continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hv)).mul
    exact tendsto_finsetSum _ fun l _ => (hz l).const_mul _
  have htar : Continuous (fun y => targetError M t y k) := by
    by_cases hk : k ∈ M.outputs
    · simp only [targetError, hk, ↓reduceIte]
      fun_prop
    · simp only [targetError, hk, ↓reduceIte]
      exact continuous_const
  apply tendsto_nhds_unique hlim ((htar.continuousAt.tendsto.comp hv).congr' ?_)
  exact eventually_mem_nhdsWithin.mono fun β hβ => (heq β hβ).symm

private theorem weak_update (M : Network n m) (hρ : ContDiff ℝ 2 M.transfer)
    {Ω : Set (Weights n m)} (hΩ : IsOpen Ω) {W : Weights n m} (hW : W ∈ Ω) (t : ℝ)
    (u : ℝ → Weights n m → Fin n → ℝ) (hW₀ : DifferentiableAt ℝ (u 0) W)
    (hf : ∀ V ∈ Ω, ∀ k, mismatch (networkAt M 0 V) t (u 0 V) k = 0)
    (hu : DifferentiableWithinAt ℝ (fun β => u β W) (Ici 0) 0)
    (hg : ∀ β, 0 < β → ∀ k, errorResidual (networkAt M β W) (fun _ => u β W) t k = 0)
    (i : Fin n) (j : Fin m ⊕ Fin n) :
    Tendsto (fun β => β⁻¹ * localUpdate (networkAt M β W) (u β W) t i j) (𝓝[>] 0)
      (𝓝 (-weightDerivative (fun V => outputCost M t (u 0 V)) W i j)) := by
  let v := fun β => u β W
  let e := fun β => mismatch (networkAt M 0 W) t (v β)
  -- The free mismatch is zero, so its right derivative is the limit of the scaled mismatch.
  let z := fun k => derivWithin (fun β => e β k) (Ici 0) 0
  have ht := hρ.differentiable (by norm_num)
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := hu.continuousWithinAt.mono Ioi_subset_Ici_self
  have hz (k : Fin n) : Tendsto (fun β => β⁻¹ * e β k) (𝓝[>] 0) (𝓝 (z k)) := by
    have hd : DifferentiableAt ℝ (fun y => mismatch (networkAt M 0 W) t y k) (v 0) := by
      unfold mismatch filteredDrive networkAt Matrix.mulVec dotProduct
      dsimp
      fun_prop
    have h : DifferentiableWithinAt ℝ (fun β => e β k) (Ici 0) 0 :=
      hd.comp_differentiableWithinAt 0 hu
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).mp
      (h.hasDerivWithinAt.mono Ioi_subset_Ici_self)
    have he₀ : e 0 k = 0 := hf W hW k
    exact hs.congr (fun β => by simp [slope_def_field, he₀, div_eq_inv_mul])
  have ha (k : Fin n) : adjointDiff M W (v 0) z k = targetError M t (v 0) k :=
    scaled_adjoint M hρ W t hv hz (fun β hβ l => sub_eq_zero.mp (hg β hβ l)) k
  let D : Weights n m := Matrix.single i j 1
  let d := fderiv ℝ (u 0) W D
  have hJ (k : Fin n) : voltageDiff M W (v 0) d k = D.mulVec (presynapticRate M (v 0) t) k :=
    free_response M ht hΩ hW t hW₀ hf D k
  -- Pair the scaled stationary equation with the weight derivative of the free equilibrium.
  have hp := transpose_pairing M W (v 0) z d
  simp only [hJ, ha] at hp
  rw [show D = Matrix.single i j 1 from rfl, single_pair] at hp
  have hcost := cost_weights M t hW₀ i j
  rw [hcost, ← hp]
  have hl := (hz i).mul ((rate_continuous M hρ.continuous t j).continuousAt.tendsto.comp hv)
  exact hl.congr (fun β => mul_assoc _ _ _)

-- The frozen statement retains `hNonempty` and `hTarget`; neither is needed by the proof.
set_option linter.unusedVariables.funArgs false in
/-- **Real-time dendritic error propagation (rt-DeEP) as gradient descent.** A finite network
with a positive time constant `tau` may have arbitrary recurrent connectivity. On a nonempty open
weight domain, let `u β W t` be a chosen
instantaneous voltage-response branch, differentiable in weights. The transfer function is
`C²` in voltage. The free branch solves `u = W * bar r`; the response is right-differentiable
in nudging at zero and converges at infinite nudging to a weight-differentiable branch whose
output voltages equal the targets. These explicit branch and limit hypotheses make the total
derivatives and the free and clamped objectives in the source precise; uniqueness of a global
recurrent network map is not asserted.

The least-action error dynamics are expressed using the prerequisite voltage gradient:
`dot g = -g / tau`. No prerequisite wanted theorem is assumed. At finite reference time `t₀`,
`g_i(t) = g_i(t₀) * exp (-(t - t₀) / tau)`, and the local update equals minus the total
Lagrangian derivative plus the contraction of this residual with the weight-response
Jacobian. This finite-time correction is not stated in the source; it combines the source's
Eq. (28) with the solution of its Euler–Lagrange equation. Initialization at negative infinity is
the causal boundary condition
`exp (t / tau) * g_i(t) → 0`. It removes the transient and gives the error recursion and,
for every nonnegative nudging strength, `bar e * bar rᵀ = -dL/dW`. Multiplication by a learning
rate `eta` therefore identifies `dot W = eta * bar e * bar rᵀ` with gradient descent.

At strong nudging the hidden-neuron mismatch-energy gradients vanish at the clamped branch,
and the fixed outputs have zero weight-response derivative. The outer product therefore tends
to minus the total mismatch-energy derivative through this branch; at weak nudging its `1 / beta`
multiple tends, from positive
nudging strengths, to minus the total output-cost derivative through the free branch.
All objectives are composed with their voltage-response maps before differentiation.

Filtered rates, voltages and targets need only be locally integrable. Input rates are encoded as
`transfer (inputVoltage t j)` and are causal exponential convolutions of differences of
measures; signed Dirac inputs are permitted whenever this encoding and the response hypotheses hold.
Targets may
have steps, with their values at jumps included in the chosen response branch. The voltage
equation uses independent unfiltered recurrent-rate and dendritic-error functionals, related
to their filtered signals by `1 + tau * d/dt` on smooth compactly supported test functions.
It is stated distributionally, so no classical time differentiability of voltages,
input rates or targets is imposed; only the error-gradient equation has a classical derivative.

Source: W. Senn, D. Dold, A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento,
and M. A. Petrovici, "A neuronal least-action principle for real-time learning in cortical
circuits", eLife 12 (2024), RP89674, Results, Eq. (8), Theorem 1, and Methods, "Proving
Theorem 1", https://doi.org/10.7554/eLife.89674. -/
@[nolint unusedArguments]
public theorem real_time_dendritic_error_propagation
    {n m : ℕ} (M : Network n m) (Ω : Set (Weights n m))
    (u : ℝ → Weights n m → ℝ → Fin n → ℝ)
    (uClamped : Weights n m → ℝ → Fin n → ℝ)
    (μ : Fin m → Measure ℝ × Measure ℝ)
    (rNet e : ℝ → Weights n m → Fin n → (ℝ → ℝ) → ℝ)
    (hTau : 0 < M.tau) (hDomain : IsOpen Ω) (hNonempty : Ω.Nonempty)
    (hTransfer : ContDiff ℝ 2 M.transfer)
    (hInput : ∀ j, IsFilteredInput M.tau (μ j)
      (fun t => M.transfer (M.inputVoltage t j)))
    (hTarget : ∀ i, LocallyIntegrable (fun t => M.targetVoltage t i))
    (hTime : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ i,
      LocallyIntegrable (fun t => u β W t i) ∧
      LocallyIntegrable (fun t => M.transfer (u β W t i)))
    (hRateFilter : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (j : Fin n) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      rNet β W j φ = (∫ t, M.transfer (u β W t j) * φ t) -
        M.tau * (∫ t, M.transfer (u β W t j) * deriv φ t))
    (hErrorFilter : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (i : Fin n) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      e β W i φ = (∫ t, mismatch (networkAt M β W) t (u β W t) i * φ t) -
        M.tau * (∫ t, mismatch (networkAt M β W) t (u β W t) i * deriv φ t))
    (hWeights : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ t,
      DifferentiableAt ℝ (fun V => u β V t) W)
    (hErrorDynamics : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ i t,
      HasDerivAt (fun s => gradient (networkAt M β W) (u β W) s i)
        (-gradient (networkAt M β W) (u β W) t i / M.tau) t)
    (hFree : ∀ W ∈ Ω, ∀ t i, mismatch (networkAt M 0 W) t (u 0 W t) i = 0)
    (hWeak : ∀ W ∈ Ω, ∀ t,
      DifferentiableWithinAt ℝ (fun β => u β W t) (Set.Ici 0) 0)
    (hStrong : ∀ W ∈ Ω, ∀ t,
      Tendsto (fun β => u β W t) atTop (𝓝 (uClamped W t)))
    (hClampedWeights : ∀ W ∈ Ω, ∀ t,
      DifferentiableAt ℝ (fun V => uClamped V t) W)
    (hClampedOutputs : ∀ W ∈ Ω, ∀ t i, i ∈ M.outputs →
      uClamped W t i = M.targetVoltage t i) :
    (∀ β, 0 ≤ β → ∀ W ∈ Ω,
      WeakVoltageDynamics (networkAt M β W) μ (rNet β W) (e β W) (u β W)) ∧
    (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (t₀ t : ℝ) (i : Fin n),
      errorResidual (networkAt M β W) (u β W) t i =
        gradient (networkAt M β W) (u β W) t i ∧
      gradient (networkAt M β W) (u β W) t i =
        gradient (networkAt M β W) (u β W) t₀ i * Real.exp (-(t - t₀) / M.tau)) ∧
    (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (t₀ t : ℝ) (i : Fin n) (j : Fin m ⊕ Fin n),
      localUpdate (networkAt M β W) (u β W t) t i j =
        -weightDerivative (fun V => lagrangian (networkAt M β V) t (u β V t)) W i j +
        ∑ k, (gradient (networkAt M β W) (u β W) t₀ k *
          Real.exp (-(t - t₀) / M.tau)) *
          (fderiv ℝ (fun V => u β V t) W (Matrix.single i j 1)) k) ∧
    ((∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ i,
      Tendsto (fun t => Real.exp (t / M.tau) *
        gradient (networkAt M β W) (u β W) t i) atBot (𝓝 0)) →
      (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ t i,
        gradient (networkAt M β W) (u β W) t i = 0 ∧
        errorResidual (networkAt M β W) (u β W) t i = 0) ∧
      (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ t i j,
        localUpdate (networkAt M β W) (u β W t) t i j =
          -weightDerivative (fun V => lagrangian (networkAt M β V) t (u β V t)) W i j) ∧
      (∀ β, 0 ≤ β → ∀ η : ℝ, 0 ≤ η → ∀ w : ℝ → Weights n m,
        (∀ t, w t ∈ Ω) →
        ((∀ t i j, HasDerivAt (fun s => w s i j)
          (η * localUpdate (networkAt M β (w t)) (u β (w t) t) t i j) t) ↔
        (∀ t i j, HasDerivAt (fun s => w s i j)
          (-η * weightDerivative
            (fun V => lagrangian (networkAt M β V) t (u β V t)) (w t) i j) t))) ∧
      (∀ W ∈ Ω, ∀ t,
        (∀ i, i ∉ M.outputs → gradient (networkAt M 0 W) (uClamped W) t i = 0) ∧
        (∀ i, i ∈ M.outputs → ∀ dW : Weights n m,
          (fderiv ℝ (fun V => uClamped V t) W dW) i = 0)) ∧
      (∀ W ∈ Ω, ∀ t i j,
        Tendsto (fun β => localUpdate (networkAt M β W) (u β W t) t i j) atTop
          (𝓝 (-weightDerivative
            (fun V => lagrangian (networkAt M 0 V) t (uClamped V t)) W i j))) ∧
      (∀ W ∈ Ω, ∀ t i j,
        Tendsto (fun β => β⁻¹ * localUpdate (networkAt M β W) (u β W t) t i j)
          (𝓝[>] (0 : ℝ))
          (𝓝 (-weightDerivative (fun V => outputCost M t (u 0 V t)) W i j)))) := by
  have hρ := hTransfer.differentiable (by norm_num)
  have heq β W t i := coordinate_gradient M hρ β W (u β W) t i
  have hdec β hβ W hW s t i := transient (hErrorDynamics β hβ W hW i) s t
  have hchain β hβ W hW t i j := weight_chain M hρ β t (hWeights β hβ W hW t) i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β hβ W hW
    exact weak_voltage (networkAt M β W) hTau hInput (hTime β hβ W hW)
      (hRateFilter β hβ W hW) (hErrorFilter β hβ W hW)
  · intro β hβ W hW s t i
    exact ⟨(heq β W t i).symm, hdec β hβ W hW s t i⟩
  · intro β hβ W hW s t i j
    have h := hchain β hβ W hW t i j
    have hres k : errorResidual (networkAt M β W) (fun _ => u β W t) t k = _ :=
      (heq β W t k).symm.trans (hdec β hβ W hW s t k)
    simp only [hres] at h
    linarith
  intro hboundary
  have hg β hβ W hW t i := causal_zero (hErrorDynamics β hβ W hW i) (hboundary β hβ W hW i) t
  have hz β hβ W hW t i : errorResidual (networkAt M β W) (u β W) t i = 0 :=
    (heq β W t i).symm.trans (hg β hβ W hW t i)
  have hlocal β (hβ : 0 ≤ β) W (hW : W ∈ Ω) t i j : localUpdate (networkAt M β W) (u β W t) t i j =
      -weightDerivative (fun V => lagrangian (networkAt M β V) t (u β V t)) W i j := by
    have h := hchain β hβ W hW t i j
    have hres k : errorResidual (networkAt M β W) (fun _ => u β W t) t k = 0 := hz β hβ W hW t k
    simp only [hres, zero_mul, Finset.sum_const_zero, zero_sub] at h
    rw [h, neg_neg]
  have hh W (hW : W ∈ Ω) t k (hk : k ∉ M.outputs) :
      errorResidual (networkAt M 0 W) (uClamped W) t k = 0 := by
    have h := clamped_hidden M hTransfer W t (hStrong W hW t) k hk
      (fun β hβ => sub_eq_zero.mp (hz β hβ W hW t k))
    change adjointDiff M W _ _ k - 0 * _ = 0
    simpa only [zero_mul, sub_zero] using h
  have ho W (hW : W ∈ Ω) t k (hk : k ∈ M.outputs) :=
    clamped_output hDomain hW (hClampedWeights W hW t) k (fun V hV => hClampedOutputs V hV t k hk)
  refine ⟨fun β hβ W hW t i => ⟨hg β hβ W hW t i, hz β hβ W hW t i⟩, hlocal, ?_, ?_, ?_, ?_⟩
  · intro β hβ η _ w hw
    simp only [fun t => hlocal β hβ (w t) (hw t) t, mul_neg, neg_mul]
  · intro W hW t
    exact ⟨fun k hk => (coordinate_gradient M hρ 0 W (uClamped W) t k).trans (hh W hW t k hk),
      ho W hW t⟩
  · intro W hW t i j
    exact clamped_update M hρ W t (hStrong W hW t) (hClampedWeights W hW t)
      (hh W hW t) (ho W hW t) i j
  · intro W hW t i j
    exact weak_update M hTransfer hDomain hW t (fun β V => u β V t) (hWeights 0 le_rfl W hW t)
      (fun V hV => hFree V hV t) (hWeak W hW t) (fun β hβ => hz β hβ.le W hW t) i j

end WantedExt.Biology.RealTimeDendriticErrorPropagationWanted
