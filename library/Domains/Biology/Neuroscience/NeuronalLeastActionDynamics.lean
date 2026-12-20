/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.NeuronalLeastAction
public import MathlibExt.Analysis.Calculus.EulerLagrange

/-! # Neuronal least-action dynamics -/

@[expose] public section

namespace WantedExt.Biology.NeuronalLeastActionWanted

open MeasureTheory Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.EulerLagrangeWanted.Analysis

noncomputable def lagrangian {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i, (mismatch M t v i) ^ 2) / 2 +
    M.beta / 2 * ∑ i ∈ M.outputs, (M.targetVoltage t i - v i) ^ 2

noncomputable def futureFilter (tau : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Set.Ici t, f s * Real.exp (-(s - t) / tau)) / tau

noncomputable def pastFilter (tau : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Set.Iic t, f s * Real.exp (-(t - s) / tau)) / tau

noncomputable def prospective (tau : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + tau * deriv f t

/-- **Past admissibility.** For $\tau \in \mathbb{R}$, a function $f : \mathbb{R} \to \mathbb{R}$ is
past-admissible if for every $t$ the functions $s \mapsto f(s)\,e^{-(t-s)/\tau}$ and
$s \mapsto f'(s)\,e^{-(t-s)/\tau}$ are integrable on $(-\infty, t]$, and $e^{t/\tau} f(t) \to 0$ as
$t \to -\infty$. By convention, $f'(s)$ is $0$ where the derivative does not exist. -/
def PastAdmissible (tau : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t, IntegrableOn (fun s => f s * Real.exp (-(t - s) / tau)) (Set.Iic t)) ∧
  (∀ t, IntegrableOn (fun s => deriv f s * Real.exp (-(t - s) / tau)) (Set.Iic t)) ∧
  Tendsto (fun t => Real.exp (t / tau) * f t) atBot (𝓝 0)

noncomputable def transformedLagrangian {n m : ℕ} (M : Network n m)
    (t : ℝ) (z v : Fin n → ℝ) : ℝ :=
  lagrangian M t (fun i => z i - M.tau * v i)

noncomputable def action {n m : ℕ} (M : Network n m)
    (z : ℝ → Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioo a b,
    transformedLagrangian M t (z t) (fun i => deriv (fun s => z s i) t)

/-- **Coordinatewise stationary action.** A path $z : \mathbb{R} \to \mathbb{R}^n$ is stationary if,
for all real $a < b$, every network neuron $i$ and every infinitely differentiable $h$ of compact
support whose closed support lies in $(a, b)$, the function
$\varepsilon \mapsto \int_{(a,b)} L\big(t, z^\varepsilon(t) - \tau\,\dot z^\varepsilon(t)\big)\,dt$
has derivative $0$ at $\varepsilon = 0$ (the derivative exists). Here $z^\varepsilon$ is $z$ with
its $i$-th coordinate replaced by $z_i + \varepsilon h$, and
$L(t, v) = \tfrac12 \sum_k \big(v_k - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(v))_k\big)^2 + \tfrac{\beta}{2} \sum_{o \in O} (u^*_o(t) - v_o)^2$,
with $\rho$ applied componentwise. By convention, a derivative that does not exist is $0$, and so is
the integral of a function that is not integrable. -/
def IsStationary {n m : ℕ} (M : Network n m) (z : ℝ → Fin n → ℝ) : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (i : Fin n) (h : ℝ → ℝ),
    ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Set.Ioo a b →
    HasDerivAt (fun ε : ℝ =>
      action M (fun t => Function.update (z t) i (z t i + ε * h t)) a b) 0 0

/-- **Coordinate Lagrangian.** For a voltage path $u : \mathbb{R} \to \mathbb{R}^n$ and a network
neuron $i$, the function $(t, y, v) \mapsto L(t, w)$. Here $w$ is $u(t)$ with its $i$-th coordinate
replaced by $y - \tau v$ (all other coordinates keep their values on the path), and $L$ is the
network Lagrangian
$L(t, w) = \tfrac12 \sum_k \big(w_k - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(w))_k\big)^2 + \tfrac{\beta}{2} \sum_{o \in O} (u^*_o(t) - w_o)^2$.
-/
noncomputable def coordinateLagrangian {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (i : Fin n) (t y v : ℝ) : ℝ :=
  lagrangian M t (Function.update (u t) i (y - M.tau * v))

noncomputable def gradient {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun y => lagrangian M t (Function.update (u t) i y)) (u t i)

noncomputable def prospectiveDrive {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  (M.inputWeights.mulVec
    (fun j => prospective M.tau (fun s => M.transfer (M.inputVoltage s j)) t)) i +
  (M.recurrentWeights.mulVec
    (fun j => prospective M.tau (fun s => M.transfer (u s j)) t)) i

noncomputable def voltageResidual {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  M.tau * deriv (fun s => u s i) t + u t i - prospectiveDrive M u t i -
    prospective M.tau (fun s => mismatch M s (u s) i) t

def ReducedDynamics {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) : Prop :=
  ∀ t i, voltageResidual M u t i = 0 ∧ errorResidual M u t i = 0

-- Split the discounted tail at a fixed time `t`. Only the finite interval has a moving
-- endpoint, so differentiating it does not require a uniform bound at infinity.
private lemma recover_voltage {τ : ℝ} {f z : ℝ → ℝ} (hτ : 0 < τ) (hf : Continuous f)
    (hz : Differentiable ℝ z) (heq : ∀ s, z s = futureFilter τ f s) (t : ℝ)
    (hint : IntegrableOn (fun s => f s * Real.exp (-(s - t) / τ)) (Set.Ici t)) :
    f t = z t - τ * deriv z t := by
  let g (r : ℝ) := f r * Real.exp (-(r - t) / τ)
  have hg : Continuous g := hf.mul (by fun_prop)
  have htail : (fun s => z s * τ * Real.exp (-(s - t) / τ)) =
      fun s => (∫ r in s..t, g r) + ∫ r in Set.Ioi t, g r := by
    funext s
    rw [intervalIntegral.integral_interval_add_Ioi' (hg.intervalIntegrable s t)
      (hint.mono_set Set.Ioi_subset_Ici_self), heq, futureFilter, div_mul_cancel₀ _ hτ.ne',
      integral_Ici_eq_integral_Ioi, ← integral_mul_const]
    congr 1
    funext r
    dsimp [g]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hleft := ((hz t).hasDerivAt.mul_const τ).fun_mul
    ((((hasDerivAt_id' t).sub_const t).fun_neg.div_const τ).exp)
  rw [htail] at hleft
  have hright := (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable t t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).add_const (∫ r in Set.Ioi t, g r)
  have hd := hleft.unique hright
  simp only [g, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, one_mul] at hd
  field_simp at hd
  linarith

-- The same integrating factor both inverts the look-ahead and solves its homogeneous equation.
private lemma hasDerivAt_discounted {τ : ℝ} {f : ℝ → ℝ} (hτ : 0 < τ)
    (hf : Differentiable ℝ f) (t s : ℝ) :
    HasDerivAt (fun r => Real.exp (-(t - r) / τ) * f r)
      (prospective τ f s * Real.exp (-(t - s) / τ) / τ) s := by
  refine (((((hasDerivAt_id' s).const_sub t).fun_neg.div_const τ).exp).fun_mul
    (hf s).hasDerivAt).congr_deriv ?_
  unfold prospective
  field_simp

lemma PastAdmissible.pastFilter_prospective {τ : ℝ} {f : ℝ → ℝ} (ha : PastAdmissible τ f)
    (hτ : 0 < τ) (hf : Differentiable ℝ f) (t : ℝ) :
    pastFilter τ (prospective τ f) t = f t := by
  have hint : IntegrableOn (fun s => prospective τ f s * Real.exp (-(t - s) / τ) / τ)
      (Set.Iic t) := by
    simp only [prospective, add_mul, mul_assoc]
    exact ((ha.1 t).add ((ha.2.1 t).const_mul τ)).div_const τ
  have hlim : Tendsto (fun s => Real.exp (-(t - s) / τ) * f s) atBot (𝓝 0) := by
    simp_rw [neg_sub, sub_div, Real.exp_sub, div_mul_eq_mul_div]
    simpa using ha.2.2.div_const (Real.exp (t / τ))
  rw [pastFilter, ← integral_div, integral_Iic_of_hasDerivAt_of_tendsto'
    (fun s _ => hasDerivAt_discounted hτ hf t s) hint hlim]
  simp

-- In both parts of the Lagrangian the variation is the pairing of the residuals
-- with their coordinate derivatives.
private lemma hasDerivAt_half_sum_sq {ι : Type} {S : Finset ι} {r : ι → ℝ → ℝ}
    {d : ι → ℝ} {x : ℝ} (hr : ∀ j ∈ S, HasDerivAt (r j) (d j) x) :
    HasDerivAt (fun y => (∑ j ∈ S, r j y ^ 2) / 2) (∑ j ∈ S, r j x * d j) x := by
  refine ((HasDerivAt.fun_sum (fun j hj => (hr j hj).pow 2)).div_const 2).congr_deriv ?_
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  norm_num
  ring

variable {n m : ℕ} {M : Network n m} {u z : ℝ → Fin n → ℝ}

lemma hasDerivAt_lagrangian_update (hBeta : 0 ≤ M.beta) (hρ : Differentiable ℝ M.transfer)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun y => lagrangian M t (Function.update (u t) i y))
      (errorResidual M u t i) (u t i) := by
  have hu (j : Fin n) : HasDerivAt (fun y => Function.update (u t) i y j)
      (if j = i then (1 : ℝ) else 0) (u t i) := by
    by_cases hj : j = i
    · subst j
      simpa using hasDerivAt_id' (u t i)
    · simpa [Function.update_of_ne hj, hj] using hasDerivAt_const (u t i) (u t j)
  -- Varying the i-th rate selects column i of the recurrent weights.
  have hdr (k : Fin n) : HasDerivAt (fun y => filteredDrive M t (Function.update (u t) i y) k)
      (M.recurrentWeights k i * deriv M.transfer (u t i)) (u t i) := by
    unfold filteredDrive Matrix.mulVec dotProduct
    refine ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      ((hρ _).hasDerivAt.comp (u t i) (hu j)).const_mul (M.recurrentWeights k j))).const_add
        _).congr_deriv ?_
    simp
  have hm := hasDerivAt_half_sum_sq (S := Finset.univ) (fun k _ => (hu k).fun_sub (hdr k))
  -- Absorb the nonnegative nudging weight into the output residuals as a gain.
  have ho := hasDerivAt_half_sum_sq (S := M.outputs) (fun j _ =>
    ((hu j).const_sub (M.targetVoltage t j)).const_mul (Real.sqrt M.beta))
  simp only [mul_pow, Real.sq_sqrt hBeta, ← Finset.mul_sum, mul_div_right_comm M.beta,
    Function.update_eq_self] at ho
  unfold lagrangian
  refine (hm.add ho).congr_deriv ?_
  simp only [Function.update_eq_self, mul_sub _ (ite _ (1 : ℝ) 0), Finset.sum_sub_distrib,
    errorResidual, Matrix.mulVec, Matrix.transpose_apply, dotProduct, targetError]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold mismatch
    ring
  · split
    · rw [mul_right_comm, Real.mul_self_sqrt hBeta]
    · simp

-- Use the same regularity argument along the original path and after replacing one
-- coordinate by the affine expression in position and velocity.
private lemma contDiff_mismatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {w : E → Fin n → ℝ} (hρ : ContDiff ℝ 2 M.transfer)
    (hin : ∀ j, ContDiff ℝ 2 (fun t => M.inputVoltage t j)) (hs : ContDiff ℝ 2 s)
    (hw : ∀ i, ContDiff ℝ 2 (fun x => w x i)) (i : Fin n) :
    ContDiff ℝ 2 (fun x => mismatch M (s x) (w x) i) := by
  unfold mismatch filteredDrive Matrix.mulVec dotProduct
  exact (hw i).sub ((ContDiff.sum fun j _ => contDiff_const.mul (hρ.comp ((hin j).comp hs))).add
    (ContDiff.sum fun j _ => contDiff_const.mul (hρ.comp (hw j))))

private lemma contDiff_coordinateLagrangian (hρ : ContDiff ℝ 2 M.transfer)
    (hin : ∀ j, ContDiff ℝ 2 (fun t => M.inputVoltage t j))
    (htar : ∀ j, ContDiff ℝ 2 (fun t => M.targetVoltage t j))
    (hu : ∀ j, ContDiff ℝ 2 (fun t => u t j)) (i : Fin n) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => coordinateLagrangian M u i p.1 p.2.1 p.2.2) := by
  let w (p : ℝ × ℝ × ℝ) := Function.update (u p.1) i (p.2.1 - M.tau * p.2.2)
  have hw (j : Fin n) : ContDiff ℝ 2 (fun p => w p j) := by
    by_cases h : j = i
    · simp only [w, h, Function.update_self]
      fun_prop
    · simp only [w, Function.update_of_ne h]
      exact (hu j).comp contDiff_fst
  have hm := contDiff_mismatch hρ hin contDiff_fst hw
  unfold coordinateLagrangian lagrangian
  exact ((ContDiff.sum fun k _ => (hm k).pow 2).div_const 2).add
    (contDiff_const.mul (ContDiff.sum fun j _ => (((htar j).comp contDiff_fst).sub (hw j)).pow 2))

private lemma differentiable_errorResidual (hρ : ContDiff ℝ 2 M.transfer)
    (htar : ∀ j, ContDiff ℝ 2 (fun t => M.targetVoltage t j))
    (hu : ∀ j, ContDiff ℝ 2 (fun t => u t j))
    (hm : ∀ j, ContDiff ℝ 2 (fun t => mismatch M t (u t) j)) (i : Fin n) :
    Differentiable ℝ (fun t => errorResidual M u t i) := by
  have ht : ContDiff ℝ 2 (fun t => targetError M t (u t) i) := by
    unfold targetError
    by_cases hi : i ∈ M.outputs
    · simp only [hi, ite_true]
      exact (htar i).sub (hu i)
    · simp only [hi, ite_false]
      exact contDiff_const
  have hd : ContDiff ℝ 2 (fun t => (M.recurrentWeights.transpose.mulVec
      (mismatch M t (u t))) i) := by
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum fun k _ => contDiff_const.mul (hm k)
  have hρ' := (hρ.deriv' (n := 1)).differentiable one_ne_zero
  exact (((hm i).differentiable two_ne_zero).sub
    ((hρ'.comp ((hu i).differentiable two_ne_zero)).mul (hd.differentiable two_ne_zero))).sub
      ((ht.differentiable two_ne_zero).const_mul M.beta)

private lemma IsStationary.coordinate_extremum (hstat : IsStationary M z)
    (hz : ∀ i, ContDiff ℝ 2 (fun t => z t i))
    (hrec : ∀ t i, u t i = z t i - M.tau * deriv (fun s => z s i) t)
    {a b : ℝ} (hab : a < b) (i : Fin n) :
    IsVariationalExtremum a b (coordinateLagrangian M u i) (fun t => z t i) := by
  refine ⟨(hz i).of_le one_le_two, ?_⟩
  intro h hh hcomp hsupp
  have hv (ε t : ℝ) :
      Function.update (u t) i (z t i + ε * h t - M.tau *
        (deriv (fun s => z s i) t + ε * deriv h t)) =
      fun j => Function.update (z t) i (z t i + ε * h t) j - M.tau *
        deriv (fun s => Function.update (z s) i (z s i + ε * h s) j) t := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      rw [deriv_fun_add ((hz i).differentiable two_ne_zero t)
        ((hh.differentiable (by simp) t).const_mul ε), deriv_const_mul_field]
    · simp only [Function.update_of_ne hj]
      exact hrec t j
  have heq : (fun ε : ℝ => action M (fun t => Function.update (z t) i (z t i + ε * h t)) a b) =
      fun ε => ∫ t in Set.Ioo a b, coordinateLagrangian M u i t (z t i + ε * h t)
        (deriv (fun s => z s i) t + ε * deriv h t) := by
    funext ε
    unfold action
    exact integral_congr_ae (Eventually.of_forall fun t =>
      congrArg (lagrangian M t) (hv ε t).symm)
  rw [← heq]
  exact (hstat a b hab i h hh hcomp hsupp).deriv

-- Fixed weights commute with the look-ahead operator. Differentiate the mismatch itself,
-- so no equation of motion or boundary condition is needed for the voltage identity.
private lemma voltageResidual_eq_zero (hρ : Differentiable ℝ M.transfer)
    (hin : ∀ j, Differentiable ℝ (fun t => M.inputVoltage t j))
    (hu : ∀ j, Differentiable ℝ (fun t => u t j)) (t : ℝ) (i : Fin n) :
    voltageResidual M u t i = 0 := by
  have h₁ := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((hρ.comp (hin j) t).hasDerivAt.const_mul (M.inputWeights i j)))
  have h₂ := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((hρ.comp (hu j) t).hasDerivAt.const_mul (M.recurrentWeights i j)))
  have hm := ((hu i t).hasDerivAt.fun_sub (h₁.fun_add h₂)).deriv
  unfold voltageResidual prospectiveDrive prospective mismatch filteredDrive
    Matrix.mulVec dotProduct
  simp only [Function.comp_def] at hm
  rw [hm]
  simp only [mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum,
    mul_left_comm M.tau (M.inputWeights i _), mul_left_comm M.tau (M.recurrentWeights i _)]
  ring

private lemma discounted_constant {τ : ℝ} {f : ℝ → ℝ} (hτ : 0 < τ) (hf : Differentiable ℝ f)
    (h : ∀ t, prospective τ f t = 0) (t t₀ : ℝ) :
    Real.exp (t / τ) * f t = Real.exp (t₀ / τ) * f t₀ := by
  have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (r / τ) * f r) 0 s := by
    simpa only [h, zero_sub, neg_neg, zero_mul, zero_div] using hasDerivAt_discounted hτ hf 0 s
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t t₀

private lemma coordinate_partials (hBeta : 0 ≤ M.beta) (hρ : Differentiable ℝ M.transfer)
    (hrec : ∀ t i, u t i = z t i - M.tau * deriv (fun s => z s i) t) (t : ℝ) (i : Fin n) :
    lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t = gradient M u t i ∧
    lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i) t =
      -M.tau * gradient M u t i := by
  have h := hasDerivAt_lagrangian_update hBeta hρ u t i
  let v := deriv (fun s => z s i) t
  have hx := h.comp_of_eq (z t i) ((hasDerivAt_id' _).sub_const (M.tau * v)) (hrec t i)
  have hv := h.comp_of_eq v (((hasDerivAt_id' _).const_mul M.tau).const_sub (z t i)) (hrec t i)
  unfold gradient
  rw [h.deriv]
  exact ⟨hx.deriv.trans (mul_one _), hv.deriv.trans (by ring)⟩

/-- **Euler–Lagrange dynamics of the neuronal least-action principle.** A finite network
with fixed input and recurrent weights, a positive time constant, and nonnegative nudging
has the mismatch-plus-output Lagrangian above. Discounted future voltages transform the action;
stationarity under coordinate variations gives the scalar Euler–Lagrange equation for each
neuron and the equivalent equation `g + tau * g' = 0` for the voltage gradient.

The trajectories, input, targets and transfer function are `C²`, and discounted future
integrals exist. These regularity assumptions justify the derivatives and finite-interval
first variations. The scalar specialization uses `IsVariationalExtremum`,
`lagrangianPartialX` and `lagrangianPartialV` from the Euler–Lagrange prerequisite,
and records its equation witness through `euler_lagrange_equation`.

For any finite reference time `t₀`, the integration constant is `g(t₀)` and the gradient,
which equals the error-recursion residual, decays exponentially. Initialization at negative
infinity is expressed by `exp(t / tau) * g(t) → 0` as `t → -∞`, the causal boundary condition
excluding the homogeneous solution; it gives zero gradient and the reduced network system.
`PastAdmissible` supplies the integrability and boundary conditions for filtering prospective
rates and errors. The voltage and moving-equilibrium identities hold exactly by the mismatch
definition; at finite initialization the error closure, hence the coupled reduced system,
has the stated transient. Asymptotic residual decay does not assert convergence of voltages.

Source: W. Senn et al., "A neuronal least-action principle for real-time learning in cortical
circuits", eLife 12 (2024), RP89674, Results, equations (1)–(7b), and Methods,
"Euler–Lagrange equations as inverse low-pass filters" and "Deriving the network dynamics",
https://doi.org/10.7554/eLife.89674. -/
public theorem neuronal_least_action_dynamics {n m : ℕ} (M : Network n m)
    (u z : ℝ → Fin n → ℝ)
    (hTau : 0 < M.tau) (hBeta : 0 ≤ M.beta)
    (hTransfer : ContDiff ℝ 2 M.transfer)
    (hInput : ∀ j, ContDiff ℝ 2 (fun t => M.inputVoltage t j))
    (hTarget : ∀ i, ContDiff ℝ 2 (fun t => M.targetVoltage t i))
    (hVoltage : ∀ i, ContDiff ℝ 2 (fun t => u t i))
    (hCoordinates : ∀ i, ContDiff ℝ 2 (fun t => z t i))
    (hFuture : ∀ t i,
      IntegrableOn (fun s => u s i * Real.exp (-(s - t) / M.tau)) (Set.Ici t))
    (hProspective : ∀ t i, z t i = futureFilter M.tau (fun s => u s i) t)
    (hStationary : IsStationary M z) :
    (∀ t i, u t i = z t i - M.tau * deriv (fun s => z s i) t) ∧
    (∀ (a b : ℝ) (hab : a < b) (i : Fin n),
      ∃ hL : ContDiff ℝ 2
        (fun p : ℝ × ℝ × ℝ => coordinateLagrangian M u i p.1 p.2.1 p.2.2),
      ∃ hExt : IsVariationalExtremum a b (coordinateLagrangian M u i) (fun t => z t i),
      ∃ hEquation : ∀ t ∈ Set.Ioo a b,
        lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t =
          deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t,
      hEquation = euler_lagrange_equation (coordinateLagrangian M u i)
        (fun t => z t i) hab hL (hCoordinates i) hExt) ∧
    (∀ t i,
      lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t =
        gradient M u t i ∧
      lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i) t =
        -M.tau * gradient M u t i ∧
      (lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t -
          deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t = 0 ↔
        gradient M u t i + M.tau * deriv (fun s => gradient M u s i) t = 0) ∧
      lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t =
        deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t ∧
      gradient M u t i + M.tau * deriv (fun s => gradient M u s i) t = 0) ∧
    (∀ t i, errorResidual M u t i = gradient M u t i ∧
      voltageResidual M u t i = 0 ∧
      u t i = filteredDrive M t (u t) i + mismatch M t (u t) i) ∧
    (∀ (t₀ t : ℝ) (i : Fin n),
      gradient M u t i = gradient M u t₀ i * Real.exp (-(t - t₀) / M.tau) ∧
      errorResidual M u t i = gradient M u t₀ i * Real.exp (-(t - t₀) / M.tau)) ∧
    (∀ i, Tendsto (fun t => gradient M u t i) atTop (𝓝 0) ∧
      Tendsto (fun t => errorResidual M u t i) atTop (𝓝 0) ∧
      Tendsto (fun t => voltageResidual M u t i) atTop (𝓝 0)) ∧
    ((∀ i, Tendsto (fun t => Real.exp (t / M.tau) * gradient M u t i)
        atBot (𝓝 0)) →
      (∀ t i, gradient M u t i = 0) ∧ ReducedDynamics M u) ∧
    (((∀ i, PastAdmissible M.tau (fun t => u t i)) ∧
      (∀ i, PastAdmissible M.tau (fun t => M.transfer (u t i))) ∧
      (∀ j, PastAdmissible M.tau (fun t => M.transfer (M.inputVoltage t j))) ∧
      (∀ i, PastAdmissible M.tau (fun t => mismatch M t (u t) i))) →
      (∀ t i,
        pastFilter M.tau (prospective M.tau (fun s => M.transfer (u s i))) t =
          M.transfer (u t i) ∧
        pastFilter M.tau (prospective M.tau (fun s => mismatch M s (u s) i)) t =
          mismatch M t (u t) i ∧
        pastFilter M.tau (fun s => prospectiveDrive M u s i +
          prospective M.tau (fun r => mismatch M r (u r) i) s) t = u t i) ∧
      (∀ t j,
        pastFilter M.tau
          (prospective M.tau (fun s => M.transfer (M.inputVoltage s j))) t =
          M.transfer (M.inputVoltage t j))) := by
  have hrec (t : ℝ) (i : Fin n) : u t i = z t i - M.tau * deriv (fun s => z s i) t :=
    recover_voltage hTau (hVoltage i).continuous ((hCoordinates i).differentiable two_ne_zero)
      (fun s => hProspective s i) t (hFuture t i)
  have hL := contDiff_coordinateLagrangian hTransfer hInput hTarget hVoltage
  have hExt {a b : ℝ} (hab : a < b) := hStationary.coordinate_extremum hCoordinates hrec hab
  have hEL (a b : ℝ) (hab : a < b) (i : Fin n) :=
    euler_lagrange_equation (coordinateLagrangian M u i) (fun t => z t i) hab
      (hL i) (hCoordinates i) (hExt hab i)
  have heq (t : ℝ) (i : Fin n) :=
    hEL (t - 1) (t + 1) (by linarith) i t ⟨by linarith, by linarith⟩
  have hρ := hTransfer.differentiable two_ne_zero
  have hpart := coordinate_partials hBeta hρ hrec
  -- Rewrite the Euler–Lagrange operator itself before using stationarity.
  have hbalance (t : ℝ) (i : Fin n) :
      lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t -
        deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t =
      gradient M u t i + M.tau * deriv (fun s => gradient M u s i) t := by
    rw [(hpart t i).1, funext (fun s => (hpart s i).2), deriv_const_mul_field, neg_mul,
      sub_neg_eq_add]
  have hode (t : ℝ) (i : Fin n) :
      gradient M u t i + M.tau * deriv (fun s => gradient M u s i) t = 0 :=
    (hbalance t i).symm.trans (sub_eq_zero.mpr (heq t i))
  have herr (t : ℝ) (i : Fin n) : errorResidual M u t i = gradient M u t i :=
    (hasDerivAt_lagrangian_update hBeta hρ u t i).deriv.symm
  have hu (i : Fin n) := (hVoltage i).differentiable two_ne_zero
  have hin (j : Fin m) := (hInput j).differentiable two_ne_zero
  have hv := voltageResidual_eq_zero hρ hin hu
  have hm := contDiff_mismatch hTransfer hInput contDiff_id hVoltage
  have hdiff (i : Fin n) : Differentiable ℝ (fun t => gradient M u t i) := by
    simp_rw [← herr]
    exact differentiable_errorResidual hTransfer hTarget hVoltage hm i
  have hconst (i : Fin n) := discounted_constant hTau (hdiff i) (fun t => hode t i)
  have hdecay (t₀ t : ℝ) (i : Fin n) :
      gradient M u t i = gradient M u t₀ i * Real.exp (-(t - t₀) / M.tau) := by
    rw [neg_sub, sub_div, Real.exp_sub, ← mul_div_assoc, eq_div_iff (Real.exp_ne_zero _),
      mul_comm, hconst i t t₀, mul_comm]
  refine ⟨hrec, fun a b hab i => ⟨hL i, hExt hab i, hEL a b hab i, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i
    exact ⟨(hpart t i).1, (hpart t i).2, by rw [hbalance], heq t i, hode t i⟩
  · intro t i
    exact ⟨herr t i, hv t i, by simp [mismatch]⟩
  · intro t₀ t i
    exact ⟨hdecay t₀ t i, (herr t i).trans (hdecay t₀ t i)⟩
  · intro i
    have hlim : Tendsto (fun t => gradient M u t i) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hTau)
      rw [funext (fun t => hdecay 0 t i)]
      simpa only [Function.comp_def, id_eq, mul_zero, neg_div, sub_zero] using
        he.const_mul (gradient M u 0 i)
    exact ⟨hlim, by simpa only [herr] using hlim, by simp only [hv, tendsto_const_nhds]⟩
  · intro hinit
    have hzero (t : ℝ) (i : Fin n) : gradient M u t i = 0 := by
      have hlim : Tendsto (fun _ : ℝ => Real.exp (t / M.tau) * gradient M u t i) atBot (𝓝 0) :=
        (hinit i).congr' (Eventually.of_forall fun s => hconst i s t)
      exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)).resolve_left
        (Real.exp_ne_zero _)
    exact ⟨hzero, fun t i => ⟨hv t i, (herr t i).trans (hzero t i)⟩⟩
  · rintro ⟨ha, hr, hi, he⟩
    refine ⟨?_, fun t j => (hi j).pastFilter_prospective hTau (hρ.comp (hin j)) t⟩
    intro t i
    refine ⟨(hr i).pastFilter_prospective hTau (hρ.comp (hu i)) t,
      (he i).pastFilter_prospective hTau ((hm i).differentiable two_ne_zero) t, ?_⟩
    have hdrive : (fun s => prospectiveDrive M u s i +
        prospective M.tau (fun r => mismatch M r (u r) i) s) =
        prospective M.tau (fun s => u s i) := by
      funext s
      have h := hv s i
      unfold voltageResidual at h
      rw [← sub_eq_zero.mp h]
      unfold prospective
      ring
    rw [hdrive]
    exact (ha i).pastFilter_prospective hTau (hu i) t

end WantedExt.Biology.NeuronalLeastActionWanted
