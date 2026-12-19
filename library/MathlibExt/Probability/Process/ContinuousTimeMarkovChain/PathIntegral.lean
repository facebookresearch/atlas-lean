/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# State-resolved distributions of path integrals

For a finite-state path `X`, integrate each real velocity along the path and retain both the
endpoint state and the lower-orthant event. The process and the transport equation use
nonnegative time. The definition on real time extends the state constantly before zero and
uses the oriented time integral there. No sign condition is imposed on velocities.

Source: A. Miroshnikov and M. Steinrücken, arXiv:1609.08880v5, Appendix A,
Definitions A.1–A.3, Proposition A.8, and the holding-time survival law (A.12).
Published version: *Theoretical Population Biology* 118 (2017), 1–19,
[doi:10.1016/j.tpb.2017.09.002](https://doi.org/10.1016/j.tpb.2017.09.002).
The appendix locators here refer to arXiv v5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory.FiniteStatePath

/-- The continuous-time Markov jump process assumptions (A1)–(A2) of Miroshnikov–Steinrücken,
not the embedded discrete-time chain of successive states. On its finite discrete state space,
$X$ is jointly measurable with almost surely càdlàg paths. Its conservative rate matrix $Q(t)$
has nonnegative off-diagonal entries and every row sums to zero.
The entries are continuous in nonnegative time and uniformly bounded across times and states.
For each state $i$, the exit rate $q_i(t)=-Q_{ii}(t)$ is either identically zero (absorbing)
or positive for all $t$ with $\int_0^\infty q_i(r)\,dr=\infty$.

There is a transition matrix $P(s,t)$ with nonnegative rows of sum one for $0\le s\le t$;
its entries are measurable in the starting time. For every event $A$ in the natural filtration
of $X$ at $s$, the Markov law in terms of real-valued masses is

$$
\mu(A\cap\{X_s=i,X_t=k\})=\mu(A\cap\{X_s=i\})P_{ik}(s,t).
$$

With survival factor $S_i(s,r)=\exp(-\int_s^r q_i(u)\,du)$, the first-jump decomposition is

$$
P_{ik}(s,t)=\mathbf{1}_{i=k} S_i(s,t)
 +\int_s^t S_i(s,r)\sum_{\ell\ne i}Q_{i\ell}(r)P_{\ell k}(r,t)\,dr.
$$

The first term is no jump; the integral conditions on the first jump time and destination.
Neither law assumes an equation for a path integral. The underlying measure $\mu$ must be a
probability measure; the real-valued masses in the Markov law are then finite event masses.

Source: Miroshnikov–Steinrücken, arXiv:1609.08880v5, Appendix A, (A1)–(A2);
(A.12) gives the holding-time survival law used in the decomposition. -/
structure IsRegularMarkovJumpProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → Fin n) (Q : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) : Prop where
  measurable : Measurable (Function.uncurry X)
  paths : ∀ᵐ ω ∂μ, IsCadlag fun t ↦ X t ω
  conservative : ∀ t, IsRateMatrix (Q t)
  continuous : ∀ i k, Continuous fun t ↦ Q t i k
  bounded : ∃ B : ℝ, ∀ t i k, |Q t i k| ≤ B
  exit : ∀ i, (∀ t, Q t i i = 0) ∨ ((∀ t, 0 < -Q t i i) ∧
    ∫⁻ r in Ici (0 : ℝ), ENNReal.ofReal (-Q r.toNNReal i i) = ∞)
  transition : ∃ P : ℝ≥0 → ℝ≥0 → Matrix (Fin n) (Fin n) ℝ,
    (∀ s t, s ≤ t → ∀ i, (∀ k, 0 ≤ P s t i k) ∧ ∑ k, P s t i k = 1) ∧
    (∀ s t, s ≤ t → ∀ i k, ∀ A : Set Ω,
      MeasurableSet[(Filtration.natural X (fun u ↦
        (measurable.comp (measurable_const.prodMk measurable_id) :
          Measurable (X u)).stronglyMeasurable)) s] A →
      μ.real {ω | ω ∈ A ∧ X s ω = i ∧ X t ω = k} =
        μ.real {ω | ω ∈ A ∧ X s ω = i} * P s t i k) ∧
    (∀ t l k, Measurable fun r ↦ P r t l k) ∧
    ∀ s t : ℝ≥0, s ≤ t → ∀ i k,
      let survive := fun b : ℝ ↦ Real.exp (∫ r in (s : ℝ)..b, Q r.toNNReal i i)
      P s t i k = (if i = k then survive t else 0) +
        ∫ r in (s : ℝ)..(t : ℝ), survive r *
          ∑ l ∈ Finset.univ.erase i, Q r.toNNReal i l * P r.toNNReal t l k

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Write $s_+=\max(s,0)$. The signed integral in coordinate $j$ is

$$
L_j(t,\omega)=\int_0^t v_j(X(s_+,\omega))\,ds.
$$

For $t\ge0$ this integrates along the path until $t$. For $t<0$ the oriented integral is
$t\,v_j(X(0,\omega))$: it is the *state*, not the accumulated integral, that is held fixed
before time zero. -/
noncomputable def occupationIntegral (X : ℝ≥0 → Ω → Fin n) (v : Fin n → Fin d → ℝ)
    (t : ℝ) (ω : Ω) : Fin d → ℝ :=
  fun j ↦ ∫ s in 0..t, v (X s.toNNReal ω) j

/-- For a jointly measurable process $X$ under a probability measure and at $t\ge0$, this is the
joint probability of endpoint state $k$ and a closed lower orthant for the path integral:

$$
F_k(t,x)=\mu\{\omega:X(t_+,\omega)=k,\ L(t,\omega)\le x\},
$$

where the comparison is coordinatewise and $t_+=\max(t,0)$. For $t<0$ this tests the initial
state and compares $t\,v(X(0,\omega))$ with $x$, not zero with $x$. For a general measure the
definition uses the real-valued mass `μ.real` of the same set. -/
noncomputable def jointCDF (μ : Measure Ω) (X : ℝ≥0 → Ω → Fin n) (v : Fin n → Fin d → ℝ)
    (z : ℝ × (Fin d → ℝ)) (k : Fin n) : ℝ :=
  μ.real {ω | X z.1.toNNReal ω = k ∧ occupationIntegral X v z.1 ω ≤ z.2}

/-- Multiply the row of joint CDFs by the rate matrix at $t_+=\max(t,0)$:

$$
(FQ)_k(t,x)=\sum_i F_i(t,x)Q_{ik}(t_+).
$$

This algebraic product is defined for every matrix-valued $Q$, without any hypothesis
relating it to $X$. It includes the diagonal summand $F_k(t,x)Q_{kk}(t_+)$. -/
noncomputable def jointRateFlow (μ : Measure Ω) (X : ℝ≥0 → Ω → Fin n) (v : Fin n → Fin d → ℝ)
    (Q : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) (z : ℝ × (Fin d → ℝ)) : Fin n → ℝ :=
  Matrix.vecMul (jointCDF μ X v z) (Q z.1.toNNReal)

/-- At time zero and every threshold $x$, including points on the orthant boundary,
$F_k(0,x)=\mathbf{1}_{\{0\le x\}}\,\mu\{X(0)=k\}$, with coordinatewise order and
real-valued mass. This is the value at zero, not a limit at boundary points. -/
theorem jointCDF_zero (μ : Measure Ω) (X : ℝ≥0 → Ω → Fin n) (v : Fin n → Fin d → ℝ)
    (x : Fin d → ℝ) (k : Fin n) :
    jointCDF μ X v (0, x) k = if 0 ≤ x then μ.real {ω | X 0 ω = k} else 0 := by
  classical
  have hz (ω : Ω) : occupationIntegral X v 0 ω = 0 := by
    ext j
    simp [occupationIntegral]
  by_cases hx : 0 ≤ x <;> simp [jointCDF, hz, hx]

omit [MeasurableSpace Ω] in
/-- For every path, every real time (including negative times), and each coordinate $j$,
the signed displacement obeys $|L_j(t,\omega)|\le |t|\sum_i |v_j(i)|$. The sum ranges over
the finite state space; neither monotonicity nor nonnegative velocities are assumed. -/
theorem abs_occupationIntegral_le (X : ℝ≥0 → Ω → Fin n) (v : Fin n → Fin d → ℝ)
    (t : ℝ) (ω : Ω) (j : Fin d) :
    |occupationIntegral X v t ω j| ≤ (∑ i, |v i j|) * |t| := by
  simpa only [occupationIntegral, Real.norm_eq_abs, sub_zero] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s ↦ v (X s.toNNReal ω) j) (C := ∑ i, |v i j|) (fun s _ ↦ by
        simpa only [Real.norm_eq_abs] using
          Finset.single_le_sum (f := fun i ↦ |v i j|) (fun i _ ↦ abs_nonneg (v i j))
            (Finset.mem_univ (X s.toNNReal ω)))

omit [MeasurableSpace Ω] in
private theorem integral_tendsto_zero (X : ℝ≥0 → Ω → Fin n) (v : Fin n → Fin d → ℝ)
    (ω : Ω) : Tendsto (fun t ↦ occupationIntegral X v t ω) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply squeeze_zero_norm' (Eventually.of_forall (fun t ↦ abs_occupationIntegral_le X v t ω j))
  simpa using (tendsto_const_nhds (x := ∑ i, |v i j|)).mul
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)

private theorem event_measurable {X : ℝ≥0 → Ω → Fin n}
    (hX : Measurable (Function.uncurry X)) (v : Fin n → Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : Fin d → ℝ) (k : Fin n) :
    MeasurableSet {ω | X t.toNNReal ω = k ∧ occupationIntegral X v t ω ≤ x} := by
  have hm (j : Fin d) : Measurable fun ω ↦ occupationIntegral X v t ω j := by
    have h : Measurable fun p : ℝ × Ω ↦ v (X p.1.toNNReal p.2) j :=
      (measurable_of_finite (fun i ↦ v i j)).comp
        (hX.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
    simp only [occupationIntegral, intervalIntegral.integral_of_le ht]
    exact (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).measurable
  have hstate : Measurable (X t.toNNReal) := hX.comp (measurable_const.prodMk measurable_id)
  have hk : MeasurableSet {ω | X t.toNNReal ω = k} := hstate (measurableSet_singleton k)
  have hle : MeasurableSet {ω | ∀ j, occupationIntegral X v t ω j ≤ x j} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun j ↦ measurableSet_le (hm j) measurable_const)
  exact hk.inter hle

/-- **Initial trace.** Suppose $X$ is jointly measurable on a probability space and almost
every path is right-continuous at zero. For every $x$ off the boundary of the closed nonnegative
orthant, $F_k(t,x)$ tends as $t\downarrow0$ to the initial state mass inside the orthant and
to zero outside. No Markov or generator assumption is needed.

Source: Miroshnikov–Steinrücken, arXiv:1609.08880v5, Appendix A, Proposition A.8. -/
theorem tendsto_jointCDF_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → Fin n} (hX : Measurable (Function.uncurry X))
    (hr : ∀ᵐ ω ∂μ, ContinuousAt (fun s ↦ X s ω) 0)
    (v : Fin n → Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∉ frontier (Ici 0)) (k : Fin n) :
    Tendsto (fun t ↦ jointCDF μ X v (t, x) k) (𝓝[>] 0)
      (𝓝 (if 0 ≤ x then μ.real {ω | X 0 ω = k} else 0)) := by
  classical
  let A (t : ℝ) := {ω | X t.toNNReal ω = k ∧ occupationIntegral X v t ω ≤ x}
  have hm {t : ℝ} (ht : 0 ≤ t) : MeasurableSet (A t) := event_measurable hX v ht x k
  have H := tendsto_integral_filter_of_norm_le_const (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun t ↦ (A t).indicator (1 : Ω → ℝ)) (f := (A 0).indicator 1)
  rw [← jointCDF_zero μ X v x k]
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlim : Tendsto (fun t ↦ ∫ ω, (A t).indicator (1 : Ω → ℝ) ω ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, (A 0).indicator (1 : Ω → ℝ) ω ∂μ)) := by
    apply H
    · filter_upwards [pos] with t ht using
        (measurable_one.indicator (hm ht.le)).aestronglyMeasurable
    · refine ⟨1, Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ ?_⟩
      by_cases ha : ω ∈ A t <;> simp [ha]
    · filter_upwards [hr] with ω hω
      have hstate : ∀ᶠ t in 𝓝[>] (0 : ℝ), X t.toNNReal ω = X 0 ω := by
        have ht : Tendsto Real.toNNReal (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_real_toNNReal.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        exact (hω.tendsto.comp ht).eventually ((isOpen_discrete {X 0 ω}).mem_nhds rfl)
      have hdiff : Tendsto (fun t ↦ x - occupationIntegral X v t ω) (𝓝[>] 0) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub (integral_tendsto_zero X v ω)
      have horth : ∀ᶠ t in 𝓝[>] (0 : ℝ), occupationIntegral X v t ω ≤ x ↔ 0 ≤ x := by
        by_cases hi : x ∈ Ici (0 : Fin d → ℝ)
        · have he := hdiff.eventually (mem_interior_iff_mem_nhds.mp
              ((mem_interior_iff_notMem_frontier hi).mpr hx))
          exact he.mono fun t ht ↦ iff_of_true (sub_nonneg.mp ht) hi
        · have hxc : x ∉ frontier (Ici (0 : Fin d → ℝ))ᶜ := by simpa using hx
          have he := hdiff.eventually (mem_interior_iff_mem_nhds.mp
              ((mem_interior_iff_notMem_frontier (s := (Ici (0 : Fin d → ℝ))ᶜ) hi).mpr hxc))
          exact he.mono fun t ht ↦ iff_of_false (fun hl ↦ ht (sub_nonneg.mpr hl)) hi
      apply tendsto_const_nhds.congr'
      filter_upwards [hstate, horth] with t hs ho
      have hz : occupationIntegral X v 0 ω = 0 := by ext; simp [occupationIntegral]
      simp only [indicator_apply, A, mem_ofPred_eq, Real.toNNReal_zero, hz, hs, ho]
  rw [integral_indicator_one (hm le_rfl)] at hlim
  exact hlim.congr' (pos.mono fun t ht ↦ integral_indicator_one (hm ht.le))

private theorem velocity_integrable {X : ℝ≥0 → Ω → Fin n} (hX : Measurable (Function.uncurry X))
    (v : Fin n → Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) (j : Fin d) :
    IntervalIntegrable (fun s : ℝ ↦ v (X s.toNNReal ω) j) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hf := (measurable_of_finite (fun i ↦ v i j)).comp
    (hX.comp (continuous_real_toNNReal.measurable.prodMk (measurable_const (a := ω))))
  exact IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable _
    (ae_of_all _ fun s ↦ Finset.single_le_sum (f := fun i ↦ ‖v i j‖)
      (fun i _ ↦ norm_nonneg _) (Finset.mem_univ (X s.toNNReal ω)))

private theorem integral_le_of_velocity_le {X : ℝ≥0 → Ω → Fin n}
    (hX : Measurable (Function.uncurry X)) (v : Fin n → Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : Ω) (j : Fin d) {M : ℝ} (hM : ∀ i, v i j ≤ M) :
    occupationIntegral X v t ω j ≤ t * M := by
  simpa [occupationIntegral] using intervalIntegral.integral_mono ht
    (velocity_integrable hX v ht ω j) (intervalIntegrable_const (c := M))
    (fun s ↦ hM (X s.toNNReal ω))

/-- Suppose $X$ is jointly measurable and $m_j\le v_j(i)\le M_j$ for every state and coordinate.
For $t\ge0$ each path satisfies $t m_j\le L_j(t,\omega)\le t M_j$ for every $j$. One may take
the coordinatewise minimum and maximum velocities on a nonempty finite state space. No Markov
law or monotonicity of the velocities is required.

Source: Miroshnikov–Steinrücken, arXiv:1609.08880v5, Appendix A, proof of Proposition A.8. -/
theorem occupationIntegral_bounds {X : ℝ≥0 → Ω → Fin n}
    (hX : Measurable (Function.uncurry X)) (v : Fin n → Fin d → ℝ)
    {m M : Fin d → ℝ} (hm : ∀ i, m ≤ v i) (hM : ∀ i, v i ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) (j : Fin d) :
    t * m j ≤ occupationIntegral X v t ω j ∧ occupationIntegral X v t ω j ≤ t * M j := by
  refine ⟨?_, integral_le_of_velocity_le hX v ht ω j (fun i ↦ hM i j)⟩
  simpa [occupationIntegral] using intervalIntegral.integral_mono ht
    (intervalIntegrable_const (c := m j)) (velocity_integrable hX v ht ω j)
    (fun s ↦ hm (X s.toNNReal ω) j)

/-- Suppose $X$ is jointly measurable, $t\ge0$, and $s\mapsto v(X_s)$ is coordinatewise
nonincreasing on almost every path. If $x_j<t v_j(k)$ for any coordinate $j$, then
$F_k(t,x)=0$. Equality is not excluded: the CDF includes atoms. -/
theorem jointCDF_zero_of_lt_endpoint (μ : Measure Ω) {X : ℝ≥0 → Ω → Fin n}
    (hX : Measurable (Function.uncurry X)) (v : Fin n → Fin d → ℝ)
    (hv : ∀ᵐ ω ∂μ, Antitone (fun s ↦ v (X s ω))) {t : ℝ} (ht : 0 ≤ t)
    {x : Fin d → ℝ} {k : Fin n} {j : Fin d} (hj : x j < t * v k j) :
    jointCDF μ X v (t, x) k = 0 := by
  unfold jointCDF
  rw [← measureReal_empty (μ := μ)]
  apply measureReal_congr
  filter_upwards [hv] with ω hω
  change (X t.toNNReal ω = k ∧ occupationIntegral X v t ω ≤ x) ↔ False
  apply iff_false_intro
  rintro ⟨hk, hle⟩
  have hm (s : ℝ) (hs : s ∈ Icc 0 t) : v k j ≤ v (X s.toNNReal ω) j := by
    rw [← hk]
    exact hω (Real.toNNReal_mono hs.2) j
  have hb := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := v k j))
    (velocity_integrable hX v ht ω j) hm
  exact (not_le.mpr hj) ((by simpa [occupationIntegral] using hb :
    t * v k j ≤ occupationIntegral X v t ω j).trans (hle j))

/-- Suppose $X$ is jointly measurable, $t\ge0$, and $v_j(i)\le M_j$ in every state and
coordinate. Write $J=\{j:x_j<tM_j\}$. Then, using real-valued mass,

$$
F_k(t,x)=\mu\{\omega:X_t=k,\ L_j(t,\omega)\le x_j\text{ for all }j\in J\}.
$$

The bounds $M_j$ need not be attained. Coordinates with $x_j=tM_j$ impose no restriction;
no sign or monotonicity assumption is needed. -/
theorem jointCDF_activeCoordinates (μ : Measure Ω) {X : ℝ≥0 → Ω → Fin n}
    (hX : Measurable (Function.uncurry X)) (v : Fin n → Fin d → ℝ)
    {M : Fin d → ℝ} (hM : ∀ i, v i ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℝ) (k : Fin n) :
    jointCDF μ X v (t, x) k = μ.real {ω | X t.toNNReal ω = k ∧
      ∀ j, x j < t * M j → occupationIntegral X v t ω j ≤ x j} := by
  have hb (ω : Ω) (j : Fin d) : occupationIntegral X v t ω j ≤ t * M j :=
    integral_le_of_velocity_le hX v ht ω j (fun i ↦ hM i j)
  apply congrArg μ.real
  ext ω
  exact and_congr_right fun _ ↦ ⟨fun h j _ ↦ h j, fun h j ↦
    if hj : x j < t * M j then h j hj else (hb ω j).trans (le_of_not_gt hj)⟩

end ProbabilityTheory.FiniteStatePath
