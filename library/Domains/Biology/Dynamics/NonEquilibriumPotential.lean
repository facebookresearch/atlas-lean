/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Non-equilibrium potentials of one-species birth–death reaction networks

Stationary-law existence, concentration asymptotics, and deterministic Lyapunov behavior.
-/

@[expose] public section

namespace WantedExt.Biology.NonEquilibriumPotentialWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.SystemsBiology
open Filter MeasureTheory
open scoped BigOperators

/-- The birth polynomial $b(u) = \sum_r \kappa_r u^{y_r}$, summed over the birth reactions
$y_r S \to (y_r + 1) S$ (product count one more than the source count $y_r$); reactions with the
same source add their rate constants. -/
noncomputable def birthPolynomial {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) : Polynomial ℝ := by
  classical
  exact ∑ r, if N.prod r () = N.src r () + 1 then
    Polynomial.monomial (N.src r ()) (κ r) else 0

/-- The death polynomial $d(u) = \sum_r \kappa_r u^{y_r}$, summed over the death reactions
$y_r S \to (y_r - 1) S$ (source count $y_r \ge 1$); reactions with the same source add their rate
constants. -/
noncomputable def deathPolynomial {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) : Polynomial ℝ := by
  classical
  exact ∑ r, if N.src r () = N.prod r () + 1 then
    Polynomial.monomial (N.src r ()) (κ r) else 0

/-- The unmodified birth rate at volume `V`, using the existing mass-action propensity.
The scaling `κ r * V / V ^ source` includes the zero-order rate `κ r * V`. -/
noncomputable def birthRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i : ℕ) : ℝ := by
  classical
  exact ∑ r, if N.prod r () = N.src r () + 1 then
    propensity N (fun r => κ r * V / V ^ N.src r ()) r (fun _ => i) else 0

/-- The death rate $q^V_i = \sum_r \kappa_r V^{1 - y_r}\, i(i-1)\cdots(i - y_r + 1)$ at volume $V$
and count $i$, summed over the death reactions $y_r S \to (y_r - 1) S$, before the boundary
modification; the falling factorial is $0$ when $i < y_r$. -/
noncomputable def deathRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i : ℕ) : ℝ := by
  classical
  exact ∑ r, if N.src r () = N.prod r () + 1 then
    propensity N (fun r => κ r * V / V ^ N.src r ()) r (fun _ => i) else 0

/-- On the half-line class, replace a missing birth at its lowest state by rate `1`.
All other birth rates retain stochastic mass-action scaling. -/
noncomputable def classBirthRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i₀ i : ℕ) : ℝ :=
  if i = i₀ ∧ birthRate N κ V i = 0 then 1 else birthRate N κ V i

/-- Reflect the death rate at the fixed lowest state of the half-line class. -/
noncomputable def classDeathRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i₀ i : ℕ) : ℝ :=
  if i ≤ i₀ then 0 else deathRate N κ V i

/-- A positive stationary probability law on `{i | i₀ ≤ i}`, extended by zero below it.
Detailed balance across every adjacent pair specifies stationarity for the reflected
birth–death generator; `HasSum` includes summability and normalization. -/
def IsStationary {ρ : Type*} [Fintype ρ] (N : ReactionNetwork Unit ρ)
    (κ : ρ → ℝ) (V : ℝ) (i₀ : ℕ) (π : ℕ → ℝ) : Prop :=
  (∀ i < i₀, π i = 0) ∧ (∀ i ≥ i₀, 0 < π i) ∧ HasSum π 1 ∧
    ∀ i ≥ i₀, π i * classBirthRate N κ V i₀ i =
      π (i + 1) * classDeathRate N κ V i₀ (i + 1)

/-- The logarithm of the deterministic birth-to-death ratio. Its value at zero uses
the totalized real logarithm; changing this endpoint value does not change the integrals. -/
noncomputable def logRatio {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (u : ℝ) : ℝ :=
  Real.log ((birthPolynomial N κ).eval u / (deathPolynomial N κ).eval u)

/-- The integral $\int_0^x \ln\big(b(u)/d(u)\big)\, du$ of the logarithm of the ratio of the birth
and death polynomials, from $0$ to $x$. -/
noncomputable def primitive {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, logRatio N κ u

/-- The function $x \mapsto -\int_{x_{\max}}^{x} \ln\big(b(u)/d(u)\big)\, du$ for a base point
$x_{\max}$. -/
noncomputable def potential {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (xMax x : ℝ) : ℝ :=
  -(∫ u in xMax..x, logRatio N κ u)

section Proof

open Set
open scoped Topology Interval

section Analysis

/-- Left-endpoint Riemann sums of a function monotone on `(0, ∞)` lie below its integral. -/
private lemma sum_le_integral_of_monotoneOn {g : ℝ → ℝ} (hg : MonotoneOn g (Ioi 0))
    (hint : ∀ a b, 0 < a → 0 < b → IntervalIntegrable g volume a b) {s h : ℝ} (hs : 0 < s)
    (hh : 0 < h) (n : ℕ) :
    h * ∑ k ∈ Finset.range n, g (s + k * h) ≤ ∫ u in s..s + n * h, g u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : ∀ m : ℕ, 0 < s + m * h := fun m => by positivity
    rw [Finset.sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
      (hint _ _ hs (hpos n)) (hint _ _ (hpos n) (by exact_mod_cast hpos (n + 1)))]
    refine add_le_add ih ?_
    have hstep : s + ((n + 1 : ℕ) : ℝ) * h = s + n * h + h := by push_cast; ring
    rw [hstep]
    have hle : s + n * h ≤ s + n * h + h := by linarith
    calc h * g (s + n * h) = ∫ _ in s + n * h..s + n * h + h, g (s + n * h) := by
          simp [intervalIntegral.integral_const]
      _ ≤ ∫ u in s + n * h..s + n * h + h, g u := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (hint _ _ (hpos n) (by linarith [hpos n])) fun u hu => ?_
          exact hg (hpos n) (lt_of_lt_of_le (hpos n) hu.1) hu.1

/-- Right-endpoint Riemann sums of a function monotone on `(0, ∞)` lie above its integral. -/
private lemma integral_le_sum_of_monotoneOn {g : ℝ → ℝ} (hg : MonotoneOn g (Ioi 0))
    (hint : ∀ a b, 0 < a → 0 < b → IntervalIntegrable g volume a b) {s h : ℝ} (hs : 0 < s)
    (hh : 0 < h) (n : ℕ) :
    ∫ u in s..s + n * h, g u ≤ h * ∑ k ∈ Finset.range n, g (s + (k + 1) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : ∀ m : ℕ, 0 < s + m * h := fun m => by positivity
    rw [Finset.sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
      (hint _ _ hs (hpos n)) (hint _ _ (hpos n) (by exact_mod_cast hpos (n + 1)))]
    refine add_le_add ih ?_
    have hstep : s + ((n + 1 : ℕ) : ℝ) * h = s + n * h + h := by push_cast; ring
    have hstep' : s + ((n : ℝ) + 1) * h = s + n * h + h := by ring
    rw [hstep, hstep']
    have hle : s + n * h ≤ s + n * h + h := by linarith
    calc ∫ u in s + n * h..s + n * h + h, g u
        ≤ ∫ _ in s + n * h..s + n * h + h, g (s + n * h + h) := by
          refine intervalIntegral.integral_mono_on hle
            (hint _ _ (hpos n) (by linarith [hpos n])) intervalIntegrable_const fun u hu => ?_
          exact hg (lt_of_lt_of_le (hpos n) hu.1) (show 0 < s + n * h + h by linarith [hpos n]) hu.2
      _ = h * g (s + n * h + h) := by simp [intervalIntegral.integral_const]

/-- `log ∘ g` is interval integrable on `[0, T]` when `g` is continuous, monotone on `[0, ∞)`
and bounded below by `a u^k` with `a > 0`. -/
private lemma intervalIntegrable_log_comp {g : ℝ → ℝ} (hgc : Continuous g)
    (hmono : ∀ u v, 0 ≤ u → u ≤ v → g u ≤ g v) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (hlow : ∀ u, 0 ≤ u → a * u ^ k ≤ g u) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun u => Real.log (g u)) volume 0 T := by
  have hdom : IntervalIntegrable
      (fun u => |Real.log (g T)| + |Real.log a| + k * |Real.log u|) volume 0 T :=
    (intervalIntegrable_const.add intervalIntegrable_const).add
      ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := T)).abs.const_mul _)
  refine hdom.mono_fun' ((Real.measurable_log.comp hgc.measurable).aestronglyMeasurable) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [uIoc_of_le hT] at hu
  have hu0 : 0 < u := hu.1
  have hgpos : 0 < g u := lt_of_lt_of_le (by positivity) (hlow u hu0.le)
  have hup : Real.log (g u) ≤ Real.log (g T) :=
    Real.log_le_log hgpos (hmono u T hu0.le hu.2)
  have hlo : Real.log a + k * Real.log u ≤ Real.log (g u) := by
    have := Real.log_le_log (mul_pos ha (pow_pos hu0 k)) (hlow u hu0.le)
    rwa [Real.log_mul ha.ne' (pow_pos hu0 k).ne', Real.log_pow] at this
  rw [Real.norm_eq_abs, abs_le]
  have h1 := abs_nonneg (Real.log (g T))
  have h2 := abs_nonneg (Real.log a)
  have h3 : 0 ≤ (k : ℝ) * |Real.log u| := by positivity
  constructor
  · have : -(|Real.log a| + k * |Real.log u|) ≤ Real.log a + k * Real.log u := by
      have := neg_abs_le (Real.log a)
      have : -((k : ℝ) * |Real.log u|) ≤ k * Real.log u := by
        rw [neg_le, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      linarith
    linarith
  · linarith [le_abs_self (Real.log (g T))]

open Polynomial in
/-- Under death dominance, the birth polynomial is eventually a fixed fraction `θ < 1` of the
death polynomial shifted by any constant `c`. -/
private lemma tail_ratio (P Q : Polynomial ℝ) (hQpos : ∀ u, 0 < u → 0 < Q.eval u)
    (hQlc : 0 < Q.leadingCoeff)
    (hdom : P.natDegree < Q.natDegree ∨
      (P.natDegree = Q.natDegree ∧ P.leadingCoeff < Q.leadingCoeff)) (c : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, ∀ u, C ≤ u → P.eval u ≤ θ * Q.eval (u - c) := by
  set Qc : ℝ[X] := Q.comp (X - C c) with hQc
  have hevalc : ∀ u, Qc.eval u = Q.eval (u - c) := fun u => by simp [hQc]
  have hdegc : Qc.natDegree = Q.natDegree := by simp [hQc, natDegree_comp]
  have hlcc : Qc.leadingCoeff = Q.leadingCoeff := by
    rw [hQc, leadingCoeff_comp (by simp)]; simp
  have hpos : ∀ u, c + 1 ≤ u → 0 < Qc.eval u := fun u hu => by
    rw [hevalc]; exact hQpos _ (by linarith)
  rcases hdom with hlt | ⟨heq, hlc⟩
  · have hdeg : P.degree < Qc.degree := degree_lt_degree (by rw [hdegc]; exact hlt)
    have ho := (isLittleO_atTop_of_degree_lt P Qc hdeg).def (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨C₁, hC₁⟩ := Filter.eventually_atTop.mp ho
    refine ⟨1 / 2, by norm_num, by norm_num, max C₁ (c + 1), fun u hu => ?_⟩
    have h1 := hC₁ u (le_trans (le_max_left _ _) hu)
    have h2 := hpos u (le_trans (le_max_right _ _) hu)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2] at h1
    rw [← hevalc]
    exact le_trans (le_abs_self _) h1
  · set L := P.leadingCoeff / Q.leadingCoeff
    have hL : L < 1 := by rw [div_lt_one hQlc]; exact hlc
    have hequiv := isEquivalent_atTop_div P Qc
    have hconst : (fun x : ℝ => P.leadingCoeff / Qc.leadingCoeff *
        x ^ ((P.natDegree : ℤ) - Qc.natDegree)) = fun _ => L := by
      funext x; simp [hlcc, hdegc, heq, L]
    rw [hconst] at hequiv
    have htend : Tendsto (fun x => P.eval x / Qc.eval x) atTop (𝓝 L) :=
      hequiv.symm.tendsto_nhds tendsto_const_nhds
    set θ := (max L 0 + 1) / 2
    have hθL : L < θ := by
      have := le_max_left L 0; simp only [θ]; linarith
    have hθ1 : θ < 1 := by
      have : max L 0 < 1 := max_lt hL one_pos; simp only [θ]; linarith
    have hθ0 : 0 < θ := by
      have := le_max_right L 0; simp only [θ]; linarith
    obtain ⟨C₁, hC₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hθL))
    refine ⟨θ, hθ0, hθ1, max C₁ (c + 1), fun u hu => ?_⟩
    have h1 := hC₁ u (le_trans (le_max_left _ _) hu)
    have h2 := hpos u (le_trans (le_max_right _ _) hu)
    rw [← hevalc]
    rw [div_lt_iff₀ h2] at h1
    exact h1.le


end Analysis


variable {ρ : Type*} [Fintype ρ] (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ)

omit [Fintype ρ] in
private lemma propensity_unit (k : ρ → ℝ) (r : ρ) (i : ℕ) :
    propensity N k r (fun _ => i) = k r * ((i.descFactorial (N.src r ()) : ℕ) : ℝ) := by
  simp [propensity, ReactionNetwork.propensity]

private lemma eval_birthPolynomial (u : ℝ) :
    (birthPolynomial N κ).eval u =
      ∑ r, if N.prod r () = N.src r () + 1 then κ r * u ^ N.src r () else 0 := by
  classical
  simp only [birthPolynomial, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

private lemma eval_deathPolynomial (u : ℝ) :
    (deathPolynomial N κ).eval u =
      ∑ r, if N.src r () = N.prod r () + 1 then κ r * u ^ N.src r () else 0 := by
  classical
  simp only [deathPolynomial, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

private lemma birthRate_eq (V : ℝ) (i : ℕ) :
    birthRate N κ V i = ∑ r, if N.prod r () = N.src r () + 1 then
      κ r * V / V ^ N.src r () * ((i.descFactorial (N.src r ()) : ℕ) : ℝ) else 0 := by
  classical
  simp only [birthRate]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [propensity_unit]

private lemma deathRate_eq (V : ℝ) (i : ℕ) :
    deathRate N κ V i = ∑ r, if N.src r () = N.prod r () + 1 then
      κ r * V / V ^ N.src r () * ((i.descFactorial (N.src r ()) : ℕ) : ℝ) else 0 := by
  classical
  simp only [deathRate]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [propensity_unit]

/-- The largest source count, bounded by the sum of all source counts. -/
private noncomputable def srcBound : ℕ := ∑ r, N.src r ()

private lemma src_le_srcBound (r : ρ) : N.src r () ≤ srcBound N :=
  Finset.single_le_sum (f := fun r => N.src r ()) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- A mass-action term `κ V / V^y · i^{(y)}` lies between `V κ ((i + 1 - Y)/V)^y` and
`V κ (i/V)^y` when `y ≤ Y`. -/
private lemma term_bounds {k V : ℝ} (hk : 0 ≤ k) (hV : 0 < V) {y Y i : ℕ} (hy : y ≤ Y) :
    V * (k * ((((i + 1 - Y : ℕ) : ℝ)) / V) ^ y) ≤
        k * V / V ^ y * ((i.descFactorial y : ℕ) : ℝ) ∧
      k * V / V ^ y * ((i.descFactorial y : ℕ) : ℝ) ≤ V * (k * ((i : ℝ) / V) ^ y) := by
  have hVy : 0 < V ^ y := pow_pos hV y
  have e1 : ∀ t : ℝ, V * (k * (t / V) ^ y) = k * V / V ^ y * t ^ y := by
    intro t; rw [div_pow]; field_simp
  rw [e1, e1]
  have hc : 0 ≤ k * V / V ^ y := div_nonneg (mul_nonneg hk hV.le) hVy.le
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hc
    have h1 : (i + 1 - Y) ^ y ≤ i.descFactorial y :=
      le_trans (Nat.pow_le_pow_left (by omega) y) (Nat.pow_sub_le_descFactorial i y)
    exact_mod_cast h1
  · refine mul_le_mul_of_nonneg_left ?_ hc
    exact_mod_cast Nat.descFactorial_le_pow i y

variable {κ}

private lemma birthRate_bounds (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 0 < V) (i : ℕ) :
    V * (birthPolynomial N κ).eval (((i + 1 - srcBound N : ℕ) : ℝ) / V) ≤ birthRate N κ V i ∧
      birthRate N κ V i ≤ V * (birthPolynomial N κ).eval ((i : ℝ) / V) := by
  classical
  rw [eval_birthPolynomial, eval_birthPolynomial, birthRate_eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact (term_bounds (hκ r) hV (src_le_srcBound N r)).1
    · simp
  · refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact (term_bounds (hκ r) hV (src_le_srcBound N r)).2
    · simp

private lemma deathRate_bounds (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 0 < V) (i : ℕ) :
    V * (deathPolynomial N κ).eval (((i + 1 - srcBound N : ℕ) : ℝ) / V) ≤ deathRate N κ V i ∧
      deathRate N κ V i ≤ V * (deathPolynomial N κ).eval ((i : ℝ) / V) := by
  classical
  rw [eval_deathPolynomial, eval_deathPolynomial, deathRate_eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact (term_bounds (hκ r) hV (src_le_srcBound N r)).1
    · simp
  · refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact (term_bounds (hκ r) hV (src_le_srcBound N r)).2
    · simp

private lemma eval_birthPolynomial_pos (hκ : ∀ r, 0 ≤ κ r)
    (hbirth : ∃ r, 0 < κ r ∧ N.prod r () = N.src r () + 1) {u : ℝ} (hu : 0 < u) :
    0 < (birthPolynomial N κ).eval u := by
  classical
  obtain ⟨r₀, hr₀, hb⟩ := hbirth
  rw [eval_birthPolynomial]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun r =>
    if N.prod r () = N.src r () + 1 then κ r * u ^ N.src r () else 0)
    (fun r _ => by
      split_ifs
      · exact mul_nonneg (hκ r) (pow_nonneg hu.le _)
      · exact le_rfl) (Finset.mem_univ r₀))
  simp only [hb, ↓reduceIte]
  exact mul_pos hr₀ (pow_pos hu _)

private lemma eval_deathPolynomial_pos (hκ : ∀ r, 0 ≤ κ r)
    (hdeath : ∃ r, 0 < κ r ∧ N.src r () = N.prod r () + 1) {u : ℝ} (hu : 0 < u) :
    0 < (deathPolynomial N κ).eval u := by
  classical
  obtain ⟨r₀, hr₀, hb⟩ := hdeath
  rw [eval_deathPolynomial]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun r =>
    if N.src r () = N.prod r () + 1 then κ r * u ^ N.src r () else 0)
    (fun r _ => by
      split_ifs
      · exact mul_nonneg (hκ r) (pow_nonneg hu.le _)
      · exact le_rfl) (Finset.mem_univ r₀))
  simp only [hb, ↓reduceIte]
  exact mul_pos hr₀ (pow_pos hu _)

private lemma eval_birthPolynomial_mono (hκ : ∀ r, 0 ≤ κ r) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (birthPolynomial N κ).eval u ≤ (birthPolynomial N κ).eval v := by
  classical
  rw [eval_birthPolynomial, eval_birthPolynomial]
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (hκ r)
  · exact le_rfl

private lemma eval_deathPolynomial_mono (hκ : ∀ r, 0 ≤ κ r) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (deathPolynomial N κ).eval u ≤ (deathPolynomial N κ).eval v := by
  classical
  rw [eval_deathPolynomial, eval_deathPolynomial]
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (hκ r)
  · exact le_rfl

/-- The deterministic field of a unit-step network is birth minus death. -/
private lemma massActionField_eq
    (hstep : ∀ r, N.prod r () = N.src r () + 1 ∨ N.src r () = N.prod r () + 1) (x : ℝ) :
    N.massActionField κ (fun _ => x) () =
      (birthPolynomial N κ).eval x - (deathPolynomial N κ).eval x := by
  classical
  rw [eval_birthPolynomial, eval_deathPolynomial, ← Finset.sum_sub_distrib]
  simp only [ReactionNetwork.massActionField]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases hstep r with h | h
  · have h' : ¬ N.src r () = N.prod r () + 1 := by omega
    have hc : ((N.prod r () : ℕ) : ℝ) - (N.src r () : ℝ) = 1 := by rw [h]; push_cast; ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      Fintype.prod_unique, hc]
    simp
  · have h' : ¬ N.prod r () = N.src r () + 1 := by omega
    have hc : ((N.prod r () : ℕ) : ℝ) - (N.src r () : ℝ) = -1 := by rw [h]; push_cast; ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      Fintype.prod_unique, hc]
    simp

section Potential

variable {N}

private lemma coeff_deathPolynomial_nonneg (hκ : ∀ r, 0 ≤ κ r) (k : ℕ) :
    0 ≤ (deathPolynomial N κ).coeff k := by
  classical
  simp only [deathPolynomial, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · rw [Polynomial.coeff_monomial]
    by_cases hk : N.src r () = k
    · simp [hk, hκ r]
    · simp [hk]
  · simp

private lemma leadingCoeff_deathPolynomial_pos (hκ : ∀ r, 0 ≤ κ r)
    (hdeath : ∃ r, 0 < κ r ∧ N.src r () = N.prod r () + 1) :
    0 < (deathPolynomial N κ).leadingCoeff := by
  have hne : deathPolynomial N κ ≠ 0 := by
    intro h
    have := eval_deathPolynomial_pos N hκ hdeath one_pos
    rw [h] at this
    simp at this
  exact lt_of_le_of_ne (coeff_deathPolynomial_nonneg hκ _)
    (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hne))

private lemma birth_term_le (hκ : ∀ r, 0 ≤ κ r) {r : ρ} (hb : N.prod r () = N.src r () + 1) {u : ℝ}
    (hu : 0 ≤ u) : κ r * u ^ N.src r () ≤ (birthPolynomial N κ).eval u := by
  classical
  rw [eval_birthPolynomial]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun r =>
    if N.prod r () = N.src r () + 1 then κ r * u ^ N.src r () else 0)
    (fun r _ => by
      split_ifs
      · exact mul_nonneg (hκ r) (pow_nonneg hu _)
      · exact le_rfl) (Finset.mem_univ r))
  simp [hb]

private lemma death_term_le (hκ : ∀ r, 0 ≤ κ r) {r : ρ} (hb : N.src r () = N.prod r () + 1) {u : ℝ}
    (hu : 0 ≤ u) : κ r * u ^ N.src r () ≤ (deathPolynomial N κ).eval u := by
  classical
  rw [eval_deathPolynomial]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun r =>
    if N.src r () = N.prod r () + 1 then κ r * u ^ N.src r () else 0)
    (fun r _ => by
      split_ifs
      · exact mul_nonneg (hκ r) (pow_nonneg hu _)
      · exact le_rfl) (Finset.mem_univ r))
  simp [hb]

variable (N κ)

/-- `log b(u)`. -/
private noncomputable def logB (u : ℝ) : ℝ := Real.log ((birthPolynomial N κ).eval u)

/-- `log d(u)`. -/
private noncomputable def logD (u : ℝ) : ℝ := Real.log ((deathPolynomial N κ).eval u)

/-- `∫_0^t log b`. -/
private noncomputable def primB (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, logB N κ u

/-- `∫_0^t log d`. -/
private noncomputable def primD (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, logD N κ u

variable {N κ}

/-- The standing hypotheses on the rate constants used below. -/
private structure Hyp (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ κ r
  birth : ∃ r, 0 < κ r ∧ N.prod r () = N.src r () + 1
  death : ∃ r, 0 < κ r ∧ N.src r () = N.prod r () + 1

private lemma logB_int0 (h : Hyp N κ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (logB N κ) volume 0 T := by
  obtain ⟨r, hr, hb⟩ := h.birth
  exact intervalIntegrable_log_comp (Polynomial.continuous _)
    (fun u v hu huv => eval_birthPolynomial_mono N h.nonneg hu huv) hr (N.src r ())
    (fun u hu => birth_term_le h.nonneg hb hu) hT

private lemma logD_int0 (h : Hyp N κ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (logD N κ) volume 0 T := by
  obtain ⟨r, hr, hb⟩ := h.death
  exact intervalIntegrable_log_comp (Polynomial.continuous _)
    (fun u v hu huv => eval_deathPolynomial_mono N h.nonneg hu huv) hr (N.src r ())
    (fun u hu => death_term_le h.nonneg hb hu) hT

private lemma logB_int (h : Hyp N κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (logB N κ) volume a b :=
  (logB_int0 h ha).symm.trans (logB_int0 h hb)

private lemma logD_int (h : Hyp N κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (logD N κ) volume a b :=
  (logD_int0 h ha).symm.trans (logD_int0 h hb)

private lemma logB_mono (h : Hyp N κ) : MonotoneOn (logB N κ) (Ioi 0) := fun _ hu _ _ huv =>
  Real.log_le_log (eval_birthPolynomial_pos N h.nonneg h.birth hu)
    (eval_birthPolynomial_mono N h.nonneg (le_of_lt hu) huv)

private lemma logD_mono (h : Hyp N κ) : MonotoneOn (logD N κ) (Ioi 0) := fun _ hu _ _ huv =>
  Real.log_le_log (eval_deathPolynomial_pos N h.nonneg h.death hu)
    (eval_deathPolynomial_mono N h.nonneg (le_of_lt hu) huv)

private lemma primB_contOn (h : Hyp N κ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (primB N κ) (Icc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval' (logB_int0 h hT)
    (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  rwa [uIcc_of_le hT] at this

private lemma primD_contOn (h : Hyp N κ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (primD N κ) (Icc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval' (logD_int0 h hT)
    (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  rwa [uIcc_of_le hT] at this

private lemma logRatio_eq (h : Hyp N κ) {u : ℝ} (hu : 0 < u) :
    logRatio N κ u = logB N κ u - logD N κ u :=
  Real.log_div (eval_birthPolynomial_pos N h.nonneg h.birth hu).ne'
    (eval_deathPolynomial_pos N h.nonneg h.death hu).ne'

private lemma eqOn_logRatio (h : Hyp N κ) {y : ℝ} (hy : 0 ≤ y) :
    EqOn (fun u => logB N κ u - logD N κ u) (logRatio N κ) (Ι 0 y) := by
  intro u hu
  rw [uIoc_of_le hy] at hu
  exact (logRatio_eq h hu.1).symm

private lemma logRatio_int0 (h : Hyp N κ) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (logRatio N κ) volume 0 y :=
  (intervalIntegrable_congr (eqOn_logRatio h hy)).mp ((logB_int0 h hy).sub (logD_int0 h hy))

private lemma primitive_eq (h : Hyp N κ) {x : ℝ} (hx : 0 ≤ x) :
    primitive N κ x = primB N κ x - primD N κ x := by
  rw [primB, primD, ← intervalIntegral.integral_sub (logB_int0 h hx) (logD_int0 h hx), primitive]
  exact (intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun u hu => eqOn_logRatio h hx hu)).symm

/-- `∫_a^b log b = B(b) - B(a)` for `a, b ≥ 0`. -/
private lemma integral_logB (h : Hyp N κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in a..b, logB N κ u = primB N κ b - primB N κ a :=
  (intervalIntegral.integral_interval_sub_left (logB_int0 h hb) (logB_int0 h ha)).symm

private lemma integral_logD (h : Hyp N κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in a..b, logD N κ u = primD N κ b - primD N κ a :=
  (intervalIntegral.integral_interval_sub_left (logD_int0 h hb) (logD_int0 h ha)).symm

end Potential

section Discrete

variable (κ)

/-- The logarithm of the ratio of consecutive stationary weights, `log (b̃(j) / d̃(j+1))`. -/
private noncomputable def lr (V : ℝ) (i₀ j : ℕ) : ℝ :=
  Real.log (classBirthRate N κ V i₀ j / classDeathRate N κ V i₀ (j + 1))

variable {N κ}

private lemma classBirthRate_of_lt {V : ℝ} {i₀ j : ℕ} (hj : i₀ < j) :
    classBirthRate N κ V i₀ j = birthRate N κ V j := by
  unfold classBirthRate
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by omega))]

private lemma classDeathRate_of_lt {V : ℝ} {i₀ j : ℕ} (hj : i₀ < j) :
    classDeathRate N κ V i₀ j = deathRate N κ V j := by
  unfold classDeathRate
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private lemma lr_bounds (h : Hyp N κ) {V : ℝ} (hV : 0 < V) {i₀ j : ℕ} (hj0 : i₀ < j)
    (hjY : srcBound N ≤ j) :
    logB N κ (((j + 1 - srcBound N : ℕ) : ℝ) / V) - logD N κ (((j + 1 : ℕ) : ℝ) / V) ≤
        lr N κ V i₀ j ∧
      lr N κ V i₀ j ≤
        logB N κ ((j : ℝ) / V) - logD N κ (((j + 1 + 1 - srcBound N : ℕ) : ℝ) / V) := by
  rw [lr, classBirthRate_of_lt hj0, classDeathRate_of_lt (by omega : i₀ < j + 1)]
  obtain ⟨hB1, hB2⟩ := birthRate_bounds N h.nonneg hV j
  obtain ⟨hD1, hD2⟩ := deathRate_bounds N h.nonneg hV (j + 1)
  have hpos1 : 0 < (((j + 1 - srcBound N : ℕ) : ℝ)) / V := by
    have : 1 ≤ j + 1 - srcBound N := by omega
    exact div_pos (by exact_mod_cast (show 0 < j + 1 - srcBound N by omega)) hV
  have hpos2 : 0 < (((j + 1 + 1 - srcBound N : ℕ) : ℝ)) / V :=
    div_pos (by exact_mod_cast (show 0 < j + 1 + 1 - srcBound N by omega)) hV
  have hpos3 : 0 < ((j : ℝ)) / V := div_pos (by exact_mod_cast (show 0 < j by omega)) hV
  have hpos4 : 0 < (((j + 1 : ℕ) : ℝ)) / V := div_pos (by positivity) hV
  have hb1 := eval_birthPolynomial_pos N h.nonneg h.birth hpos1
  have hb3 := eval_birthPolynomial_pos N h.nonneg h.birth hpos3
  have hd2 := eval_deathPolynomial_pos N h.nonneg h.death hpos2
  have hd4 := eval_deathPolynomial_pos N h.nonneg h.death hpos4
  have hBpos : 0 < birthRate N κ V j := lt_of_lt_of_le (mul_pos hV hb1) hB1
  have hDpos : 0 < deathRate N κ V (j + 1) := lt_of_lt_of_le (mul_pos hV hd2) hD1
  rw [Real.log_div hBpos.ne' hDpos.ne']
  have e : ∀ t : ℝ, 0 < t → Real.log (V * t) = Real.log V + Real.log t := fun t ht =>
    Real.log_mul hV.ne' ht.ne'
  unfold logB logD
  constructor
  · have h1 : Real.log (V * (birthPolynomial N κ).eval (((j + 1 - srcBound N : ℕ) : ℝ) / V)) ≤
        Real.log (birthRate N κ V j) := Real.log_le_log (mul_pos hV hb1) hB1
    have h2 : Real.log (deathRate N κ V (j + 1)) ≤
        Real.log (V * (deathPolynomial N κ).eval (((j + 1 : ℕ) : ℝ) / V)) :=
      Real.log_le_log hDpos hD2
    rw [e _ hb1] at h1
    rw [e _ hd4] at h2
    linarith
  · have h1 : Real.log (birthRate N κ V j) ≤
        Real.log (V * (birthPolynomial N κ).eval ((j : ℝ) / V)) := Real.log_le_log hBpos hB2
    have h2 : Real.log (V * (deathPolynomial N κ).eval
        (((j + 1 + 1 - srcBound N : ℕ) : ℝ) / V)) ≤ Real.log (deathRate N κ V (j + 1)) :=
      Real.log_le_log (mul_pos hV hd2) hD1
    rw [e _ hb3] at h1
    rw [e _ hd2] at h2
    linarith

/-- Riemann-sum control of the log-ratio sums beyond `A = i₀ + 1 + Y`. -/
private lemma sum_lr_bounds (h : Hyp N κ) {V : ℝ} (hV : 0 < V) (i₀ i : ℕ)
    (hi : i₀ + 1 + srcBound N ≤ i) :
    V * ((primB N κ (((i : ℝ) - srcBound N) / V) -
          primB N κ (((i₀ + 1 + srcBound N : ℕ) - (srcBound N : ℝ)) / V)) -
        (primD N κ (((i : ℝ) + 1) / V) -
          primD N κ (((i₀ + 1 + srcBound N : ℕ) + 1 : ℝ) / V))) ≤
        ∑ j ∈ Finset.Ico (i₀ + 1 + srcBound N) i, lr N κ V i₀ j ∧
      ∑ j ∈ Finset.Ico (i₀ + 1 + srcBound N) i, lr N κ V i₀ j ≤
        V * ((primB N κ ((i : ℝ) / V) - primB N κ (((i₀ + 1 + srcBound N : ℕ) : ℝ) / V)) -
          (primD N κ (((i : ℝ) + 1 - srcBound N) / V) -
            primD N κ (((i₀ + 1 + srcBound N : ℕ) + 1 - srcBound N : ℝ) / V))) := by
  set Y := srcBound N with hY
  set A := i₀ + 1 + Y with hA
  set n := i - A with hn
  have hiA : (i : ℝ) = A + n := by rw [hn, Nat.cast_sub hi]; ring
  have hV' : 0 < 1 / V := by positivity
  rw [Finset.sum_Ico_eq_sum_range]
  have hAY : (Y : ℝ) + 1 ≤ A := by rw [hA]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i₀]
  have hc1 : ∀ k : ℕ, (((A + k + 1 - Y : ℕ) : ℝ)) / V = ((A : ℝ) - Y) / V + (k + 1) * (1 / V) :=
    fun k => by rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have hc2 : ∀ k : ℕ, (((A + k + 1 : ℕ) : ℝ)) / V = ((A : ℝ) + 1) / V + k * (1 / V) :=
    fun k => by push_cast; field_simp; ring
  have hc3 : ∀ k : ℕ, (((A + k : ℕ) : ℝ)) / V = (A : ℝ) / V + k * (1 / V) :=
    fun k => by push_cast; field_simp
  have hc4 : ∀ k : ℕ, (((A + k + 1 + 1 - Y : ℕ) : ℝ)) / V =
      ((A : ℝ) + 1 - Y) / V + (k + 1) * (1 / V) :=
    fun k => by rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have hs1 : 0 < ((A : ℝ) - Y) / V := div_pos (by linarith) hV
  have hs2 : 0 < ((A : ℝ) + 1) / V := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) A]) hV
  have hs3 : 0 < (A : ℝ) / V := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) Y]) hV
  have hs4 : 0 < ((A : ℝ) + 1 - Y) / V := div_pos (by linarith) hV
  have hintB : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (logB N κ) volume a b :=
    fun a b ha hb => logB_int h ha.le hb.le
  have hintD : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (logD N κ) volume a b :=
    fun a b ha hb => logD_int h ha.le hb.le
  have hend : ∀ c : ℝ, c / V + n * (1 / V) = (c + n) / V := fun c => by field_simp
  have RBl := integral_le_sum_of_monotoneOn (logB_mono h) hintB hs1 hV' n
  have RDu := sum_le_integral_of_monotoneOn (logD_mono h) hintD hs2 hV' n
  have RBu := sum_le_integral_of_monotoneOn (logB_mono h) hintB hs3 hV' n
  have RDl := integral_le_sum_of_monotoneOn (logD_mono h) hintD hs4 hV' n
  rw [hend] at RBl RDu RBu RDl
  have hnn : ∀ c : ℝ, 0 ≤ c → 0 ≤ (c + n) / V := fun c hc => by positivity
  rw [integral_logB h hs1.le (by have := hnn ((A : ℝ) - Y) (by linarith); exact this)] at RBl
  rw [integral_logD h hs2.le (hnn _ hs2.le |> fun _ => by
    have := hnn ((A : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) A]); exact this)] at RDu
  rw [integral_logB h hs3.le (by have := hnn (A : ℝ) (by positivity); exact this)] at RBu
  rw [integral_logD h hs4.le (by have := hnn ((A : ℝ) + 1 - Y) (by linarith); exact this)] at RDl
  have eA1 : ((A : ℝ) - Y + n) = (i : ℝ) - Y := by rw [hiA]; ring
  have eA2 : ((A : ℝ) + 1 + n) = (i : ℝ) + 1 := by rw [hiA]; ring
  have eA3 : ((A : ℝ) + n) = (i : ℝ) := by rw [hiA]
  have eA4 : ((A : ℝ) + 1 - Y + n) = (i : ℝ) + 1 - Y := by rw [hiA]; ring
  rw [eA1] at RBl
  rw [eA2] at RDu
  rw [eA3] at RBu
  rw [eA4] at RDl
  have hlr : ∀ k ∈ Finset.range n,
      logB N κ (((A : ℝ) - Y) / V + (k + 1) * (1 / V)) -
          logD N κ (((A : ℝ) + 1) / V + k * (1 / V)) ≤ lr N κ V i₀ (A + k) ∧
        lr N κ V i₀ (A + k) ≤
          logB N κ ((A : ℝ) / V + k * (1 / V)) -
            logD N κ (((A : ℝ) + 1 - Y) / V + (k + 1) * (1 / V)) := by
    intro k _
    have := lr_bounds h hV (j := A + k) (i₀ := i₀) (by omega) (by omega)
    rw [← hY, hc1, hc2, hc3, hc4] at this
    exact this
  have hsum1 := Finset.sum_le_sum fun k hk => (hlr k hk).1
  have hsum2 := Finset.sum_le_sum fun k hk => (hlr k hk).2
  rw [Finset.sum_sub_distrib] at hsum1 hsum2
  have hVinv : V * (1 / V) = 1 := by field_simp
  constructor
  · have k1 : V * (primB N κ (((i : ℝ) - Y) / V) - primB N κ (((A : ℝ) - Y) / V)) ≤
        ∑ k ∈ Finset.range n, logB N κ (((A : ℝ) - Y) / V + (k + 1) * (1 / V)) := by
      have := mul_le_mul_of_nonneg_left RBl hV.le
      rwa [← mul_assoc, hVinv, one_mul] at this
    have k2 : ∑ k ∈ Finset.range n, logD N κ (((A : ℝ) + 1) / V + k * (1 / V)) ≤
        V * (primD N κ (((i : ℝ) + 1) / V) - primD N κ (((A : ℝ) + 1) / V)) := by
      have := mul_le_mul_of_nonneg_left RDu hV.le
      rwa [← mul_assoc, hVinv, one_mul] at this
    nlinarith
  · have k1 : ∑ k ∈ Finset.range n, logB N κ ((A : ℝ) / V + k * (1 / V)) ≤
        V * (primB N κ ((i : ℝ) / V) - primB N κ ((A : ℝ) / V)) := by
      have := mul_le_mul_of_nonneg_left RBu hV.le
      rwa [← mul_assoc, hVinv, one_mul] at this
    have k2 : V * (primD N κ (((i : ℝ) + 1 - Y) / V) - primD N κ (((A : ℝ) + 1 - Y) / V)) ≤
        ∑ k ∈ Finset.range n, logD N κ (((A : ℝ) + 1 - Y) / V + (k + 1) * (1 / V)) := by
      have := mul_le_mul_of_nonneg_left RDl hV.le
      rwa [← mul_assoc, hVinv, one_mul] at this
    nlinarith

end Discrete

section Rates

variable {N}

private lemma birthRate_eq_scaled (V : ℝ) (j : ℕ) :
    birthRate N κ V j = ∑ r, V / V ^ N.src r () *
      (if N.prod r () = N.src r () + 1 then
        κ r * ((j.descFactorial (N.src r ()) : ℕ) : ℝ) else 0) := by
  rw [birthRate_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

private lemma deathRate_eq_scaled (V : ℝ) (j : ℕ) :
    deathRate N κ V j = ∑ r, V / V ^ N.src r () *
      (if N.src r () = N.prod r () + 1 then
        κ r * ((j.descFactorial (N.src r ()) : ℕ) : ℝ) else 0) := by
  rw [deathRate_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- A sum `∑ (V / V^{y_r}) c_r` with `c_r ≥ 0` is positive iff `∑ c_r` is. -/
private lemma scaled_sum_pos_iff {V : ℝ} (hV : 0 < V) (y : ρ → ℕ) {c : ρ → ℝ} (hc : ∀ r, 0 ≤ c r) :
    0 < ∑ r, V / V ^ y r * c r ↔ 0 < ∑ r, c r := by
  rw [Finset.sum_pos_iff_of_nonneg (fun r _ => mul_nonneg (by positivity) (hc r)),
    Finset.sum_pos_iff_of_nonneg (fun r _ => hc r)]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, pos_of_mul_pos_right h (by positivity)⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, mul_pos (by positivity) h⟩

private lemma scaled_sum_bounds {V : ℝ} (hV : 1 ≤ V) {y : ρ → ℕ} {Y : ℕ} (hy : ∀ r, y r ≤ Y)
    {c : ρ → ℝ} (hc : ∀ r, 0 ≤ c r) :
    V / V ^ Y * ∑ r, c r ≤ ∑ r, V / V ^ y r * c r ∧ ∑ r, V / V ^ y r * c r ≤ V * ∑ r, c r := by
  have hV0 : 0 < V := by linarith
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (hc r)
    exact div_le_div_of_nonneg_left hV0.le (by positivity) (pow_le_pow_right₀ hV (hy r))
  · refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (hc r)
    exact div_le_self hV0.le (one_le_pow₀ hV)

omit [Fintype ρ] in
private lemma birth_coeff_nonneg (hκ : ∀ r, 0 ≤ κ r) (j : ℕ) (r : ρ) :
    0 ≤ (if N.prod r () = N.src r () + 1 then
      κ r * ((j.descFactorial (N.src r ()) : ℕ) : ℝ) else 0) := by
  split_ifs
  · exact mul_nonneg (hκ r) (Nat.cast_nonneg _)
  · exact le_rfl

omit [Fintype ρ] in
private lemma death_coeff_nonneg (hκ : ∀ r, 0 ≤ κ r) (j : ℕ) (r : ρ) :
    0 ≤ (if N.src r () = N.prod r () + 1 then
      κ r * ((j.descFactorial (N.src r ()) : ℕ) : ℝ) else 0) := by
  split_ifs
  · exact mul_nonneg (hκ r) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma birthRate_one (j : ℕ) : birthRate N κ 1 j = ∑ r,
    (if N.prod r () = N.src r () + 1 then
      κ r * ((j.descFactorial (N.src r ()) : ℕ) : ℝ) else 0) := by
  rw [birthRate_eq_scaled]; simp

private lemma deathRate_one (j : ℕ) : deathRate N κ 1 j = ∑ r,
    (if N.src r () = N.prod r () + 1 then
      κ r * ((j.descFactorial (N.src r ()) : ℕ) : ℝ) else 0) := by
  rw [deathRate_eq_scaled]; simp

private lemma birthRate_pos_iff (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 0 < V) (j : ℕ) :
    0 < birthRate N κ V j ↔ 0 < birthRate N κ 1 j := by
  rw [birthRate_one, birthRate_eq_scaled V]
  exact scaled_sum_pos_iff hV _ (birth_coeff_nonneg hκ j)

private lemma deathRate_pos_iff (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 0 < V) (j : ℕ) :
    0 < deathRate N κ V j ↔ 0 < deathRate N κ 1 j := by
  rw [deathRate_one, deathRate_eq_scaled V]
  exact scaled_sum_pos_iff hV _ (death_coeff_nonneg hκ j)

private lemma birthRate_nonneg (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 0 < V) (j : ℕ) :
    0 ≤ birthRate N κ V j := by
  rw [birthRate_eq_scaled]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (birth_coeff_nonneg hκ j r)

private lemma birthRate_scale (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 1 ≤ V) (j : ℕ) :
    V / V ^ srcBound N * birthRate N κ 1 j ≤ birthRate N κ V j ∧
      birthRate N κ V j ≤ V * birthRate N κ 1 j := by
  rw [birthRate_one, birthRate_eq_scaled V]
  exact scaled_sum_bounds hV (src_le_srcBound N) (birth_coeff_nonneg hκ j)

private lemma deathRate_scale (hκ : ∀ r, 0 ≤ κ r) {V : ℝ} (hV : 1 ≤ V) (j : ℕ) :
    V / V ^ srcBound N * deathRate N κ 1 j ≤ deathRate N κ V j ∧
      deathRate N κ V j ≤ V * deathRate N κ 1 j := by
  rw [deathRate_one, deathRate_eq_scaled V]
  exact scaled_sum_bounds hV (src_le_srcBound N) (death_coeff_nonneg hκ j)

private lemma one_le_srcBound (h : Hyp N κ) : 1 ≤ srcBound N := by
  obtain ⟨r, -, hr⟩ := h.death
  have := src_le_srcBound N r
  omega

/-- The class rates used by the stationary law are positive on `{i | i₀ ≤ i}`. -/
private lemma classRates_pos (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    {V : ℝ} (hV : 0 < V) {j : ℕ} (hj : i₀ ≤ j) :
    0 < classBirthRate N κ V i₀ j ∧ 0 < classDeathRate N κ V i₀ (j + 1) := by
  constructor
  · unfold classBirthRate
    split_ifs with hc
    · exact one_pos
    · rcases Nat.lt_or_ge i₀ j with hlt | hge
      · exact (birthRate_pos_iff h.nonneg hV j).mpr (hclass j hlt).1
      · have hj' : j = i₀ := le_antisymm hge hj
        exact lt_of_le_of_ne (birthRate_nonneg h.nonneg hV j) (fun h0 => hc ⟨hj', h0.symm⟩)
  · rw [classDeathRate_of_lt (by omega)]
    exact (deathRate_pos_iff h.nonneg hV (j + 1)).mpr (hclass (j + 1) (by omega)).2

private lemma classBirthRate_scale (h : Hyp N κ) {i₀ : ℕ} {V : ℝ} (hV : 1 ≤ V) (j : ℕ) :
    V / V ^ srcBound N * classBirthRate N κ 1 i₀ j ≤ classBirthRate N κ V i₀ j ∧
      classBirthRate N κ V i₀ j ≤ V * classBirthRate N κ 1 i₀ j := by
  have hV0 : 0 < V := by linarith
  have hiff : birthRate N κ V j = 0 ↔ birthRate N κ 1 j = 0 := by
    have h1 := birthRate_pos_iff (N := N) h.nonneg hV0 j
    have h2 := birthRate_nonneg (N := N) h.nonneg hV0 j
    have h3 := birthRate_nonneg (N := N) h.nonneg one_pos j
    constructor
    · intro h0; by_contra hne
      exact absurd (h1.mpr (lt_of_le_of_ne h3 (Ne.symm hne))) (by simp [h0])
    · intro h0; by_contra hne; exact absurd (h1.mp (lt_of_le_of_ne h2 (Ne.symm hne))) (by simp [h0])
  unfold classBirthRate
  by_cases hc : j = i₀ ∧ birthRate N κ 1 j = 0
  · have hc' : j = i₀ ∧ birthRate N κ V j = 0 := ⟨hc.1, hiff.mpr hc.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
    have hY := one_le_srcBound h
    constructor
    · rw [mul_one, div_le_one (by positivity)]
      calc V = V ^ 1 := (pow_one V).symm
        _ ≤ V ^ srcBound N := pow_le_pow_right₀ hV hY
    · linarith
  · have hc' : ¬ (j = i₀ ∧ birthRate N κ V j = 0) := fun h' => hc ⟨h'.1, hiff.mp h'.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]
    exact birthRate_scale h.nonneg hV j

end Rates

section Stationary

variable {N}

variable (N κ) in
/-- `∑_{i₀ ≤ j < i} log (b̃(j) / d̃(j+1))`. -/
private noncomputable def psum (V : ℝ) (i₀ i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i₀ i, lr N κ V i₀ j

variable (N κ) in
/-- The unnormalized stationary weights. -/
private noncomputable def wt (V : ℝ) (i₀ i : ℕ) : ℝ :=
  if i₀ ≤ i then Real.exp (psum N κ V i₀ i) else 0

private lemma psum_succ {V : ℝ} {i₀ i : ℕ} (hi : i₀ ≤ i) :
    psum N κ V i₀ (i + 1) = psum N κ V i₀ i + lr N κ V i₀ i := by
  rw [psum, psum, Finset.sum_Ico_succ_top hi]

private lemma wt_nonneg (V : ℝ) (i₀ i : ℕ) : 0 ≤ wt N κ V i₀ i := by
  unfold wt; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma wt_of_le {V : ℝ} {i₀ i : ℕ} (hi : i₀ ≤ i) :
    wt N κ V i₀ i = Real.exp (psum N κ V i₀ i) := by
  rw [wt, ite_eq_left_of_eq_true _ _ (eq_true hi)]

private lemma wt_succ (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    {V : ℝ} (hV : 0 < V) {i : ℕ} (hi : i₀ ≤ i) :
    wt N κ V i₀ (i + 1) = wt N κ V i₀ i *
      (classBirthRate N κ V i₀ i / classDeathRate N κ V i₀ (i + 1)) := by
  obtain ⟨hb, hd⟩ := classRates_pos h hclass hV hi
  rw [wt_of_le hi, wt_of_le (by omega), psum_succ hi, Real.exp_add, lr,
    Real.exp_log (div_pos hb hd)]

private lemma stationary_eq (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    {V : ℝ} (hV : 0 < V) {π : ℕ → ℝ} (hπ : IsStationary N κ V i₀ π) (i : ℕ) :
    π i = π i₀ * wt N κ V i₀ i := by
  rcases Nat.lt_or_ge i i₀ with hlt | hge
  · rw [hπ.1 i hlt, wt, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
  · induction i, hge using Nat.le_induction with
    | base => rw [wt_of_le le_rfl, psum, Finset.Ico_self, Finset.sum_empty, Real.exp_zero,
        mul_one]
    | succ i hi ih =>
      obtain ⟨hb, hd⟩ := classRates_pos h hclass hV hi
      have hdb := hπ.2.2.2 i hi
      rw [wt_succ h hclass hV hi, ← mul_assoc, ← ih]
      field_simp
      linarith

private lemma hasSum_wt (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    {V : ℝ} (hV : 0 < V) {π : ℕ → ℝ} (hπ : IsStationary N κ V i₀ π) :
    HasSum (wt N κ V i₀) (π i₀)⁻¹ := by
  have hpos : 0 < π i₀ := hπ.2.1 i₀ le_rfl
  have := hπ.2.2.1.mul_left (π i₀)⁻¹
  rw [mul_one] at this
  convert this using 1
  funext i
  rw [stationary_eq h hclass hV hπ i]
  field_simp

/-- Eventually the consecutive weight ratio is at most `θ < 1`. -/
private lemma lr_le_log (h : Hyp N κ) {V : ℝ} (hV : 0 < V) {θ C c : ℝ} (hθ : 0 < θ)
    (hbd : ∀ u, C ≤ u → (birthPolynomial N κ).eval u ≤ θ * (deathPolynomial N κ).eval (u - c))
    (hc : (srcBound N : ℝ) / V ≤ c) {i₀ j : ℕ} (hj0 : i₀ < j) (hjY : srcBound N ≤ j)
    (hjC : C ≤ (j : ℝ) / V) (hpos : 0 < (j : ℝ) / V - c) :
    lr N κ V i₀ j ≤ Real.log θ := by
  have hup := (lr_bounds h hV hj0 hjY).2
  have hdpos := eval_deathPolynomial_pos N h.nonneg h.death hpos
  have harg : (j : ℝ) / V - c ≤ (((j + 1 + 1 - srcBound N : ℕ) : ℝ)) / V := by
    rw [Nat.cast_sub (by omega)]
    have : (j : ℝ) / V - c ≤ ((j : ℝ) - srcBound N) / V := by
      rw [sub_div]; linarith
    refine le_trans this (div_le_div_of_nonneg_right ?_ hV.le)
    push_cast; linarith
  have hmono := eval_deathPolynomial_mono N h.nonneg hpos.le harg
  have hb := hbd _ hjC
  have hj0' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hbpos := eval_birthPolynomial_pos N h.nonneg h.birth (div_pos hj0' hV)
  unfold logB logD at hup
  have h1 : Real.log ((birthPolynomial N κ).eval ((j : ℝ) / V)) ≤
      Real.log θ + Real.log ((deathPolynomial N κ).eval ((j : ℝ) / V - c)) := by
    rw [← Real.log_mul hθ.ne' hdpos.ne']
    exact Real.log_le_log hbpos hb
  have h2 := Real.log_le_log hdpos hmono
  linarith

private lemma summable_wt (h : Hyp N κ) {i₀ : ℕ}
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff))
    {V : ℝ} (hV : 0 < V) : Summable (wt N κ V i₀) := by
  obtain ⟨θ, hθ0, hθ1, C, hC⟩ := tail_ratio (birthPolynomial N κ) (deathPolynomial N κ)
    (fun u hu => eval_deathPolynomial_pos N h.nonneg h.death hu)
    (leadingCoeff_deathPolynomial_pos h.nonneg h.death) hdominance ((srcBound N : ℝ) / V)
  set j₁ := max (i₀ + 1 + srcBound N) (⌈C * V⌉₊) with hj₁
  have hlr : ∀ j, j₁ ≤ j → lr N κ V i₀ j ≤ Real.log θ := by
    intro j hj
    have hjA : i₀ + 1 + srcBound N ≤ j := le_trans (le_max_left _ _) hj
    have hjC : C ≤ (j : ℝ) / V := by
      rw [le_div_iff₀ hV]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hj)
    refine lr_le_log h hV hθ0 hC le_rfl (by omega) (by omega) hjC ?_
    rw [← sub_div]
    exact div_pos (by
      have : (srcBound N : ℝ) + 1 ≤ j := by exact_mod_cast (show srcBound N + 1 ≤ j by omega)
      linarith) hV
  have hbound : ∀ k : ℕ, wt N κ V i₀ (k + j₁) ≤ wt N κ V i₀ j₁ * θ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hi0 : i₀ ≤ k + j₁ := by omega
      rw [show k + 1 + j₁ = (k + j₁) + 1 by ring, wt_of_le (by omega), psum_succ hi0,
        Real.exp_add, ← wt_of_le hi0, pow_succ, ← mul_assoc]
      have hl := hlr (k + j₁) (by omega)
      have : Real.exp (lr N κ V i₀ (k + j₁)) ≤ θ := by
        calc Real.exp (lr N κ V i₀ (k + j₁)) ≤ Real.exp (Real.log θ) := Real.exp_le_exp.mpr hl
          _ = θ := Real.exp_log hθ0
      exact mul_le_mul ih this (Real.exp_pos _).le
        (mul_nonneg (wt_nonneg _ _ _) (pow_nonneg hθ0.le _))
  refine (summable_nat_add_iff j₁).mp ?_
  exact Summable.of_nonneg_of_le (fun k => wt_nonneg _ _ _) hbound
    ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left _)

private lemma exists_stationary (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff))
    {V : ℝ} (hV : 0 < V) : ∃ π : ℕ → ℝ, IsStationary N κ V i₀ π := by
  have hs := summable_wt (i₀ := i₀) h hdominance hV
  set Z := ∑' i, wt N κ V i₀ i with hZ
  have hZpos : 0 < Z := by
    have := hs.le_tsum i₀ (fun i _ => wt_nonneg _ _ _)
    rw [wt_of_le le_rfl] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  refine ⟨fun i => wt N κ V i₀ i / Z, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp [wt, show ¬ i₀ ≤ i by omega]
  · change 0 < wt N κ V i₀ i / Z
    rw [wt_of_le hi]; exact div_pos (Real.exp_pos _) hZpos
  · have := hs.hasSum.div_const Z
    rwa [div_self hZpos.ne'] at this
  · obtain ⟨hb, hd⟩ := classRates_pos h hclass hV hi
    simp only
    rw [wt_succ h hclass hV hi]
    field_simp

end Stationary

section Limits

variable {N}

private lemma abs_log_le_of_scale {V R R₁ : ℝ} {Y : ℕ} (hV : 1 ≤ V) (hY : 1 ≤ Y) (hR₁ : 0 < R₁)
    (hlo : V / V ^ Y * R₁ ≤ R) (hhi : R ≤ V * R₁) :
    |Real.log R| ≤ |Real.log R₁| + Y * Real.log V := by
  have hV0 : 0 < V := by linarith
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hc : 0 < V / V ^ Y := by positivity
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc hR₁) hlo
  have h1 : Real.log R ≤ Real.log V + Real.log R₁ := by
    rw [← Real.log_mul hV0.ne' hR₁.ne']; exact Real.log_le_log hR hhi
  have h2 : Real.log V - Y * Real.log V + Real.log R₁ ≤ Real.log R := by
    have := Real.log_le_log (mul_pos hc hR₁) hlo
    rwa [Real.log_mul hc.ne' hR₁.ne', Real.log_div hV0.ne' (by positivity), Real.log_pow] at this
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log R₁)
    nlinarith
  · have := le_abs_self (Real.log R₁)
    nlinarith

/-- Each fixed log-ratio grows at most logarithmically in the volume. -/
private lemma abs_lr_le (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i) {j : ℕ}
    (hj : i₀ ≤ j) {V : ℝ} (hV : 1 ≤ V) :
    |lr N κ V i₀ j| ≤ |Real.log (classBirthRate N κ 1 i₀ j)| +
      |Real.log (classDeathRate N κ 1 i₀ (j + 1))| + 2 * srcBound N * Real.log V := by
  have hV0 : 0 < V := by linarith
  obtain ⟨hb, hd⟩ := classRates_pos h hclass hV0 hj
  obtain ⟨hb1, hd1⟩ := classRates_pos h hclass one_pos hj
  have hY := one_le_srcBound h
  have hB := abs_log_le_of_scale hV hY hb1 (classBirthRate_scale h hV j).1
    (classBirthRate_scale h hV j).2
  have hds := deathRate_scale (N := N) h.nonneg hV (j + 1)
  rw [← classDeathRate_of_lt (V := V) (i₀ := i₀) (by omega),
    ← classDeathRate_of_lt (i₀ := i₀) (V := 1) (by omega)] at hds
  have hD := abs_log_le_of_scale hV hY hd1 hds.1 hds.2
  rw [lr, Real.log_div hb.ne' hd.ne']
  calc |Real.log (classBirthRate N κ V i₀ j) - Real.log (classDeathRate N κ V i₀ (j + 1))|
      ≤ |Real.log (classBirthRate N κ V i₀ j)| +
          |Real.log (classDeathRate N κ V i₀ (j + 1))| := abs_sub _ _
    _ ≤ _ := by linarith

private lemma tendsto_lr_div (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i) {j : ℕ}
    (hj : i₀ ≤ j) : Tendsto (fun V => lr N κ V i₀ j / V) atTop (𝓝 0) := by
  set K := |Real.log (classBirthRate N κ 1 i₀ j)| + |Real.log (classDeathRate N κ 1 i₀ (j + 1))|
  have hlog : Tendsto (fun V : ℝ => Real.log V / V) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hg : Tendsto (fun V : ℝ => K / V + 2 * srcBound N * (Real.log V / V)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := K)).div_atTop tendsto_id |>.add
      (hlog.const_mul (2 * (srcBound N : ℝ)))
    simpa using this
  have hbound : ∀ᶠ V in atTop, |lr N κ V i₀ j / V| ≤ K / V + 2 * srcBound N * (Real.log V / V) := by
    filter_upwards [eventually_ge_atTop 1] with V hV
    have hV0 : 0 < V := by linarith
    rw [abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
    have := abs_lr_le h hclass hj hV
    have e : (K / V + 2 * srcBound N * (Real.log V / V)) * V = K + 2 * srcBound N * Real.log V := by
      field_simp
    rw [e]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg.neg) hg ?_ ?_
  · filter_upwards [hbound] with V hV; linarith [neg_abs_le (lr N κ V i₀ j / V)]
  · filter_upwards [hbound] with V hV; linarith [le_abs_self (lr N κ V i₀ j / V)]

private lemma tendsto_psum_div (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i) (A : ℕ) :
    Tendsto (fun V => psum N κ V i₀ A / V) atTop (𝓝 0) := by
  have : (fun V => psum N κ V i₀ A / V) = fun V => ∑ j ∈ Finset.Ico i₀ A, lr N κ V i₀ j / V := by
    funext V; rw [psum, Finset.sum_div]
  rw [this]
  have := tendsto_finsetSum (Finset.Ico i₀ A) (fun j hj => tendsto_lr_div h hclass
    (Finset.mem_Ico.mp hj).1)
  simpa using this

/-- Continuity of `f` on `[0, T]` passes to limits of arguments that eventually stay there. -/
private lemma tendsto_comp_of_contOn {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {T a : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ha : a ∈ Icc 0 T) {g : ι → ℝ} (hg : Tendsto g l (𝓝 a))
    (hmem : ∀ᶠ t in l, g t ∈ Icc 0 T) : Tendsto (fun t => f (g t)) l (𝓝 (f a)) :=
  (hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg, hmem⟩)

private lemma primB_zero : primB N κ 0 = 0 := by simp [primB]
private lemma primD_zero : primD N κ 0 = 0 := by simp [primD]

/-- **Riemann limit of the log-ratio sums.** Along any family of volumes tending to infinity and
counts with `i / V → x > 0`, `(1/V) ∑_{i₀ ≤ j < i} log (b̃(j)/d̃(j+1)) → ∫_0^x log (b/d)`. -/
private lemma tendsto_psum (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    {ι : Type*} {l : Filter ι} {Vs : ι → ℝ} {is : ι → ℕ} {x : ℝ} (hx : 0 < x)
    (hV : Tendsto Vs l atTop) (hi : Tendsto (fun t => (is t : ℝ) / Vs t) l (𝓝 x)) :
    Tendsto (fun t => psum N κ (Vs t) i₀ (is t) / Vs t) l (𝓝 (primitive N κ x)) := by
  set Y := srcBound N with hY
  set A := i₀ + 1 + Y with hA
  have hinv : Tendsto (fun t => (Vs t)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hV
  have hc : ∀ c : ℝ, Tendsto (fun t => c / Vs t) l (𝓝 0) := fun c => by
    simpa [div_eq_mul_inv] using hinv.const_mul c
  have hshift : ∀ c : ℝ, Tendsto (fun t => ((is t : ℝ) + c) / Vs t) l (𝓝 x) := fun c => by
    have := hi.add (hc c)
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hV.eventually_gt_atTop 0] with t ht
    field_simp
  have hVpos : ∀ᶠ t in l, 0 < Vs t := hV.eventually_gt_atTop 0
  have hlarge : ∀ᶠ t in l, A ≤ is t := by
    have h1 : ∀ᶠ t in l, x / 2 < (is t : ℝ) / Vs t := hi.eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ t in l, 2 * (A : ℝ) / x < Vs t := hV.eventually_gt_atTop _
    filter_upwards [h1, h2, hVpos] with t h1 h2 hpos
    rw [lt_div_iff₀ hpos] at h1
    have : (A : ℝ) < is t := by
      have hx2 : 0 < x / 2 := by linarith
      calc (A : ℝ) = x / 2 * (2 * A / x) := by field_simp
        _ < x / 2 * Vs t := mul_lt_mul_of_pos_left h2 hx2
        _ < is t := h1
    exact_mod_cast this.le
  set T := x + 1 with hT
  have hxT : x ∈ Icc 0 T := ⟨hx.le, by linarith⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith⟩
  have hB := primB_contOn h (show (0 : ℝ) ≤ T by linarith)
  have hD := primD_contOn h (show (0 : ℝ) ≤ T by linarith)
  -- eventual membership of the moving arguments
  have hmemx : ∀ c : ℝ, 0 ≤ (A : ℝ) + c → ∀ᶠ t in l, ((is t : ℝ) + c) / Vs t ∈ Icc 0 T := by
    intro c hc0
    have hlt : ∀ᶠ t in l, ((is t : ℝ) + c) / Vs t < T := (hshift c).eventually (gt_mem_nhds (by
      linarith))
    filter_upwards [hlt, hlarge, hVpos] with t h1 h2 h3
    refine ⟨div_nonneg ?_ h3.le, h1.le⟩
    have : (A : ℝ) ≤ is t := by exact_mod_cast h2
    linarith
  have hmem0 : ∀ c : ℝ, 0 ≤ c → ∀ᶠ t in l, c / Vs t ∈ Icc 0 T := by
    intro c hc0
    have hlt : ∀ᶠ t in l, c / Vs t < T := (hc c).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt, hVpos] with t h1 h3
    exact ⟨div_nonneg hc0 h3.le, h1.le⟩
  have hAY : (Y : ℝ) + 1 ≤ A := by rw [hA]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i₀]
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  -- the lower and upper envelopes
  have tB1 := tendsto_comp_of_contOn hB hxT (hshift (-(Y : ℝ))) (hmemx _ (by linarith))
  have tD1 := tendsto_comp_of_contOn hD hxT (hshift 1) (hmemx _ (by linarith))
  have tB2 := tendsto_comp_of_contOn hB hxT (hshift 0) (hmemx _ (by linarith))
  have tD2 := tendsto_comp_of_contOn hD hxT (hshift (1 - (Y : ℝ))) (hmemx _ (by linarith))
  have sB1 := tendsto_comp_of_contOn hB h0T (hc ((A : ℝ) - Y)) (hmem0 _ (by linarith))
  have sD1 := tendsto_comp_of_contOn hD h0T (hc ((A : ℝ) + 1)) (hmem0 _ (by linarith))
  have sB2 := tendsto_comp_of_contOn hB h0T (hc (A : ℝ)) (hmem0 _ (by linarith))
  have sD2 := tendsto_comp_of_contOn hD h0T (hc ((A : ℝ) + 1 - Y)) (hmem0 _ (by linarith))
  have hpA := (tendsto_psum_div h hclass A).comp hV
  rw [primB_zero] at sB1 sB2
  rw [primD_zero] at sD1 sD2
  have hprim : primitive N κ x = 0 + ((primB N κ x - 0) - (primD N κ x - 0)) := by
    rw [primitive_eq h hx.le]; ring
  rw [hprim]
  have lowT := hpA.add ((tB1.sub sB1).sub (tD1.sub sD1))
  have upT := hpA.add ((tB2.sub sB2).sub (tD2.sub sD2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lowT upT ?_ ?_
  · filter_upwards [hlarge, hVpos] with t h1 h2
    obtain ⟨hl, -⟩ := sum_lr_bounds h h2 i₀ (is t) h1
    have hsplit : psum N κ (Vs t) i₀ (is t) = psum N κ (Vs t) i₀ A +
        ∑ j ∈ Finset.Ico A (is t), lr N κ (Vs t) i₀ j := by
      rw [psum, psum, Finset.sum_Ico_consecutive _ (by omega) h1]
    have e1 : ((is t : ℝ) + -(Y : ℝ)) = (is t : ℝ) - Y := by ring
    simp only [Function.comp_apply, e1]
    set S := ∑ j ∈ Finset.Ico A (is t), lr N κ (Vs t) i₀ j
    have key : (primB N κ (((is t : ℝ) - Y) / Vs t) - primB N κ (((A : ℝ) - Y) / Vs t)) -
        (primD N κ (((is t : ℝ) + 1) / Vs t) - primD N κ (((A : ℝ) + 1) / Vs t)) ≤ S / Vs t := by
      rw [← hY, ← hA] at hl; rw [le_div_iff₀ h2]; linarith
    rw [hsplit]
    have hd := add_div (psum N κ (Vs t) i₀ A) S (Vs t)
    linarith
  · filter_upwards [hlarge, hVpos] with t h1 h2
    obtain ⟨-, hu⟩ := sum_lr_bounds h h2 i₀ (is t) h1
    have hsplit : psum N κ (Vs t) i₀ (is t) = psum N κ (Vs t) i₀ A +
        ∑ j ∈ Finset.Ico A (is t), lr N κ (Vs t) i₀ j := by
      rw [psum, psum, Finset.sum_Ico_consecutive _ (by omega) h1]
    have e2 : ((is t : ℝ) + 0) = (is t : ℝ) := by ring
    have e3 : ((is t : ℝ) + (1 - (Y : ℝ))) = (is t : ℝ) + 1 - Y := by ring
    simp only [Function.comp_apply, e2, e3]
    set S := ∑ j ∈ Finset.Ico A (is t), lr N κ (Vs t) i₀ j
    have key : S / Vs t ≤ (primB N κ ((is t : ℝ) / Vs t) - primB N κ ((A : ℝ) / Vs t)) -
        (primD N κ (((is t : ℝ) + 1 - Y) / Vs t) - primD N κ (((A : ℝ) + 1 - Y) / Vs t)) := by
      rw [← hY, ← hA] at hu; rw [div_le_iff₀ h2]; linarith
    rw [hsplit]
    have hd := add_div (psum N κ (Vs t) i₀ A) S (Vs t)
    linarith

end Limits

section Laplace

variable {N}

private lemma summable_pow_sub {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (j : ℕ) :
    Summable (fun i : ℕ => θ ^ (i - j)) := by
  refine (summable_nat_add_iff j).mp ?_
  simpa using summable_geometric_of_lt_one h0 h1

private lemma tsum_pow_sub {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (j : ℕ) :
    ∑' i : ℕ, θ ^ (i - j) = j + (1 - θ)⁻¹ := by
  rw [← (summable_pow_sub h0 h1 j).sum_add_tsum_nat_add j]
  have e1 : ∑ i ∈ Finset.range j, θ ^ (i - j) = j := by
    have : ∀ i ∈ Finset.range j, θ ^ (i - j) = 1 := fun i hi => by
      rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le, pow_zero]
    rw [Finset.sum_congr rfl this]
    simp
  have e2 : (fun i : ℕ => θ ^ (i + j - j)) = fun i => θ ^ i := by
    funext i; rw [Nat.add_sub_cancel]
  rw [e1, e2, tsum_geometric_of_lt_one h0 h1]

private lemma psum_tail {V : ℝ} {θ : ℝ} {i₀ jC : ℕ} (hjC : i₀ ≤ jC)
    (hlr : ∀ j, jC ≤ j → lr N κ V i₀ j ≤ Real.log θ) (k : ℕ) :
    psum N κ V i₀ (jC + k) ≤ psum N κ V i₀ jC + k * Real.log θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, psum_succ (by omega)]
    have := hlr (jC + k) (by omega)
    push_cast
    linarith

private lemma primitive_zero : primitive N κ 0 = 0 := by simp [primitive]

/-- The primitive attains its maximum on `[0, ∞)`. -/
private lemma exists_xMax (h : Hyp N κ)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff)) :
    ∃ xMax : ℝ, 0 ≤ xMax ∧ ∀ y : ℝ, 0 ≤ y → primitive N κ y ≤ primitive N κ xMax := by
  obtain ⟨θ, hθ0, hθ1, C, hC⟩ := tail_ratio (birthPolynomial N κ) (deathPolynomial N κ)
    (fun u hu => eval_deathPolynomial_pos N h.nonneg h.death hu)
    (leadingCoeff_deathPolynomial_pos h.nonneg h.death) hdominance 0
  set C' := max C 1 with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcont : ContinuousOn (primitive N κ) (Icc 0 C') := by
    refine ((primB_contOn h hC'0.le).sub (primD_contOn h hC'0.le)).congr fun y hy => ?_
    exact primitive_eq h hy.1
  obtain ⟨xMax, hxmem, hxmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hC'0.le) hcont
  refine ⟨xMax, hxmem.1, fun y hy => ?_⟩
  rcases le_or_gt y C' with hyC | hyC
  · exact hxmax ⟨hy, hyC⟩
  · have hneg : ∀ u ∈ Icc C' y, logRatio N κ u ≤ 0 := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hC'0 hu.1
      have hb := hC u (le_trans (le_max_left _ _) hu.1)
      rw [sub_zero] at hb
      have hd := eval_deathPolynomial_pos N h.nonneg h.death hu0
      have hbp := eval_birthPolynomial_pos N h.nonneg h.birth hu0
      unfold logRatio
      refine Real.log_nonpos (div_nonneg hbp.le hd.le) ?_
      rw [div_le_one hd]; nlinarith
    have hint : IntervalIntegrable (logRatio N κ) volume C' y :=
      (logRatio_int0 h hC'0.le).symm.trans (logRatio_int0 h hy)
    have hsplit : primitive N κ y = primitive N κ C' + ∫ u in C'..y, logRatio N κ u := by
      rw [primitive, primitive, intervalIntegral.integral_add_adjacent_intervals
        (logRatio_int0 h hC'0.le) hint]
    have hle : ∫ u in C'..y, logRatio N κ u ≤ 0 := by
      have := intervalIntegral.integral_mono_on hyC.le hint
        (intervalIntegrable_const (c := (0 : ℝ))) hneg
      simpa using this
    have hm : primitive N κ C' ≤ primitive N κ xMax := hxmax ⟨hC'0.le, le_rfl⟩
    rw [hsplit]
    linarith

private lemma log_tsum_ge {V : ℝ} {i₀ i : ℕ} (hs : Summable (wt N κ V i₀)) (hi : i₀ ≤ i) :
    psum N κ V i₀ i ≤ Real.log (∑' j, wt N κ V i₀ j) := by
  have hle := hs.le_tsum i (fun j _ => wt_nonneg _ _ _)
  rw [wt_of_le hi] at hle
  calc psum N κ V i₀ i = Real.log (Real.exp (psum N κ V i₀ i)) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) hle

end Laplace

section LaplaceLimit

variable {N}

private lemma primitive_contOn (h : Hyp N κ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (primitive N κ) (Icc 0 T) :=
  ((primB_contOn h hT).sub (primD_contOn h hT)).congr fun _ hy => primitive_eq h hy.1

private lemma eventually_gt_log_Z (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff))
    {xMax : ℝ} (hx0 : 0 ≤ xMax) {a : ℝ} (ha : a < primitive N κ xMax) :
    ∀ᶠ V in atTop, a < Real.log (∑' i, wt N κ V i₀ i) / V := by
  have hcont := primitive_contOn h (show (0 : ℝ) ≤ xMax + 1 by linarith)
  have hseq : Tendsto (fun n : ℕ => xMax + 1 / ((n : ℝ) + 1)) atTop
      (𝓝[Icc 0 (xMax + 1)] xMax) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add xMax
    · positivity
    · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
  have hlim := (hcont xMax ⟨hx0, by linarith⟩).tendsto.comp hseq
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
  set y := xMax + 1 / ((n : ℝ) + 1) with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hfl : Tendsto (fun V : ℝ => (⌊y * V⌋₊ : ℝ) / V) atTop (𝓝 y) :=
    tendsto_nat_floor_mul_div_atTop hy0.le
  have hA := tendsto_psum h hclass (l := atTop) (Vs := id) (is := fun V => ⌊y * V⌋₊) hy0
    tendsto_id hfl
  have hev1 := hA.eventually (lt_mem_nhds (show a < primitive N κ y from hn))
  have hev2 : ∀ᶠ V : ℝ in atTop, i₀ ≤ ⌊y * V⌋₊ :=
    (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hy0)).eventually_ge_atTop i₀
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with V h1 h2 h3
  have hs := summable_wt (i₀ := i₀) h hdominance h3
  have := log_tsum_ge hs h2
  simp only [id] at h1
  exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right this h3.le)

end LaplaceLimit

section LaplaceUpper

variable {N}

private lemma eventually_log_Z_lt (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff))
    {xMax : ℝ} (hmax : ∀ y : ℝ, 0 ≤ y → primitive N κ y ≤ primitive N κ xMax)
    {a : ℝ} (ha : primitive N κ xMax < a) :
    ∀ᶠ V in atTop, Real.log (∑' i, wt N κ V i₀ i) / V < a := by
  set M := primitive N κ xMax with hM
  set η := (a - M) / 8 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hM0 : 0 ≤ M := by have := hmax 0 le_rfl; rwa [primitive_zero] at this
  set Y := srcBound N with hYdef
  have hY1 : 1 ≤ Y := one_le_srcBound h
  set A := i₀ + 1 + Y with hA
  obtain ⟨θ, hθ0, hθ1, C₀, hC₀⟩ := tail_ratio (birthPolynomial N κ) (deathPolynomial N κ)
    (fun u hu => eval_deathPolynomial_pos N h.nonneg h.death hu)
    (leadingCoeff_deathPolynomial_pos h.nonneg h.death) hdominance 1
  set C := max C₀ 2 with hC
  have hC2 : 2 ≤ C := le_max_right _ _
  have hDuc : UniformContinuousOn (primD N κ) (Icc 0 (C + 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (primD_contOn h (by linarith))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp hDuc η hη0
  set K := (1 - θ)⁻¹ with hK
  have hK0 : 0 < K := inv_pos.mpr (by linarith)
  -- eventual facts
  have hinv : Tendsto (fun V : ℝ => V⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hcdiv : ∀ c : ℝ, Tendsto (fun V : ℝ => c / V) atTop (𝓝 0) := fun c => by
    simpa [div_eq_mul_inv] using hinv.const_mul c
  have E1 : ∀ᶠ V : ℝ in atTop, max (Y : ℝ) (C + K + 1) ≤ V := eventually_ge_atTop _
  have E2 : ∀ᶠ V : ℝ in atTop, (Y : ℝ) / V < δ := (hcdiv Y).eventually (gt_mem_nhds hδ0)
  have E3 : ∀ᶠ V : ℝ in atTop, (∑ j ∈ Finset.Ico i₀ A, |lr N κ V i₀ j|) / V < η := by
    have ht : Tendsto (fun V : ℝ => ∑ j ∈ Finset.Ico i₀ A, |lr N κ V i₀ j / V|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.Ico i₀ A) (fun j hj => (tendsto_lr_div h hclass
        (Finset.mem_Ico.mp hj).1).abs)
      simpa using this
    filter_upwards [ht.eventually (gt_mem_nhds hη0), eventually_gt_atTop 0] with V h1 h2
    rw [Finset.sum_div]
    refine lt_of_le_of_lt (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_div, abs_of_pos h2]
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hmem : ∀ c : ℝ, 0 ≤ c → ∀ᶠ V : ℝ in atTop, c / V ∈ Icc (0 : ℝ) 1 := fun c hc0 => by
    filter_upwards [(hcdiv c).eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with V h1 h2
    exact ⟨div_nonneg hc0 h2.le, h1.le⟩
  have hAY : (Y : ℝ) + 1 ≤ A := by rw [hA]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i₀]
  have E4 : ∀ᶠ V : ℝ in atTop, -primB N κ ((A : ℝ) / V) < η := by
    have := tendsto_comp_of_contOn (primB_contOn h zero_le_one) h01 (hcdiv A)
      (hmem _ (Nat.cast_nonneg _))
    rw [primB_zero] at this
    filter_upwards [this.neg.eventually (gt_mem_nhds (by simpa using hη0))] with V hV
    exact hV
  have E5 : ∀ᶠ V : ℝ in atTop, primD N κ (((A : ℝ) + 1 - Y) / V) < η := by
    have := tendsto_comp_of_contOn (primD_contOn h zero_le_one) h01 (hcdiv ((A : ℝ) + 1 - Y))
      (hmem _ (by linarith))
    rw [primD_zero] at this
    exact this.eventually (gt_mem_nhds hη0)
  have E6 : ∀ᶠ V : ℝ in atTop, A ≤ ⌈C * V⌉₊ := by
    have : Tendsto (fun V : ℝ => C * V) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
    filter_upwards [this.eventually_ge_atTop (A : ℝ)] with V hV
    exact_mod_cast le_trans hV (Nat.le_ceil _)
  have E7 : ∀ᶠ V : ℝ in atTop, 2 * (Real.log V / V) < η := by
    have hlog : Tendsto (fun V : ℝ => Real.log V / V) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact (hlog.const_mul 2).eventually (gt_mem_nhds (by simpa using hη0))
  filter_upwards [E1, E2, E3, E4, E5, E6, E7] with V e1 e2 e3 e4 e5 e6 e7
  have hVY : (Y : ℝ) ≤ V := le_trans (le_max_left _ _) e1
  have hVbig : C + K + 1 ≤ V := le_trans (le_max_right _ _) e1
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  set jC := ⌈C * V⌉₊ with hjC
  have hjC_lt : (jC : ℝ) < C * V + 1 := Nat.ceil_lt_add_one (by positivity)
  have hjC_ge : C * V ≤ jC := Nat.le_ceil _
  -- (U1) the uniform bound below `jC`
  have hsmall : ∀ i, i₀ ≤ i → i ≤ A →
      psum N κ V i₀ i ≤ ∑ j ∈ Finset.Ico i₀ A, |lr N κ V i₀ j| := by
    intro i _ hiA
    calc psum N κ V i₀ i ≤ ∑ j ∈ Finset.Ico i₀ i, |lr N κ V i₀ j| :=
          Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ j ∈ Finset.Ico i₀ A, |lr N κ V i₀ j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hiA)
            (fun j _ _ => abs_nonneg _)
  have hsmallV : ∑ j ∈ Finset.Ico i₀ A, |lr N κ V i₀ j| < η * V := by
    rwa [div_lt_iff₀ hV0] at e3
  have U1 : ∀ i, i₀ ≤ i → i ≤ jC → psum N κ V i₀ i ≤ V * (M + 4 * η) := by
    intro i hi0 hiC
    rcases Nat.lt_or_ge i A with hiA | hiA
    · have := hsmall i hi0 hiA.le
      have hVM : 0 ≤ V * M := mul_nonneg hV0.le hM0
      have e : V * (M + 4 * η) = V * M + 4 * (η * V) := by ring
      have : 0 ≤ η * V := by positivity
      linarith
    · obtain ⟨-, hu⟩ := sum_lr_bounds h hV0 i₀ i hiA
      rw [← hYdef, ← hA] at hu
      have hsplit : psum N κ V i₀ i = psum N κ V i₀ A +
          ∑ j ∈ Finset.Ico A i, lr N κ V i₀ j := by
        rw [psum, psum, Finset.sum_Ico_consecutive _ (by omega) hiA]
      have hpA : psum N κ V i₀ A < η * V := lt_of_le_of_lt (hsmall A (by omega) le_rfl) hsmallV
      have hi_le : (i : ℝ) ≤ C * V + 1 := by
        have : (i : ℝ) ≤ jC := by exact_mod_cast hiC
        linarith
      have hA_le : (A : ℝ) ≤ i := by exact_mod_cast hiA
      have harg1 : (i : ℝ) / V ∈ Icc 0 (C + 2) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hV0]
        have : (C + 2) * V = C * V + 2 * V := by ring
        linarith
      have harg2 : ((i : ℝ) + 1 - Y) / V ∈ Icc 0 (C + 2) := by
        refine ⟨div_nonneg (by linarith) hV0.le, ?_⟩
        rw [div_le_iff₀ hV0]
        have : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
        have : (C + 2) * V = C * V + 2 * V := by ring
        linarith
      have hdist : dist ((i : ℝ) / V) (((i : ℝ) + 1 - Y) / V) < δ := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hV0]
        have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
        have : |(i : ℝ) - ((i : ℝ) + 1 - Y)| ≤ Y := by
          rw [show (i : ℝ) - ((i : ℝ) + 1 - Y) = Y - 1 by ring, abs_of_nonneg (by linarith)]
          linarith
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right this hV0.le) e2
      have hDd := hδ _ harg1 _ harg2 hdist
      rw [Real.dist_eq] at hDd
      have hDd' : primD N κ ((i : ℝ) / V) - primD N κ (((i : ℝ) + 1 - Y) / V) < η :=
        lt_of_le_of_lt (le_abs_self _) hDd
      have hprim := hmax ((i : ℝ) / V) harg1.1
      rw [primitive_eq h harg1.1] at hprim
      have hbr : (primB N κ ((i : ℝ) / V) - primB N κ ((A : ℝ) / V)) -
          (primD N κ (((i : ℝ) + 1 - Y) / V) - primD N κ (((A : ℝ) + 1 - Y) / V)) ≤
          M + 3 * η := by linarith
      have hVbr := mul_le_mul_of_nonneg_left hbr hV0.le
      have e : V * (M + 4 * η) = V * (M + 3 * η) + η * V := by ring
      rw [hsplit]
      linarith
  -- (U2) the tail
  have U2 : ∀ j, jC ≤ j → lr N κ V i₀ j ≤ Real.log θ := by
    intro j hj
    have hjr : C * V ≤ j := le_trans hjC_ge (by exact_mod_cast hj)
    have hjV : C ≤ (j : ℝ) / V := by rw [le_div_iff₀ hV0]; linarith
    refine lr_le_log h hV0 hθ0 hC₀ (by rw [div_le_one hV0]; exact hVY) (by omega) (by omega)
      (le_trans (le_max_left _ _) hjV) (by linarith)
  -- (U3) pointwise domination of the weights
  have U3 : ∀ i, wt N κ V i₀ i ≤ Real.exp (V * (M + 4 * η)) * θ ^ (i - jC) := by
    intro i
    rcases Nat.lt_or_ge i i₀ with hi | hi
    · rw [wt, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; positivity
    · rw [wt_of_le hi]
      rcases Nat.lt_or_ge jC i with hij | hij
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
        have ht := psum_tail (by omega) U2 k
        have hU := U1 jC (by omega) le_rfl
        rw [Nat.add_sub_cancel_left]
        calc Real.exp (psum N κ V i₀ (jC + k))
            ≤ Real.exp (psum N κ V i₀ jC + k * Real.log θ) := Real.exp_le_exp.mpr ht
          _ = Real.exp (psum N κ V i₀ jC) * θ ^ k := by
              rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hθ0 k)]
          _ ≤ Real.exp (V * (M + 4 * η)) * θ ^ k :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hU) (pow_nonneg hθ0.le _)
      · rw [Nat.sub_eq_zero_of_le hij, pow_zero, mul_one]
        exact Real.exp_le_exp.mpr (U1 i hi hij)
  have hs := summable_wt (i₀ := i₀) h hdominance hV0
  have hZle : ∑' i, wt N κ V i₀ i ≤ Real.exp (V * (M + 4 * η)) * (jC + K) := by
    rw [← tsum_pow_sub hθ0.le hθ1 jC, ← tsum_mul_left]
    exact hs.tsum_le_tsum U3 ((summable_pow_sub hθ0.le hθ1 jC).mul_left _)
  have hZpos : 0 < ∑' i, wt N κ V i₀ i := by
    have := hs.le_tsum i₀ (fun j _ => wt_nonneg _ _ _)
    rw [wt_of_le le_rfl] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hjK : 0 < (jC : ℝ) + K := by positivity
  have hlogZ : Real.log (∑' i, wt N κ V i₀ i) ≤ V * (M + 4 * η) + Real.log ((jC : ℝ) + K) := by
    have := Real.log_le_log hZpos hZle
    rwa [Real.log_mul (Real.exp_pos _).ne' hjK.ne', Real.log_exp] at this
  have hlogJ : Real.log ((jC : ℝ) + K) ≤ 2 * Real.log V := by
    have e2 : (2 : ℝ) * Real.log V = Real.log (V ^ 2) := by rw [Real.log_pow]; push_cast; ring
    rw [e2]
    refine Real.log_le_log hjK ?_
    have h1 := mul_le_mul_of_nonneg_left hVbig hV0.le
    have h2 : K ≤ K * V := le_mul_of_one_le_right hK0.le hV1
    have e3 : V * (C + K + 1) = C * V + K * V + V := by ring
    have e4 : V ^ 2 = V * V := by ring
    linarith
  have hlogV : 2 * Real.log V < η * V := by rwa [mul_div_assoc', div_lt_iff₀ hV0] at e7
  rw [div_lt_iff₀ hV0]
  have h5 : M + 5 * η < a := by rw [hη]; linarith
  have h6 := mul_lt_mul_of_pos_left h5 hV0
  have e : V * (M + 5 * η) = V * (M + 4 * η) + η * V := by ring
  linarith

end LaplaceUpper

section Main

variable {N}

private lemma tendsto_log_Z (h : Hyp N κ) {i₀ : ℕ}
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff))
    {xMax : ℝ} (hx0 : 0 ≤ xMax) (hmax : ∀ y : ℝ, 0 ≤ y → primitive N κ y ≤ primitive N κ xMax) :
    Tendsto (fun V => Real.log (∑' i, wt N κ V i₀ i) / V) atTop (𝓝 (primitive N κ xMax)) :=
  tendsto_order.2 ⟨fun _ ha => eventually_gt_log_Z h hclass hdominance hx0 ha,
    fun _ ha => eventually_log_Z_lt h hclass hdominance hmax ha⟩

private lemma logRatio_continuousAt (h : Hyp N κ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (logRatio N κ) x := by
  have hd := eval_deathPolynomial_pos N h.nonneg h.death hx
  have hb := eval_birthPolynomial_pos N h.nonneg h.birth hx
  have hc : ContinuousAt (fun u => (birthPolynomial N κ).eval u / (deathPolynomial N κ).eval u) x :=
    ((Polynomial.continuous _).continuousAt).div ((Polynomial.continuous _).continuousAt) hd.ne'
  exact hc.log (div_pos hb hd).ne'

private lemma logRatio_measurable : Measurable (logRatio N κ) :=
  Real.measurable_log.comp ((Polynomial.continuous _).measurable.div
    (Polynomial.continuous _).measurable)

private lemma hasDerivAt_potential (h : Hyp N κ) {xMax : ℝ} (hx0 : 0 ≤ xMax) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (potential N κ xMax) (-logRatio N κ x) x := by
  have hint : IntervalIntegrable (logRatio N κ) volume xMax x :=
    (logRatio_int0 h hx0).symm.trans (logRatio_int0 h hx.le)
  exact (intervalIntegral.integral_hasDerivAt_right hint
    logRatio_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (logRatio_continuousAt h hx)).neg

private lemma lyapunov_sign (h : Hyp N κ)
    (hstep : ∀ r, N.prod r () = N.src r () + 1 ∨ N.src r () = N.prod r () + 1) {x : ℝ}
    (hx : 0 < x) : -logRatio N κ x * N.massActionField κ (fun _ => x) () ≤ 0 := by
  rw [massActionField_eq N hstep]
  have hd := eval_deathPolynomial_pos N h.nonneg h.death hx
  have hb := eval_birthPolynomial_pos N h.nonneg h.birth hx
  unfold logRatio
  rcases le_or_gt ((deathPolynomial N κ).eval x) ((birthPolynomial N κ).eval x) with hle | hlt
  · have h1 : 0 ≤ Real.log ((birthPolynomial N κ).eval x / (deathPolynomial N κ).eval x) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    have h2 : 0 ≤ (birthPolynomial N κ).eval x - (deathPolynomial N κ).eval x := by linarith
    nlinarith
  · have h1 : Real.log ((birthPolynomial N κ).eval x / (deathPolynomial N κ).eval x) < 0 :=
      Real.log_neg (div_pos hb hd) (by rw [div_lt_one hd]; exact hlt)
    have h2 : (birthPolynomial N κ).eval x - (deathPolynomial N κ).eval x < 0 := by linarith
    nlinarith

end Main

end Proof

/-- **Non-equilibrium potential of a finite one-species birth–death network.**
Assume nonnegative rate constants, a positive birth and death reaction, and only unit
birth/death increments.
If the death degree is larger, or the degrees agree and the leading death coefficient
is larger, positive stationary laws exist for every positive volume. For any such family,
the potential `-log π / V` converges at every positive concentration along every sequence
of positive volumes tending to infinity and admissible counts divided by volume.
The limit is `potential N κ xMax`, where `xMax` maximizes `primitive` on `[0,∞)`.
It is nonincreasing along positive deterministic mass-action trajectories.

The finite reaction index and `hclass` make explicit the finite-network and irreducible
half-line assumptions. The lowest state `i₀` is fixed independently of volume: deaths
there are reflected and a missing birth is replaced by rate `1`. Interior rates are
unchanged. This specifies the permitted nonabsorbing boundary modification without
arbitrary volume-dependent boundary rates. No complex-balance assumption is made.
The degree/coefficient condition is sufficient; this declaration does not state whether it is
necessary.

Source: D. F. Anderson, G. Craciun, M. Gopalkrishnan and C. Wiuf,
"Lyapunov Functions, Stationary Distributions, and Non-equilibrium Potential for Reaction
Networks", Bulletin of Mathematical Biology 77 (2015), 1744–1767,
https://doi.org/10.1007/s11538-015-0102-8. Preprint arXiv:1410.4820, Definitions 1 and 5,
Section 4.1, Theorem 9 (with its existence assertion corrected to sufficiency),
https://doi.org/10.48550/arXiv.1410.4820. -/
theorem stationaryLaw_potential_limit {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (i₀ : ℕ)
    (hκ : ∀ r, 0 ≤ κ r)
    (hstep : ∀ r, N.prod r () = N.src r () + 1 ∨ N.src r () = N.prod r () + 1)
    (hbirth : ∃ r, 0 < κ r ∧ N.prod r () = N.src r () + 1)
    (hdeath : ∃ r, 0 < κ r ∧ N.src r () = N.prod r () + 1)
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff)) :
    (∀ V : ℝ, 0 < V → ∃ π : ℕ → ℝ, IsStationary N κ V i₀ π) ∧
    ∃ xMax : ℝ, 0 ≤ xMax ∧
      (∀ y : ℝ, 0 ≤ y → IntervalIntegrable (logRatio N κ) volume 0 y) ∧
      (∀ y : ℝ, 0 ≤ y → primitive N κ y ≤ primitive N κ xMax) ∧
      (∀ (π : ℝ → ℕ → ℝ), (∀ V : ℝ, 0 < V → IsStationary N κ V i₀ (π V)) →
        ∀ (V : ℕ → ℝ) (i : ℕ → ℕ) (x : ℝ),
          (∀ n, 0 < V n) → Tendsto V atTop atTop → (∀ n, i₀ ≤ i n) →
          0 < x → Tendsto (fun n => (i n : ℝ) / V n) atTop (nhds x) →
          Tendsto (fun n => -Real.log (π (V n) (i n)) / V n) atTop
            (nhds (potential N κ xMax x))) ∧
      (∀ x : ℝ, 0 < x →
        HasDerivAt (potential N κ xMax) (-logRatio N κ x) x ∧
          -logRatio N κ x * N.massActionField κ (fun _ => x) () ≤ 0) ∧
      (∀ (a b : ℝ) (trajectory : ℝ → ℝ), a ≤ b →
        (∀ t ∈ Set.Icc a b, 0 < trajectory t) →
        (∀ t ∈ Set.Icc a b,
          HasDerivAt trajectory (N.massActionField κ (fun _ => trajectory t) ()) t) →
        AntitoneOn (fun t => potential N κ xMax (trajectory t)) (Set.Icc a b)) := by
  have h : Hyp N κ := ⟨hκ, hbirth, hdeath⟩
  obtain ⟨xMax, hx0, hmax⟩ := exists_xMax h hdominance
  refine ⟨fun V hV => exists_stationary h hclass hdominance hV, xMax, hx0,
    fun y hy => logRatio_int0 h hy, hmax, ?_, fun x hx => ⟨hasDerivAt_potential h hx0 hx,
      lyapunov_sign h hstep hx⟩, ?_⟩
  · intro π hπ V i x hVpos hV hi hx hix
    have hZ := (tendsto_log_Z h hclass hdominance hx0 hmax).comp hV
    have hS := tendsto_psum h hclass (l := atTop) (Vs := V) (is := i) hx hV hix
    have hpot : potential N κ xMax x = primitive N κ xMax - primitive N κ x := by
      rw [potential, primitive, primitive, ← intervalIntegral.integral_interval_sub_left
        (logRatio_int0 h hx.le) (logRatio_int0 h hx0)]
      ring
    rw [hpot]
    refine (hZ.sub hS).congr fun n => ?_
    have hVn := hVpos n
    have hst := hπ (V n) hVn
    have hsum := hasSum_wt h hclass hVn hst
    have hpos : 0 < π (V n) i₀ := hst.2.1 i₀ le_rfl
    have heq := stationary_eq h hclass hVn hst (i n)
    rw [wt_of_le (hi n)] at heq
    simp only [Function.comp]
    rw [hsum.tsum_eq, heq, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_inv]
    ring
  · intro a b traj hab hpos hderiv
    have hcomp : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => potential N κ xMax (traj t))
        (-logRatio N κ (traj t) * N.massActionField κ (fun _ => traj t) ()) t := fun t ht =>
      (hasDerivAt_potential h hx0 (hpos t ht)).comp t (hderiv t ht)
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (hcomp t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hcomp t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hcomp t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact lyapunov_sign h hstep (hpos t (Set.Ioo_subset_Icc_self ht))

end WantedExt.Biology.NonEquilibriumPotentialWanted
