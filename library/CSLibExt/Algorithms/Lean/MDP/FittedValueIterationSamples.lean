/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIterationComponentwise
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.HoeffdingBounded

/-!
# Fitted value iteration with samples from a generative model

Fitted value iteration over a finite class `F` of value functions draws states `X i` from a law
`μ`, `m` next states `Y i a j` for every state `X i` and action `a`, and takes for `V (k + 1)` a
function of `F` that minimizes the empirical loss `empiricalLoss M γ X Y f (V k)`: the mean over
`i` of `|f (X i) - T̂ (V k) (X i)|`, where the sampled Bellman update `sampledBellman` replaces the
expectation over next states by the mean over the samples. The same samples are used at every
iteration.

## Main results

* `optimalValue_sub_policyValue_le_fittedValueIteration`: with probability at least
  `1 - 2 |F|² exp (-2 N ε₁² / B₁²) - 2 N |A| |F| exp (-2 m ε₂² / B₂²)`, every run of the method and
  every sequence of greedy policies satisfy, at every iteration `K` and in every state,
  `V* - V^{π K} ≤ 2 γ (1 - γ^K) / (1 - γ)^2 * C * (D + 2 ε₁ + 2 γ ε₂)`
  `+ 2 γ^(K+1) / (1 - γ) * ‖V* - V 0‖`.

## Implementation notes

On the event of the theorem, for all `f` and `g` in `F`, the mean over `i` of
`|f (X i) - T g (X i)|`, with the exact Bellman update `T`, is within `ε₁` of the `μ`-weighted loss
`∑ s, μ s * |f s - T g s|` (Hoeffding's inequality
`MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le` and a union bound over
`F × F`), and the sampled updates are within `γ ε₂` of the Bellman updates (Hoeffding's inequality
under the product law of the next states given `X i = s`, for each `s`, and a union bound). So the
empirical losses are within `ε₁ + γ ε₂` of the `μ`-weighted losses, every iteration has a
`μ`-weighted error at most `D + 2 ε₁ + 2 γ ε₂`, and the componentwise bound
`optimalValue_sub_policyValue_le_abs_approxError` transports it: every product of transition
matrices in it ends with a transition matrix, whose rows are at most `C μ`.

## References

* [R. Munos and Cs. Szepesvári, *Finite-Time Bounds for Fitted Value Iteration*, Journal of Machine
  Learning Research 9, 815–857, 2008][munos2008fvi]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Simplex MeasureTheory ProbabilityTheory Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Sampled Bellman update at a state.** Let a decision process have a finite set of states $S$, a
finite nonempty set of actions $A$ and real rewards $r(s, a)$, let $\gamma$ be a real number and
$m \ge 0$ an integer, let $g$ be a real function on $S$, $x$ a state, and
$y_{a, 1}, \dots, y_{a, m}$ next states for every action $a$. The sampled Bellman update of $g$ at
$x$ is

$$\max_{a \in A} \Bigl(r(x, a) + \frac{\gamma}{m} \sum_{j=1}^{m} g(y_{a, j})\Bigr),$$

with the quotient by $m = 0$ read as $0$.

Source: the sampled Bellman update of fitted value iteration in [R. Munos and Cs. Szepesvári,
*Finite-Time Bounds for Fitted Value Iteration*, Journal of Machine Learning Research 9, 815–857,
2008][munos2008fvi], adapted: the rewards here are deterministic. -/
noncomputable def sampledBellman (M : MDP S A ℝ) (γ : ℝ) {m : ℕ} (g : S → ℝ) (x : S)
    (y : A → Fin m → S) : ℝ :=
  univ.sup' univ_nonempty fun a => M.reward x a + γ * ((1 / m : ℝ) * ∑ j, g (y a j))

/-- **Empirical loss of fitted value iteration with samples.** Let a decision process have a finite
set of states $S$, a finite nonempty set of actions $A$ and real rewards $r(s, a)$, let $\gamma$ be
a real number and $N, m \ge 0$ integers, and let $X_1, \dots, X_N$ be random states and
$Y_{i, a, j}$, for $i \le N$, actions $a$ and $j \le m$, random next states. For real functions $f$
and $g$ on $S$ and an outcome $\omega$, the empirical loss is

$$
\hat L(f; g) = \frac{1}{N} \sum_{i=1}^{N} \Bigl| f(X_i) - \max_{a \in A} \Bigl(r(X_i, a) +
\frac{\gamma}{m} \sum_{j=1}^{m} g(Y_{i, a, j})\Bigr) \Bigr|,
$$

with every random state evaluated at $\omega$ and a quotient by $0$ read as $0$.

Source: the empirical loss of fitted value iteration in [R. Munos and Cs. Szepesvári, *Finite-Time
Bounds for Fitted Value Iteration*, Journal of Machine Learning Research 9, 815–857,
2008][munos2008fvi], adapted: the loss is the mean absolute error, the case $p = 1$ of their losses,
and the rewards are deterministic. -/
noncomputable def empiricalLoss (M : MDP S A ℝ) (γ : ℝ) {Ω : Type*} {N m : ℕ}
    (X : Fin N → Ω → S) (Y : Fin N → A → Fin m → Ω → S) (f g : S → ℝ) (ω : Ω) : ℝ :=
  (1 / N : ℝ) * ∑ i, |f (X i ω) - sampledBellman M γ g (X i ω) (fun a j => Y i a j ω)|

/-! ### Transporting a weighted error -/

section Transport

variable {μ : S → ℝ} {C : ℝ}

section Stochastic

variable [DecidableEq S]

omit [Fintype A] [Nonempty A] in
-- A row-stochastic matrix times a matrix with rows at most `C μ` has rows at most `C μ`.
private theorem mul_le_of_le {R Q : Matrix S S ℝ} (hR : R ∈ rowStochastic ℝ S)
    (hQ : ∀ z y, Q z y ≤ C * μ y) (s y : S) : (R * Q) s y ≤ C * μ y := by
  rw [Matrix.mul_apply]
  calc ∑ z, R s z * Q z y ≤ ∑ z, R s z * (C * μ y) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hQ z y) (nonneg_of_mem_rowStochastic hR)
    _ = C * μ y := by rw [← sum_mul, sum_row_of_mem_rowStochastic hR, one_mul]

omit [Fintype A] [Nonempty A] in
-- A nonempty product of row-stochastic matrices with rows at most `C μ` has rows at most `C μ`.
private theorem prod_le_of_le :
    ∀ L : List (Matrix S S ℝ), L ≠ [] →
      (∀ R ∈ L, R ∈ rowStochastic ℝ S ∧ ∀ z y, R z y ≤ C * μ y) →
      ∀ s y, L.prod s y ≤ C * μ y
  | [], h, _ => (h rfl).elim
  | [R], _, hL => by simpa using (hL R (by simp)).2
  | R :: R' :: L, _, hL => by
    rw [List.prod_cons]
    exact mul_le_of_le (hL R (by simp)).1
      (prod_le_of_le (R' :: L) (by simp) fun R'' h => hL R'' (List.mem_cons_of_mem _ h))

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- A matrix with rows at most `C μ` maps `|e|` below `C ∑ μ |e|`.
private theorem mulVec_abs_le {Q : Matrix S S ℝ} (hQ : ∀ z y, Q z y ≤ C * μ y) (e : S → ℝ) (s : S) :
    (Q *ᵥ |e|) s ≤ C * ∑ y, μ y * |e y| := by
  simp only [mulVec, dotProduct, Pi.abs_apply, mul_sum]
  exact sum_le_sum fun y _ => by
    have := mul_le_mul_of_nonneg_right (hQ s y) (abs_nonneg (e y))
    linarith

omit [Fintype A] [Nonempty A] in
-- A row-stochastic matrix maps `|u|` below its sup norm.
private theorem mulVec_abs_le_norm {Q : Matrix S S ℝ} (hQ : Q ∈ rowStochastic ℝ S)
    (u : S → ℝ) (s : S) : (Q *ᵥ |u|) s ≤ ‖u‖ := by
  simp only [mulVec, dotProduct, Pi.abs_apply]
  calc ∑ y, Q s y * |u y| ≤ ∑ y, Q s y * ‖u‖ :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u y)
          (nonneg_of_mem_rowStochastic hQ)
    _ = ‖u‖ := by rw [← sum_mul, sum_row_of_mem_rowStochastic hQ, one_mul]

end Stochastic

variable {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The rows of a transition matrix are at most `C μ`.
private theorem transitionMatrix_le (hC : ∀ s a y, M.prob s a y ≤ C * μ y) (π : S → A)
    (z y : S) : transitionMatrix M π z y ≤ C * μ y := hC z (π z) y

-- The loss of a greedy policy, when every iteration has a `μ`-weighted error at most `E`.
private theorem optimalValue_sub_policyValue_le_of_weighted (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hC0 : 0 ≤ C) (hC : ∀ s a y, M.prob s a y ≤ C * μ y) {E : ℝ}
    (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) (K : ℕ)
    (hE : ∀ k < K, ∑ y, μ y * |bellman M γ (V k) y - V (k + 1) y| ≤ E) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π K) s ≤
      2 * γ * (1 - γ ^ K) / (1 - γ) ^ 2 * (C * E) +
        2 * γ ^ (K + 1) / (1 - γ) * dist (optimalValue M γ hM hγ0 hγ1) (V 0) := by
  classical
  set Vs := optimalValue M γ hM hγ0 hγ1
  set d := dist Vs (V 0)
  set πs := greedy M γ Vs
  set Ps := transitionMatrix M πs
  have h1γ : 0 < 1 - γ := by linarith
  have hmem : ∀ π : S → A, transitionMatrix M π ∈ rowStochastic ℝ S :=
    transitionMatrix_mem_rowStochastic hM
  have hmain := (optimalValue_sub_policyValue_le_abs_approxError hM hγ0 hγ1 V π hπ πs
    (policyBellman_greedy Vs)).1 K
  -- the bound on the vector inside the resolvent
  set c := ∑ k ∈ range K, γ ^ (K - k) * (2 * (C * E)) + γ ^ (K + 1) * (2 * d)
  have hw : ∀ s, (∑ k ∈ range K, γ ^ (K - k) •
      ((Ps ^ (K - k) + ((List.range' (k + 1) (K - k)).reverse.map
        fun j => transitionMatrix M (π j)).prod) *ᵥ |bellman M γ (V k) - V (k + 1)|) +
      γ ^ (K + 1) • ((Ps ^ (K + 1) + ((List.range (K + 1)).reverse.map
        fun j => transitionMatrix M (π j)).prod) *ᵥ |Vs - V 0|)) s ≤ c := by
    intro s
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mulVec]
    refine add_le_add (sum_le_sum fun k hk => ?_) ?_
    · have hk' : 1 ≤ K - k := by have := mem_range.1 hk; omega
      have hE' := hE k (mem_range.1 hk)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _)
      have hP : (Ps ^ (K - k) *ᵥ |bellman M γ (V k) - V (k + 1)|) s ≤ C * E := by
        obtain ⟨j, hj⟩ : ∃ j, K - k = j + 1 := ⟨K - k - 1, by omega⟩
        rw [hj, pow_succ]
        exact (mulVec_abs_le (mul_le_of_le (pow_mem (hmem πs) j)
          (transitionMatrix_le hC πs)) _ s).trans (mul_le_mul_of_nonneg_left hE' hC0)
      have hQ : (((List.range' (k + 1) (K - k)).reverse.map
          fun j => transitionMatrix M (π j)).prod *ᵥ |bellman M γ (V k) - V (k + 1)|) s ≤
          C * E := by
        have hL : ∀ R ∈ (List.range' (k + 1) (K - k)).reverse.map
            (fun j => transitionMatrix M (π j)),
            R ∈ rowStochastic ℝ S ∧ ∀ z y, R z y ≤ C * μ y := by
          intro R hR
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hR
          exact ⟨hmem _, transitionMatrix_le hC _⟩
        exact (mulVec_abs_le (prod_le_of_le _ (by simp; omega) hL) _ s).trans
          (mul_le_mul_of_nonneg_left hE' hC0)
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _)
      have h1 := mulVec_abs_le_norm (pow_mem (hmem πs) (K + 1)) (Vs - V 0) s
      have h2 := mulVec_abs_le_norm (Submonoid.list_prod_mem (rowStochastic ℝ S)
        (l := (List.range (K + 1)).reverse.map fun j => transitionMatrix M (π j))
        (fun R hR => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hR; exact hmem _)) (Vs - V 0) s
      rw [← dist_eq_norm] at h1 h2
      linarith
  -- the resolvent maps a function below `c` below `c / (1 - γ)`
  have hres := (hmain s).trans (show _ ≤ c / (1 - γ) by
    rw [inv_mulVec_eq_mrpValue (hmem (π K)) hγ0 hγ1]
    have := mrpValue_mono (hmem (π K)) hγ0 hγ1 (fun s => hw s)
    rw [mrpValue_const] at this
    exact this s)
  refine hres.trans (le_of_eq ?_)
  -- `∑_{k < K} γ^(K - k) = γ (1 - γ^K) / (1 - γ)`
  have hgeom : ∑ k ∈ range K, γ ^ (K - k) = γ * (1 - γ ^ K) / (1 - γ) := by
    have h := sum_range_reflect (fun k => γ ^ (k + 1)) K
    rw [sum_congr rfl fun k hk => by rw [show K - 1 - k + 1 = K - k by
      have := mem_range.1 hk; omega]] at h
    rw [h]
    simp only [pow_succ, ← sum_mul]
    have h2 : γ - 1 ≠ 0 := by linarith
    rw [geom_sum_eq (by linarith : γ ≠ 1), div_mul_eq_mul_div, div_eq_div_iff h2 h1γ.ne']
    ring
  simp only [c, ← sum_mul, hgeom]
  field_simp

end Transport

/-! ### Concentration -/

section Concentration

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Fintype A] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- The products of a law over all tuples sum to `1`.
private theorem sum_prod_eq_one {q : S → ℝ} (hq1 : ∑ z, q z = 1) (m : ℕ) :
    ∑ y : Fin m → S, ∏ j, q (y j) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin m => q)]
  simp [hq1]

omit [Fintype A] [Nonempty A] in
-- Hoeffding's inequality for `m` independent draws from a law `q` on the states, as a sum.
private theorem sum_prod_le_of_hoeffding {q : S → ℝ} (hq0 : ∀ z, 0 ≤ q z)
    (hq1 : ∑ z, q z = 1) {g : S → ℝ} {B : ℝ} (hg : ∀ z z', g z - g z' ≤ B) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ y ∈ univ.filter (fun y : Fin m → S => t ≤ |(1 / m : ℝ) * ∑ j, g (y j) - ∑ z, q z * g z|),
      ∏ j, q (y j) ≤ 2 * Real.exp (-2 * m * t ^ 2 / B ^ 2) := by
  have hle1 : ∑ y ∈ univ.filter (fun y : Fin m → S =>
      t ≤ |(1 / m : ℝ) * ∑ j, g (y j) - ∑ z, q z * g z|), ∏ j, q (y j) ≤ 1 := by
    rw [← sum_prod_eq_one hq1 m]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun y _ _ => prod_nonneg fun j _ => hq0 _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    linarith
  -- the product law on the tuples
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  obtain ⟨z₀, -, hz₀⟩ := exists_min_image univ g univ_nonempty
  set ν : Measure S := (PMF.ofFintype (fun z => ENNReal.ofReal (q z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hq0 z, hq1, ENNReal.ofReal_one])).toMeasure
  have hν : ∀ z, ν.real {z} = q z := fun z => by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq0 z)]
  set ρ := Measure.pi fun _ : Fin m => ν
  have hind : iIndepFun (fun j (y : Fin m → S) => g (y j)) ρ :=
    iIndepFun_pi (X := fun _ => g) fun _ => (measurable_of_finite g).aemeasurable
  have hb := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind
    (fun _ => (measurable_of_finite _).aemeasurable) (a := g z₀) (b := g z₀ + B)
    (fun j => Filter.Eventually.of_forall fun y =>
      ⟨hz₀ _ (mem_univ _), by linarith [hg (y j) z₀]⟩) ht
  have hmean : ∀ j, ρ[fun y : Fin m → S => g (y j)] = ∑ z, q z * g z := fun j => by
    rw [integral_comp_eval (measurable_of_finite g).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp only [hν, smul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_sub_cancel_left] at hb
  rw [show (1 / m : ℝ) * (m * ∑ z, q z * g z) = ∑ z, q z * g z by field_simp] at hb
  refine le_trans (le_of_eq ?_) hb
  have hset : {y : Fin m → S | t ≤ |(1 / m : ℝ) * ∑ j, g (y j) - ∑ z, q z * g z|} =
      ↑(univ.filter fun y : Fin m → S => t ≤ |(1 / m : ℝ) * ∑ j, g (y j) - ∑ z, q z * g z|) := by
    ext y
    simp
  rw [hset, ← sum_measureReal_singleton]
  refine sum_congr rfl fun y _ => ?_
  rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun j _ => by rw [← measureReal_def, hν]

-- The joint variable of the state `X i` and its next states for the action `a`.
private def jointVar {Ω : Type*} {N m : ℕ} (X : Fin N → Ω → S) (Y : Fin N → A → Fin m → Ω → S)
    (i : Fin N) (a : A) (ω : Ω) : S × (Fin m → S) :=
  (X i ω, fun j => Y i a j ω)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N m : ℕ} {X : Fin N → Ω → S}
  {Y : Fin N → A → Fin m → Ω → S} {μ : S → ℝ} {M : MDP S A ℝ}

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The law of the joint variable, from the hypothesis on the samples.
private theorem measureReal_jointVar_preimage [IsFiniteMeasure P] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i a j, Measurable (Y i a j))
    (hlaw : ∀ i a s (y : Fin m → S), P.real {ω | X i ω = s ∧ ∀ j, Y i a j ω = y j} =
      μ s * ∏ j, M.prob s a (y j)) (i : Fin N) (a : A) (T : Finset (S × (Fin m → S))) :
    P.real (jointVar X Y i a ⁻¹' T) = ∑ z ∈ T, μ z.1 * ∏ j, M.prob z.1 a (z.2 j) := by
  have hmeas : Measurable (jointVar X Y i a) :=
    (hX i).prodMk (Measurable.of_eval fun j => hY i a j)
  rw [← sum_measureReal_preimage_singleton T fun z _ => hmeas (measurableSet_singleton z)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hlaw i a z.1 z.2]
  congr 1
  ext ω
  simp [jointVar, Prod.ext_iff, funext_iff]

omit [Fintype A] in
-- Each state `X i` has the law `μ`.
private theorem measureReal_X_eq [IsFiniteMeasure P] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i a j, Measurable (Y i a j)) (hM : M.Stochastic)
    (hlaw : ∀ i a s (y : Fin m → S), P.real {ω | X i ω = s ∧ ∀ j, Y i a j ω = y j} =
      μ s * ∏ j, M.prob s a (y j)) (i : Fin N) (s : S) :
    P.real {ω | X i ω = s} = μ s := by
  classical
  let a : A := Classical.arbitrary A
  have h := measureReal_jointVar_preimage hX hY hlaw i a (univ.filter fun z => z.1 = s)
  rw [show jointVar X Y i a ⁻¹' ↑(univ.filter fun z : S × (Fin m → S) => z.1 = s) =
    {ω | X i ω = s} by ext ω; simp [jointVar]] at h
  rw [h, sum_filter, Fintype.sum_prod_type,
    sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  rw [← mul_sum, sum_prod_eq_one (hM.2 s a) m, mul_one]

end Concentration

/-! ### Sampled updates -/

section Sampled

variable {M : MDP S A ℝ} {γ : ℝ} {m : ℕ}

omit [Fintype S] in
-- Two maxima over the actions differ by at most the largest difference.
private theorem abs_sup'_sub_sup'_le {u v : A → ℝ} {c : ℝ} (h : ∀ a, |u a - v a| ≤ c) :
    |univ.sup' univ_nonempty u - univ.sup' univ_nonempty v| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun a _ => by linarith [(abs_le.1 (h a)).2, le_sup' v (mem_univ a)]
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun a _ => by linarith [(abs_le.1 (h a)).1, le_sup' u (mem_univ a)]

-- The sampled update is within `γ ε` of the Bellman update when every sample mean is within `ε`.
private theorem abs_sampledBellman_sub_le (hγ0 : 0 ≤ γ) {ε : ℝ} (g : S → ℝ) (x : S)
    (y : A → Fin m → S)
    (h : ∀ a, |(1 / m : ℝ) * ∑ j, g (y a j) - ∑ z, M.prob x a z * g z| ≤ ε) :
    |sampledBellman M γ g x y - bellman M γ g x| ≤ γ * ε := by
  refine abs_sup'_sub_sup'_le fun a => ?_
  simp only [qValue]
  rw [show M.reward x a + γ * ((1 / m : ℝ) * ∑ j, g (y a j)) -
      (M.reward x a + γ * ∑ z, M.prob x a z * g z) =
      γ * ((1 / m : ℝ) * ∑ j, g (y a j) - ∑ z, M.prob x a z * g z) by ring, abs_mul,
    abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left (h a) hγ0

-- The empirical loss is within `γ ε` of the loss against the Bellman update at the samples.
private theorem abs_empiricalLoss_sub_le (hγ0 : 0 ≤ γ) {ε : ℝ} {Ω : Type*} {N : ℕ}
    {X : Fin N → Ω → S} {Y : Fin N → A → Fin m → Ω → S} (hN : 0 < N) (f g : S → ℝ) (ω : Ω)
    (h : ∀ i a, |(1 / m : ℝ) * ∑ j, g (Y i a j ω) - ∑ z, M.prob (X i ω) a z * g z| ≤ ε) :
    |empiricalLoss M γ X Y f g ω - ((1 / N : ℝ) * ∑ i, |f (X i ω) - bellman M γ g (X i ω)|)| ≤
      γ * ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold empiricalLoss
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  calc (1 / N : ℝ) * |∑ i, (|f (X i ω) - sampledBellman M γ g (X i ω) (fun a j => Y i a j ω)| -
        |f (X i ω) - bellman M γ g (X i ω)|)|
      ≤ (1 / N : ℝ) * ∑ i, (γ * ε) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun i _ => ?_)) (by positivity)
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        rw [show f (X i ω) - sampledBellman M γ g (X i ω) (fun a j => Y i a j ω) -
          (f (X i ω) - bellman M γ g (X i ω)) =
          -(sampledBellman M γ g (X i ω) (fun a j => Y i a j ω) - bellman M γ g (X i ω)) by ring,
          abs_neg]
        exact abs_sampledBellman_sub_le hγ0 g _ _ (h i)
    _ = γ * ε := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Sampled

/-- **Fitted value iteration with samples.** Let $S$ be a finite set of states and $A$ a
finite nonempty set of $|A|$ actions, with rewards $r(s, a)$, transition probabilities
$p(s, a, s')$ and a discount $0 \le \gamma < 1$. Write $T$ for the Bellman operator,
$Tg(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} p(s, a, s') g(s')\bigr)$; a policy $\pi$ is
greedy for $g$ when $\pi(s)$ attains this maximum in every state $s$. Write $V^*$ for the optimal
value, $V^\pi$ for the value of a policy $\pi$, and $\|V\| = \max_s |V(s)|$. Let $\mu$ be a
function on the states and $C$ a number with $p(s, a, y) \le C \mu(y)$ for all $s$, $a$, $y$. Let
$F$ be a finite set of $|F|$ functions on the states, and $B_1$, $B_2$, $D$ numbers such that
$|f(s) - Tg(s)| \le B_1$ and $g(s) - g(s') \le B_2$ for all $f, g \in F$ and all states $s, s'$,
and such that for every $g \in F$ some $f \in F$ has $\sum_s \mu(s) |f(s) - Tg(s)| \le D$.

Let $X_1, \dots, X_N$ be independent random states and $Y_{i, a, j}$, for $i \le N$, actions $a$ and
$j \le m$, random states such that for all $i$, $a$, $s$ and $y_1, \dots, y_m$,

$$P(X_i = s,\ Y_{i, a, 1} = y_1, \dots, Y_{i, a, m} = y_m) = \mu(s) \prod_{j=1}^m p(s, a, y_j).$$

For functions $f, g$ on the states let
$\hat T_i g = \max_a \bigl(r(X_i, a) + \frac{\gamma}{m} \sum_{j=1}^m g(Y_{i, a, j})\bigr)$ and
$\hat L(f; g) = \frac{1}{N} \sum_{i=1}^N |f(X_i) - \hat T_i g|$, with $x / 0 = 0$. Then for all
$\varepsilon_1, \varepsilon_2 \ge 0$ there is an event $G$ with

$$
P(G^c) \le 2 |F|^2 e^{-2 N \varepsilon_1^2 / B_1^2} +
2 N |A| |F| e^{-2 m \varepsilon_2^2 / B_2^2}
$$

such that on $G$ the following holds for all functions $V_0, V_1, \dots$ with $V_0 \in F$ and, for
every $k$, $V_{k+1} \in F$ and $\hat L(V_{k+1}; V_k) \le \hat L(f; V_k)$ for all $f \in F$; for all
policies $\pi_0, \pi_1, \dots$ with $\pi_k$ greedy for $V_k$; for all $K$; and for all states $s$:

$$
V^*(s) - V^{\pi_K}(s) \le \frac{2\gamma (1 - \gamma^K)}{(1 - \gamma)^2} C (D + 2 \varepsilon_1 +
2 \gamma \varepsilon_2) + \frac{2 \gamma^{K+1}}{1 - \gamma} \|V^* - V_0\|.
$$

Source: derived here: the bound with explicit constants at every iteration, for a finite class of
functions, and the proofs. Fitted value iteration with the same samples at every iteration is
studied in [R. Munos and Cs. Szepesvári, *Finite-Time Bounds for Fitted Value Iteration*, Journal of
Machine Learning Research 9, 815–857, 2008][munos2008fvi], §4.2, whose Lemma 2 and Theorem 2 give
bounds of this kind for general classes of functions, through their covering numbers and with
weighted $L_p$ losses, with constants that are not given. -/
theorem optimalValue_sub_policyValue_le_fittedValueIteration {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace S] [MeasurableSingletonClass S] {μ : S → ℝ} {C : ℝ}
    (hC : ∀ s a y, M.prob s a y ≤ C * μ y) (F : Finset (S → ℝ)) {B₁ B₂ D : ℝ}
    (hB₁ : ∀ f ∈ F, ∀ g ∈ F, ∀ s, |f s - bellman M γ g s| ≤ B₁)
    (hB₂ : ∀ g ∈ F, ∀ s s', g s - g s' ≤ B₂)
    (hD : ∀ g ∈ F, ∃ f ∈ F, ∑ s, μ s * |f s - bellman M γ g s| ≤ D)
    {N m : ℕ} (X : Fin N → Ω → S) (Y : Fin N → A → Fin m → Ω → S)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i a j, Measurable (Y i a j)) (hind : iIndepFun X P)
    (hlaw : ∀ i a s (y : Fin m → S), P.real {ω | X i ω = s ∧ ∀ j, Y i a j ω = y j} =
      μ s * ∏ j, M.prob s a (y j))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    ∃ G : Set Ω, MeasurableSet G ∧
      P.real Gᶜ ≤ 2 * F.card ^ 2 * Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) +
        2 * N * Fintype.card A * F.card * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) ∧
      ∀ ω ∈ G, ∀ (V : ℕ → S → ℝ) (π : ℕ → S → A), V 0 ∈ F →
        (∀ k, V (k + 1) ∈ F ∧ ∀ f ∈ F,
          empiricalLoss M γ X Y (V (k + 1)) (V k) ω ≤ empiricalLoss M γ X Y f (V k) ω) →
        (∀ k, policyBellman M γ (π k) (V k) = bellman M γ (V k)) →
        ∀ K s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π K) s ≤
          2 * γ * (1 - γ ^ K) / (1 - γ) ^ 2 * (C * (D + 2 * ε₁ + 2 * γ * ε₂)) +
            2 * γ ^ (K + 1) / (1 - γ) * dist (optimalValue M γ hM hγ0 hγ1) (V 0) := by
  classical
  have := hind.isProbabilityMeasure
  have hbound0 : 0 ≤ 2 * (F.card : ℝ) ^ 2 * Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) +
      2 * N * Fintype.card A * F.card * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) := by positivity
  -- without samples the bound is at least `1`, or there is no run
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · by_cases hF : F.Nonempty
    · refine ⟨∅, MeasurableSet.empty, ?_, fun ω hω => hω.elim⟩
      have h1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
      rw [Set.compl_empty, probReal_univ]
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one,
        add_zero]
      nlinarith
    · rw [not_nonempty_iff_eq_empty] at hF
      exact ⟨Set.univ, MeasurableSet.univ, by simp,
        fun ω _ V π h0 => by simp [hF] at h0⟩
  -- the law `μ` of the states
  have hlawX := measureReal_X_eq hX hY hM hlaw
  let i₀ : Fin N := ⟨0, hN⟩
  have hμ0 : ∀ s, 0 ≤ μ s := fun s => hlawX i₀ s ▸ measureReal_nonneg
  have hμ1 : ∑ s, μ s = 1 := by
    rw [← sum_congr rfl fun s _ => hlawX i₀ s]
    rw [show ∑ s, P.real {ω | X i₀ ω = s} = ∑ s ∈ univ, P.real (X i₀ ⁻¹' {s}) from rfl,
      sum_measureReal_preimage_singleton univ fun s _ => hX i₀ (measurableSet_singleton s),
      coe_univ, Set.preimage_univ, probReal_univ]
  have hC0 : 0 ≤ C := by
    obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := μ)
      (by rw [hμ1]; exact one_ne_zero)
    let a : A := Classical.arbitrary A
    have h1 : (1 : ℝ) ≤ C := by
      calc (1 : ℝ) = ∑ y, M.prob s a y := (hM.2 s a).symm
        _ ≤ ∑ y, C * μ y := sum_le_sum fun y _ => hC s a y
        _ = C := by rw [← mul_sum, hμ1, mul_one]
    linarith
  have hint : ∀ (k : S → ℝ) (i : Fin N), P[fun ω => k (X i ω)] = ∑ s, μ s * k s := by
    intro k i
    rw [← integral_map (hX i).aemeasurable (measurable_of_finite k).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    refine sum_congr rfl fun s _ => ?_
    rw [map_measureReal_apply (hX i) (measurableSet_singleton s), smul_eq_mul]
    exact congrArg (· * k s) (hlawX i s)
  -- the bad events
  let h : (S → ℝ) → (S → ℝ) → S → ℝ := fun f g s => |f s - bellman M γ g s|
  let bad1 : (S → ℝ) → (S → ℝ) → Set Ω := fun f g =>
    {ω | ε₁ ≤ |(1 / N : ℝ) * ∑ i, h f g (X i ω) - ∑ s, μ s * h f g s|}
  let bad2 : Fin N → A → (S → ℝ) → Set Ω := fun i a g =>
    {ω | ε₂ ≤ |(1 / m : ℝ) * ∑ j, g (Y i a j ω) - ∑ z, M.prob (X i ω) a z * g z|}
  have hbad1 : ∀ f ∈ F, ∀ g ∈ F, P.real (bad1 f g) ≤ 2 * Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) := by
    intro f hf g hg
    have hb := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
      (hind.comp (fun _ => h f g) fun _ => measurable_of_finite _)
      (fun i => ((measurable_of_finite _).comp (hX i)).aemeasurable) (a := 0) (b := B₁)
      (fun i => Filter.Eventually.of_forall fun ω => ⟨abs_nonneg _, hB₁ f hf g hg _⟩) hε₁
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Function.comp_def, hint, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_zero] at hb
    rw [show (1 / N : ℝ) * (N * ∑ s, μ s * h f g s) = ∑ s, μ s * h f g s by field_simp] at hb
    exact hb
  have hbad2 : ∀ i a, ∀ g ∈ F, P.real (bad2 i a g) ≤
      2 * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) := by
    intro i a g hg
    have hset : bad2 i a g = jointVar X Y i a ⁻¹' ↑(univ.filter fun z : S × (Fin m → S) =>
        ε₂ ≤ |(1 / m : ℝ) * ∑ j, g (z.2 j) - ∑ y, M.prob z.1 a y * g y|) := by
      ext ω
      simp [bad2, jointVar]
    rw [hset, measureReal_jointVar_preimage hX hY hlaw, sum_filter, Fintype.sum_prod_type]
    calc ∑ s, ∑ y : Fin m → S, (if ε₂ ≤ |(1 / m : ℝ) * ∑ j, g (y j) -
          ∑ z, M.prob s a z * g z| then μ s * ∏ j, M.prob s a (y j) else 0)
        = ∑ s, μ s * ∑ y ∈ univ.filter (fun y : Fin m → S => ε₂ ≤ |(1 / m : ℝ) *
            ∑ j, g (y j) - ∑ z, M.prob s a z * g z|), ∏ j, M.prob s a (y j) := by
          refine sum_congr rfl fun s _ => ?_
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun y _ => by split_ifs <;> simp
      _ ≤ ∑ s, μ s * (2 * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2)) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (sum_prod_le_of_hoeffding (hM.1 s a) (hM.2 s a) (hB₂ g hg) m hε₂) (hμ0 s)
      _ = 2 * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) := by rw [← sum_mul, hμ1, one_mul]
  have hmeas1 : ∀ f g, MeasurableSet (bad1 f g) := fun f g =>
    (Measurable.of_eval hX) (Set.toFinite {x : Fin N → S |
      ε₁ ≤ |(1 / N : ℝ) * ∑ i, h f g (x i) - ∑ s, μ s * h f g s|}).measurableSet
  have hmeas2 : ∀ i a g, MeasurableSet (bad2 i a g) := fun i a g =>
    ((hX i).prodMk (Measurable.of_eval fun j => hY i a j)) (Set.toFinite {z : S × (Fin m → S) |
      ε₂ ≤ |(1 / m : ℝ) * ∑ j, g (z.2 j) - ∑ y, M.prob z.1 a y * g y|}).measurableSet
  refine ⟨((⋃ f ∈ F, ⋃ g ∈ F, bad1 f g) ∪ ⋃ i ∈ univ, ⋃ a ∈ univ, ⋃ g ∈ F, bad2 i a g)ᶜ,
    ?_, ?_, ?_⟩
  · exact (((F.measurableSet_biUnion fun f _ => F.measurableSet_biUnion fun g _ =>
      hmeas1 f g)).union (univ.measurableSet_biUnion fun i _ => univ.measurableSet_biUnion
        fun a _ => F.measurableSet_biUnion fun g _ => hmeas2 i a g)).compl
  · rw [compl_compl]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · calc P.real (⋃ f ∈ F, ⋃ g ∈ F, bad1 f g)
          ≤ ∑ f ∈ F, ∑ g ∈ F, P.real (bad1 f g) :=
            (measureReal_biUnion_finset_le _ _).trans
              (sum_le_sum fun f _ => measureReal_biUnion_finset_le _ _)
        _ ≤ ∑ f ∈ F, ∑ g ∈ F, 2 * Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) :=
            sum_le_sum fun f hf => sum_le_sum fun g hg => hbad1 f hf g hg
        _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
    · calc P.real (⋃ i ∈ univ, ⋃ a ∈ univ, ⋃ g ∈ F, bad2 i a g)
          ≤ ∑ i, ∑ a, ∑ g ∈ F, P.real (bad2 i a g) :=
            (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ =>
              (measureReal_biUnion_finset_le _ _).trans
                (sum_le_sum fun a _ => measureReal_biUnion_finset_le _ _))
        _ ≤ ∑ i : Fin N, ∑ a : A, ∑ g ∈ F, 2 * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) :=
            sum_le_sum fun i _ => sum_le_sum fun a _ => sum_le_sum fun g hg => hbad2 i a g hg
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · intro ω hω V π h0 hstep hπ K s
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    have hgood1 : ∀ f ∈ F, ∀ g ∈ F,
        |(1 / N : ℝ) * ∑ i, h f g (X i ω) - ∑ s, μ s * h f g s| ≤ ε₁ := fun f hf g hg =>
      (not_le.1 (hω.1 f hf g hg)).le
    have hgood2 : ∀ i a, ∀ g ∈ F, |(1 / m : ℝ) * ∑ j, g (Y i a j ω) -
        ∑ z, M.prob (X i ω) a z * g z| ≤ ε₂ := fun i a g hg =>
      (not_le.1 (hω.2 i (mem_univ i) a (mem_univ a) g hg)).le
    have hVF : ∀ k, V k ∈ F := fun k => by
      cases k with
      | zero => exact h0
      | succ k => exact (hstep k).1
    refine optimalValue_sub_policyValue_le_of_weighted hM hγ0 hγ1 hC0 hC V π hπ K
      (fun k _ => ?_) s
    obtain ⟨f, hf, hfD⟩ := hD (V k) (hVF k)
    have e1 := hgood1 (V (k + 1)) (hVF (k + 1)) (V k) (hVF k)
    have e2 := hgood1 f hf (V k) (hVF k)
    have e3 := abs_empiricalLoss_sub_le hγ0 hN (V (k + 1)) (V k) ω
      fun i a => hgood2 i a (V k) (hVF k)
    have e4 := abs_empiricalLoss_sub_le hγ0 hN f (V k) ω fun i a => hgood2 i a (V k) (hVF k)
    have e5 := (hstep k).2 f hf
    simp only [h] at e1 e2 hfD
    have e6 : ∑ y, μ y * |bellman M γ (V k) y - V (k + 1) y| =
        ∑ y, μ y * |V (k + 1) y - bellman M γ (V k) y| :=
      sum_congr rfl fun y _ => by rw [abs_sub_comm]
    rw [e6]
    rw [abs_le] at e1 e2 e3 e4
    linarith [e1.1, e2.2, e3.1, e4.2]

end Cslib.Algorithms.Lean.MarkovDecision
