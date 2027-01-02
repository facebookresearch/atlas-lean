/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.OccupationStrongLaw
import MathlibExt.Analysis.Series.Kronecker
import MathlibExt.Probability.SqMartingaleConvergence
import Mathlib.Topology.Instances.Matrix

/-!
# Least-squares temporal differences and least-squares policy evaluation

A linear iteration `θ (k + 1) = M_k θ k + c_k` whose coefficients converge, `M_k → M` and `c_k → c`,
with `M ^ n → 0`, converges to the unique solution of `θ = M θ + c`
(`tendsto_of_tendsto_mulVec_add`). Along one trajectory of a finite irreducible Markov chain, with a
discount `0 ≤ γ < 1` and linearly independent features, least-squares temporal differences (LSTD)
and least-squares policy evaluation (LSPE) with a constant step in `(0, 2 / (1 + γ))` converge
almost surely to the solution of the projected Bellman equation (`tendsto_lstd_lspe`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped Topology

open MathlibExt.Probability.FiniteMarkovChain

namespace Cslib.MachineLearning.StochasticApproximation.LeastSquaresPolicyEvaluation

/-! ### Linear iterations with converging coefficients -/

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
-- The sum of the absolute values of the entries bounds a matrix on the maximum norm.
private theorem norm_mulVec_le (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    ‖B *ᵥ x‖ ≤ (∑ i, ∑ j, |B i j|) * ‖x‖ := by
  have h0 : 0 ≤ ∑ i, ∑ j, |B i j| := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg _))).2 fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j, B i j * x j| ≤ ∑ j, |B i j| * ‖x‖ :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
            (abs_nonneg _))
    _ = (∑ j, |B i j|) * ‖x‖ := by rw [sum_mul]
    _ ≤ (∑ i, ∑ j, |B i j|) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (single_le_sum (f := fun i => ∑ j, |B i j|)
          (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i)) (norm_nonneg _)

omit [DecidableEq ι] in
-- Along matrices tending to `B₀`, the sum of the absolute values of the entries of the difference
-- tends to `0`.
private theorem tendsto_sum_abs_sub {B : ℕ → Matrix ι ι ℝ} {B₀ : Matrix ι ι ℝ}
    (h : Tendsto B atTop (𝓝 B₀)) : Tendsto (fun k => ∑ i, ∑ j, |B k i j - B₀ i j|) atTop (𝓝 0) := by
  have h' : Tendsto (fun k => ∑ i, ∑ j, |B k i j - B₀ i j|) atTop
      (𝓝 (∑ i : ι, ∑ j : ι, |B₀ i j - B₀ i j|)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).sub tendsto_const_nhds).abs
  simpa using h'

omit [DecidableEq ι] in
-- Matrix-vector products are jointly continuous.
private theorem tendsto_mulVec {B : ℕ → Matrix ι ι ℝ} {B₀ : Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    {v₀ : ι → ℝ} (hB : Tendsto B atTop (𝓝 B₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => B k *ᵥ v k) atTop (𝓝 (B₀ *ᵥ v₀)) :=
  ((Continuous.matrix_mulVec continuous_fst continuous_snd).tendsto (B₀, v₀)).comp
    (hB.prodMk_nhds hv)

omit [Fintype ι] [DecidableEq ι] in
-- A nonnegative sequence with `a (k + 1) ≤ (ρ + η k) a k + ε k` from some index on, `ρ < 1` and
-- `η k, ε k → 0`, tends to `0`.
private theorem tendsto_zero_of_le_mul_add {a η ε : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (ha : ∀ k, 0 ≤ a k) (hη : Tendsto η atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hrec : ∀ᶠ k in atTop, a (k + 1) ≤ (ρ + η k) * a k + ε k) : Tendsto a atTop (𝓝 0) := by
  set ρ' := (1 + max ρ 0) / 2
  have hρ'0 : 0 ≤ ρ' := by positivity
  have hρ'1 : ρ' < 1 := by simp only [ρ']; linarith [max_lt hρ one_pos]
  have hgap : 0 < ρ' - max ρ 0 := by simp only [ρ']; linarith [max_lt hρ one_pos]
  have hrec' : ∀ᶠ k in atTop, a (k + 1) ≤ ρ' * a k + ε k := by
    filter_upwards [hrec, hη.eventually (Iio_mem_nhds hgap)] with k hk hηk
    have : ρ + η k ≤ ρ' := by linarith [le_max_left ρ 0, Set.mem_Iio.1 hηk]
    nlinarith [ha k]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ' : 0 < δ * (1 - ρ') / 2 := by
    have : 0 < 1 - ρ' := by linarith
    positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hrec'.and (hε.eventually (Iio_mem_nhds hδ')))
  -- A geometric upper bound for `a k - δ / 2` from `K` on
  have hgeom : ∀ n, a (K + n) - δ / 2 ≤ ρ' ^ n * |a K - δ / 2| := by
    intro n
    induction n with
    | zero => simpa using le_abs_self (a K - δ / 2)
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hK (K + n) (by omega)
      have h2' : ε (K + n) < δ * (1 - ρ') / 2 := h2
      calc a (K + (n + 1)) - δ / 2 ≤ ρ' * (a (K + n) - δ / 2) := by
            rw [← add_assoc]; nlinarith
        _ ≤ ρ' * (ρ' ^ n * |a K - δ / 2|) := mul_le_mul_of_nonneg_left ih hρ'0
        _ = ρ' ^ (n + 1) * |a K - δ / 2| := by ring
  have hpow : Tendsto (fun n => ρ' ^ n * |a K - δ / 2|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ'0 hρ'1).mul_const |a K - δ / 2|
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hpow.eventually (Iio_mem_nhds (half_pos hδ)))
  refine ⟨K + L, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ k by omega)
  have h1 := hgeom n
  have h2 : ρ' ^ n * |a K - δ / 2| < δ / 2 := hL n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha _)]
  linarith

/-- **Linear iterations whose coefficients converge to $M$ and $c$, with $M^n \to 0$, converge to
the solution of $\theta = M \theta + c$.** Let $M$ be a $d \times d$ real matrix with $M^n \to 0$,
and let $c \in \mathbb R^d$. Let $M_k \to M$ be matrices and $c_k \to c$ vectors, and let $\theta_0,
\theta_1, \dots$ satisfy $\theta_{k+1} = M_k \theta_k + c_k$ for all large $k$. Then the equation
$\theta = M \theta + c$ has a unique solution $\theta^*$, and $\theta_k \to \theta^*$.

Source: the argument of the proof of Proposition 9.3.1 (pp. 240–241) of [D. P. Bertsekas,
V. S. Borkar and A. Nedić, *Improved temporal difference methods with linear function
approximation*, in *Handbook of Learning and Approximate Dynamic Programming*, J. Si,
A. G. Barto, W. B. Powell and D. Wunsch (eds.), IEEE Press and Wiley, 2004,
231–255][bertsekas2004improved], read in the authors' copy, there for the matrices of λ-LSPE;
here for any matrix $M$ with $M^n \to 0$. -/
theorem tendsto_of_tendsto_mulVec_add {M : Matrix ι ι ℝ}
    (hM : Tendsto (fun n => M ^ n) atTop (𝓝 0)) {Mk : ℕ → Matrix ι ι ℝ}
    (hMk : Tendsto Mk atTop (𝓝 M)) {c : ι → ℝ} {ck : ℕ → ι → ℝ} (hck : Tendsto ck atTop (𝓝 c))
    {θ : ℕ → ι → ℝ} (hθ : ∀ᶠ k in atTop, θ (k + 1) = Mk k *ᵥ θ k + ck k) :
    ∃ θs : ι → ℝ, (∀ x, x = M *ᵥ x + c ↔ x = θs) ∧ Tendsto θ atTop (𝓝 θs) := by
  -- a fixed vector of `M` is `0`
  have hfix : ∀ x, M *ᵥ x = x → x = 0 := fun x hx => by
    have hpow : ∀ n, M ^ n *ᵥ x = x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hx, ih]
    have h := tendsto_mulVec hM (tendsto_const_nhds (x := x))
    simp only [hpow, zero_mulVec] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hdet : (1 - M).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv0 (hfix v hv.symm)
  have hunit : IsUnit (1 - M).det := isUnit_iff_ne_zero.2 hdet
  set θs := (1 - M)⁻¹ *ᵥ c
  have hθs : (1 - M) *ᵥ θs = c := by rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have hiff : ∀ x, x = M *ᵥ x + c ↔ x = θs := fun x => by
    constructor
    · intro hx
      have h1 : (1 - M) *ᵥ (x - θs) = 0 := by
        rw [mulVec_sub, hθs, sub_mulVec, one_mulVec]
        nth_rewrite 1 [hx]
        abel
      have h2 : M *ᵥ (x - θs) = x - θs := by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1
        exact h1.symm
      exact sub_eq_zero.1 (hfix _ h2)
    · rintro rfl
      have := hθs
      rw [sub_mulVec, one_mulVec] at this
      rw [← this]
      abel
  refine ⟨θs, hiff, ?_⟩
  have hθs_fix : θs = M *ᵥ θs + c := (hiff θs).2 rfl
  -- a norm in which `M` contracts: `q x = ∑_{j < N} ‖M ^ j x‖`, with `‖M ^ N‖ ≤ 1/2`
  set s : Matrix ι ι ℝ → ℝ := fun B => ∑ i, ∑ j, |B i j|
  have hs0 : ∀ B, 0 ≤ s B := fun B => sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨N, hN1, hN⟩ : ∃ N, 1 ≤ N ∧ s (M ^ N) ≤ 1 / 2 := by
    have h := tendsto_sum_abs_sub hM
    simp only [Matrix.zero_apply, sub_zero] at h
    obtain ⟨N, hN⟩ :=
      eventually_atTop.1 (h.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨N + 1, by omega, hN (N + 1) (by omega)⟩
  set q : (ι → ℝ) → ℝ := fun x => ∑ j ∈ range N, ‖M ^ j *ᵥ x‖
  set K := max 1 (∑ j ∈ range N, s (M ^ j))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hq0 : ∀ x, 0 ≤ q x := fun x => sum_nonneg fun j _ => norm_nonneg _
  have hq_ge : ∀ x, ‖x‖ ≤ q x := fun x => by
    have h := single_le_sum (f := fun j => ‖M ^ j *ᵥ x‖) (fun j _ => norm_nonneg _)
      (mem_range.2 (show 0 < N by omega))
    simpa using h
  have hq_le : ∀ x, q x ≤ K * ‖x‖ := fun x => by
    calc q x ≤ ∑ j ∈ range N, s (M ^ j) * ‖x‖ := sum_le_sum fun j _ => norm_mulVec_le _ _
      _ = (∑ j ∈ range N, s (M ^ j)) * ‖x‖ := by rw [sum_mul]
      _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hq_add : ∀ x y, q (x + y) ≤ q x + q y := fun x y => by
    simp only [q, mulVec_add, ← sum_add_distrib]
    exact sum_le_sum fun j _ => norm_add_le _ _
  have hq_mat : ∀ B x, q (B *ᵥ x) ≤ K * s B * q x := fun B x => by
    calc q (B *ᵥ x) ≤ K * ‖B *ᵥ x‖ := hq_le _
      _ ≤ K * (s B * ‖x‖) := mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) hK0.le
      _ ≤ K * (s B * q x) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hq_ge x) (hs0 B)) hK0.le
      _ = K * s B * q x := by ring
  set ρ := 1 - 1 / (2 * K)
  have hρ : ρ < 1 := by
    have : 0 < 1 / (2 * K) := by positivity
    simp only [ρ]
    linarith
  have hq_M : ∀ x, q (M *ᵥ x) ≤ ρ * q x := fun x => by
    have hshift : q (M *ᵥ x) = q x - ‖x‖ + ‖M ^ N *ᵥ x‖ := by
      have h1 := sum_range_succ' (fun j => ‖M ^ j *ᵥ x‖) N
      have h2 := sum_range_succ (fun j => ‖M ^ j *ᵥ x‖) N
      simp only [pow_zero, one_mulVec] at h1
      have e : ∀ j, ‖M ^ j *ᵥ (M *ᵥ x)‖ = ‖M ^ (j + 1) *ᵥ x‖ := fun j => by
        rw [mulVec_mulVec, pow_succ]
      simp only [q, e]
      linarith
    have hMN : ‖M ^ N *ᵥ x‖ ≤ ‖x‖ / 2 := by
      have := norm_mulVec_le (M ^ N) x
      nlinarith [norm_nonneg x]
    have hqK : q x / (2 * K) ≤ ‖x‖ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hq_le x]
    rw [hshift]
    simp only [ρ]
    have : (1 - 1 / (2 * K)) * q x = q x - q x / (2 * K) := by ring
    rw [this]
    linarith
  -- the error recursion
  set e : ℕ → ι → ℝ := fun k => θ k - θs
  set η : ℕ → ℝ := fun k => K * s (Mk k - M)
  set ε : ℕ → ℝ := fun k => K * s (Mk k - M) * q θs + K * ‖ck k - c‖
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := tendsto_sum_abs_sub hMk
    simpa [η, s] using h.const_mul K
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => η k * q θs) atTop (𝓝 0) := by simpa using hη.mul_const (q θs)
    have h2 : Tendsto (fun k => K * ‖ck k - c‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hck).const_mul K
    simpa [ε, η] using h1.add h2
  have hrec : ∀ᶠ k in atTop, q (e (k + 1)) ≤ (ρ + η k) * q (e k) + ε k := by
    filter_upwards [hθ] with k hk
    have hdec : e (k + 1) = M *ᵥ e k + ((Mk k - M) *ᵥ e k + ((Mk k - M) *ᵥ θs + (ck k - c))) := by
      simp only [e, hk, sub_mulVec, mulVec_sub]
      nth_rewrite 1 [hθs_fix]
      abel
    rw [hdec]
    have h1 := hq_add (M *ᵥ e k) ((Mk k - M) *ᵥ e k + ((Mk k - M) *ᵥ θs + (ck k - c)))
    have h2 := hq_add ((Mk k - M) *ᵥ e k) ((Mk k - M) *ᵥ θs + (ck k - c))
    have h3 := hq_add ((Mk k - M) *ᵥ θs) (ck k - c)
    have h4 := hq_M (e k)
    have h5 := hq_mat (Mk k - M) (e k)
    have h6 := hq_mat (Mk k - M) θs
    have h7 := hq_le (ck k - c)
    simp only [η, ε]
    nlinarith
  have hq_lim := tendsto_zero_of_le_mul_add hρ (fun k => hq0 (e k)) hη hε hrec
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
    (fun k => hq_ge (e k)) hq_lim)

end Linear

/-! ### Averages along the chain -/

section Chain

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {ℱ : Filtration ℕ m0} {X : ℕ → Ω → Fin (N + 1)} {P : StochasticMatrix N}

omit [IsProbabilityMeasure μ] in
-- Under a stationary law, the law after `n` steps is the same.
private theorem sum_mul_matPow {π : StochasticMatrix.Distribution N} (hπ : P.IsStationary π) :
    ∀ n j, ∑ i, π.val i * P.matPow n i j = π.val j
  | 0, j => by simp [StochasticMatrix.matPow]
  | n + 1, j => by
    simp only [StochasticMatrix.matPow, mul_sum]
    rw [sum_comm]
    have hπ' : ∀ k, ∑ i, π.val i * P.prob i k = π.val k := hπ
    simp_rw [← mul_assoc, ← sum_mul, hπ']
    exact sum_mul_matPow hπ n j

omit [IsProbabilityMeasure μ] in
-- The stationary law of an irreducible chain is positive.
private theorem stationary_pos (hirr : P.IsIrreducible) {π : StochasticMatrix.Distribution N}
    (hπ : P.IsStationary π) (x : Fin (N + 1)) : 0 < π.val x := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < π.val i := by
    by_contra h
    push Not at h
    have : ∑ i, π.val i = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (π.nonneg i)
    linarith [π.sum_one]
  obtain ⟨n, -, hn⟩ := hirr i x
  rw [← sum_mul_matPow hπ n x]
  exact lt_of_lt_of_le (mul_pos hi hn) (single_le_sum (f := fun k => π.val k * P.matPow n k x)
    (fun k _ => mul_nonneg (π.nonneg k) (P.matPow_nonneg n k x)) (mem_univ i))

-- The frequency of the transitions from `x` to `y`, minus its prediction from the visits to `x`,
-- averages to `0` almost surely.
private theorem ae_tendsto_transition_innovation (hX : IsFiniteMarkovChain X P ℱ μ)
    (x y : Fin (N + 1)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, (if X k ω = x then (1 : ℝ) else 0) *
      ((if X (k + 1) ω = y then 1 else 0) - P.prob x y)) / n) atTop (𝓝 0) := by
  set Ix : ℕ → Ω → ℝ := fun k ω => if X k ω = x then 1 else 0
  set Iy : ℕ → Ω → ℝ := fun k ω => if X (k + 1) ω = y then 1 else 0
  set e : ℕ → Ω → ℝ := fun k => Ix k * (Iy k - fun _ => P.prob x y)
  have hmIx (k : ℕ) : StronglyMeasurable[ℱ k] (Ix k) := by
    change StronglyMeasurable[ℱ k] ((fun s : Fin (N + 1) => if s = x then (1 : ℝ) else 0) ∘ X k)
    exact ((measurable_of_finite _).comp (hX.adapted k)).stronglyMeasurable
  have hmIy (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (Iy k) := by
    change StronglyMeasurable[ℱ (k + 1)]
      ((fun s : Fin (N + 1) => if s = y then (1 : ℝ) else 0) ∘ X (k + 1))
    exact ((measurable_of_finite _).comp (hX.adapted (k + 1))).stronglyMeasurable
  have hp0 := P.nonneg x y
  have hp1 : P.prob x y ≤ 1 :=
    (single_le_sum (fun z _ => P.nonneg x z) (mem_univ y)).trans_eq (P.row_sum x)
  have he (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    ((hmIx k).mono (ℱ.mono k.le_succ)).mul ((hmIy k).sub stronglyMeasurable_const)
  have hb (k : ℕ) (ω : Ω) : |e k ω| ≤ 1 := by
    simp only [e, Ix, Iy, Pi.mul_apply, Pi.sub_apply, abs_le]
    split_ifs <;> constructor <;> linarith
  have hIy (k : ℕ) : Integrable (Iy k) μ := Integrable.of_bound
    ((hmIy k).mono (ℱ.le _)).aestronglyMeasurable 1 <| ae_of_all _ fun ω => by
      by_cases h : X (k + 1) ω = y <;> simp [Iy, h]
  have hIyc (k : ℕ) : Integrable (Iy k - fun _ => P.prob x y) μ := (hIy k).sub (integrable_const _)
  have hint (k : ℕ) : Integrable (e k) μ := Integrable.of_bound
    ((he k).mono (ℱ.le _)).aestronglyMeasurable 1 <| ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using hb k ω
  have hz (k : ℕ) : μ[e k | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hmIx k) (hint k) (hIyc k),
      condExp_sub (hIy k) (integrable_const (P.prob x y)) (ℱ k), hX.markov_prop k y]
      with ω h1 h2 h3
    rw [h1, Pi.mul_apply, h2, Pi.sub_apply, condExp_const (ℱ.le k)]
    change Ix k ω * (μ[Iy k | ℱ k] ω - P.prob x y) = 0
    rw [show μ[Iy k | ℱ k] ω = P.prob (X k ω) y from h3]
    by_cases hx : X k ω = x <;> simp [Ix, hx]
  exact ae_tendsto_sum_div_of_condExp_eq_zero he (fun k => ae_of_all _ (hb k)) hz

end Chain

/-! ### LSTD and LSPE -/

section LeastSquares

-- A weighted sum of outer products applied to a vector.
private theorem sum_smul_vecMulVec_mulVec {κ ι : Type*} [Fintype κ] [Fintype ι] (a : κ → ℝ)
    (u w : κ → ι → ℝ) (v : ι → ℝ) :
    (∑ x, a x • vecMulVec (u x) (w x)) *ᵥ v = ∑ x, (a x * (w x ⬝ᵥ v)) • u x := by
  ext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {ℱ : Filtration ℕ m0} {X : ℕ → Ω → Fin (N + 1)} {P : StochasticMatrix N}

/-- **LSTD, and LSPE with a constant step $0 < s < 2 / (1 + \gamma)$, converge almost surely along
one trajectory of a finite irreducible chain, for $0 \le \gamma < 1$ and linearly independent
features.** Let $(X_t)$ be a Markov chain on a finite state space $S$ with an irreducible transition
matrix $p$ and stationary law $\pi$, from any initial law. Let $r(x, y)$ be the reward of a
transition from $x$ to $y$, $0 \le \gamma < 1$ a discount, and $\varphi(x) \in \mathbb R^d$ feature
vectors such that $\varphi(\cdot)^\top v = 0$ on all of $S$ only for $v = 0$. From the trajectory,
for $k \ge 1$, let $$C_k = \frac1k \sum_{t < k} \varphi(X_t) \varphi(X_t)^\top, \qquad A_k = \frac1k
\sum_{t < k} \varphi(X_t) \bigl(\varphi(X_t) - \gamma \varphi(X_{t+1})\bigr)^\top, \qquad b_k =
\frac1k \sum_{t < k} r(X_t, X_{t+1}) \varphi(X_t),$$ and let $0 < s < 2 / (1 + \gamma)$ be a step.
Then there is a unique $\theta^* \in \mathbb R^d$ solving the projected Bellman equation $$\sum_x
\pi(x) \Bigl(\sum_y p(x, y) \bigl(r(x, y) + \gamma \varphi(y)^\top \theta\bigr) - \varphi(x)^\top
\theta\Bigr) \varphi(x) = 0,$$ that is, with $V_\theta(x) = \varphi(x)^\top \theta$, the function
$V_{\theta^*}$ is the $\pi$-weighted least-squares projection, onto the functions $V_\theta$, of $x
\mapsto \sum_y p(x, y) \bigl(r(x, y) + \gamma V_{\theta^*}(y)\bigr)$. Almost surely, $C_k$ and $A_k$
are invertible for all large $k$, and
1. (LSTD) $A_k^{-1} b_k \to \theta^*$;
2. (LSPE) every sequence with $\theta_{k+1} = \theta_k + s\, C_k^{-1} (b_k - A_k \theta_k)$
   whenever $C_k$ is invertible (and any $\theta_{k+1}$ otherwise) converges to $\theta^*$.

Source: derived here, except for these cases. For a chain whose $n$-step transition probabilities
converge to positive limits, item 1 is the case λ = 0 of Proposition 3.1 (p. 10) of
[A. Nedić and D. P. Bertsekas, *Least squares policy evaluation algorithms with linear function
approximation*, Discrete Event Dynamic Systems 13, 79–110, 2003][nedic2003lspe], read in the
authors' copy, and item 2 is the case λ = 0 of Proposition 9.3.1 (pp. 240–241) of
[D. P. Bertsekas, V. S. Borkar and A. Nedić, *Improved temporal difference methods with linear
function approximation*, in *Handbook of Learning and Approximate Dynamic Programming*, J. Si,
A. G. Barto, W. B. Powell and D. Wunsch (eds.), IEEE Press and Wiley, 2004,
231–255][bertsekas2004improved], read in the authors' copy. For an ergodic chain, in the sense
of their theorem, with as many features as states, item 1 is Theorem 2 of [S. J. Bradtke and
A. G. Barto, *Linear least-squares algorithms for temporal difference learning*, Machine Learning
22, 33–57, 1996][bradtke1996linear], read. -/
theorem tendsto_lstd_lspe (hX : IsFiniteMarkovChain X P ℱ μ) (hirr : P.IsIrreducible)
    (π : StochasticMatrix.Distribution N) (hπ : P.IsStationary π)
    (r : Fin (N + 1) → Fin (N + 1) → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {d : ℕ}
    (φ : Fin (N + 1) → Fin d → ℝ) (hφ : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0)
    {C A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {b : ℕ → Ω → Fin d → ℝ}
    (hC : ∀ k ω, C k ω = (k : ℝ)⁻¹ • ∑ t ∈ range k, vecMulVec (φ (X t ω)) (φ (X t ω)))
    (hA : ∀ k ω, A k ω = (k : ℝ)⁻¹ •
      ∑ t ∈ range k, vecMulVec (φ (X t ω)) (φ (X t ω) - γ • φ (X (t + 1) ω)))
    (hb : ∀ k ω, b k ω = (k : ℝ)⁻¹ • ∑ t ∈ range k, r (X t ω) (X (t + 1) ω) • φ (X t ω))
    {s : ℝ} (hs0 : 0 < s) (hs2 : s * (1 + γ) < 2) :
    ∃ θs : Fin d → ℝ, (∀ θ, ∑ x, π.val x • ((∑ y, P.prob x y * (r x y + γ * (φ y ⬝ᵥ θ)) -
        φ x ⬝ᵥ θ) • φ x) = 0 ↔ θ = θs) ∧
      ∀ᵐ ω ∂μ, (∀ᶠ k in atTop, (C k ω).det ≠ 0 ∧ (A k ω).det ≠ 0) ∧
        Tendsto (fun k => (A k ω)⁻¹ *ᵥ b k ω) atTop (𝓝 θs) ∧
        ∀ θ : ℕ → Fin d → ℝ, (∀ k, (C k ω).det ≠ 0 →
          θ (k + 1) = θ k + s • ((C k ω)⁻¹ *ᵥ (b k ω - A k ω *ᵥ θ k))) →
          Tendsto θ atTop (𝓝 θs) := by
  classical
  have hπpos := stationary_pos hirr hπ
  have hπ' : ∀ k, ∑ i, π.val i * P.prob i k = π.val k := hπ
  -- the limit matrices and vector
  set Pφ : Fin (N + 1) → Fin d → ℝ := fun x => ∑ y, P.prob x y • φ y
  set Cm : Matrix (Fin d) (Fin d) ℝ := ∑ x, π.val x • vecMulVec (φ x) (φ x)
  set Am : Matrix (Fin d) (Fin d) ℝ := ∑ x, π.val x • vecMulVec (φ x) (φ x - γ • Pφ x)
  set bv : Fin d → ℝ := ∑ x, π.val x • ((∑ y, P.prob x y * r x y) • φ x)
  set Q : (Fin d → ℝ) → ℝ := fun v => ∑ x, π.val x * (φ x ⬝ᵥ v) ^ 2
  have hPφ : ∀ x v, Pφ x ⬝ᵥ v = ∑ y, P.prob x y * (φ y ⬝ᵥ v) := fun x v => by
    simp only [Pφ, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hCm : ∀ v, Cm *ᵥ v = ∑ x, (π.val x * (φ x ⬝ᵥ v)) • φ x := fun v =>
    sum_smul_vecMulVec_mulVec _ _ _ v
  have hAm : ∀ v, Am *ᵥ v =
      ∑ x, (π.val x * (φ x ⬝ᵥ v - γ * ∑ y, P.prob x y * (φ y ⬝ᵥ v))) • φ x := fun v => by
    rw [sum_smul_vecMulVec_mulVec]
    refine sum_congr rfl fun x _ => ?_
    rw [sub_dotProduct, smul_dotProduct, hPφ, smul_eq_mul]
  -- a weighted sum of features paired with `w`
  have hdot : ∀ (c : Fin (N + 1) → ℝ) (w : Fin d → ℝ),
      w ⬝ᵥ ∑ x, c x • φ x = ∑ x, c x * (φ x ⬝ᵥ w) := fun c w => by
    rw [dotProduct_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hquad : ∀ v, v ⬝ᵥ (Cm *ᵥ v) = Q v := fun v => by
    rw [hCm, hdot]
    exact sum_congr rfl fun x _ => by ring
  have hQ0 : ∀ v, 0 ≤ Q v := fun v => sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _)
  -- `Cm` is invertible
  have hCdet : Cm.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv0 (hφ v fun x => ?_)
    have hq : Q v = 0 := by rw [← hquad, hv, dotProduct_zero]
    have := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _))).1 hq x
      (mem_univ x)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (hπpos x).ne')
  have hCunit : IsUnit Cm.det := isUnit_iff_ne_zero.2 hCdet
  -- the LSPE matrix contracts the weighted norm of the values
  set M1 : Matrix (Fin d) (Fin d) ℝ := 1 - s • (Cm⁻¹ * Am)
  set ρ := |1 - s| + s * γ
  have hρ0 : 0 ≤ ρ := add_nonneg (abs_nonneg _) (mul_nonneg hs0.le hγ0)
  have hρ1 : ρ < 1 := by
    rcases le_or_gt s 1 with h | h
    · simp only [ρ]
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · simp only [ρ]
      rw [abs_of_neg (by linarith)]
      linarith
  set ρ2 := ρ ^ 2
  have hρ2_0 : 0 ≤ ρ2 := sq_nonneg _
  have hρ2_1 : ρ2 < 1 := by simp only [ρ2]; nlinarith
  have hcontr : ∀ v, Q (M1 *ᵥ v) ≤ ρ2 * Q v := fun v => by
    set y := v - Cm⁻¹ *ᵥ (Am *ᵥ v)
    set g : Fin (N + 1) → ℝ := fun x => γ * ∑ z, P.prob x z * (φ z ⬝ᵥ v)
    have hw : M1 *ᵥ v = (1 - s) • v + s • y := by
      simp only [M1, y, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
      module
    have hCy : Cm *ᵥ y = ∑ x, (π.val x * g x) • φ x := by
      have hinv : Cm *ᵥ (Cm⁻¹ *ᵥ (Am *ᵥ v)) = Am *ᵥ v := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hCunit, one_mulVec]
      rw [show y = v - Cm⁻¹ *ᵥ (Am *ᵥ v) from rfl, mulVec_sub, hinv, hCm, hAm,
        ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sub_smul]
      congr 1
      simp only [g]
      ring
    -- the projection does not increase the weighted norm
    have hQy : Q y ≤ ∑ x, π.val x * g x ^ 2 := by
      have h1 : Q y = ∑ x, π.val x * g x * (φ x ⬝ᵥ y) := by rw [← hquad, hCy, hdot]
      have h2 : 0 ≤ ∑ x, π.val x * (g x - φ x ⬝ᵥ y) ^ 2 :=
        sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _)
      have h3 : ∑ x, π.val x * (g x - φ x ⬝ᵥ y) ^ 2 =
          ∑ x, π.val x * g x ^ 2 - 2 * ∑ x, π.val x * g x * (φ x ⬝ᵥ y) + Q y := by
        simp only [Q, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      linarith
    -- the transition matrix does not increase the weighted norm
    have hJ : ∀ x, (∑ z, P.prob x z * (φ z ⬝ᵥ v)) ^ 2 ≤ ∑ z, P.prob x z * (φ z ⬝ᵥ v) ^ 2 :=
      fun x => by
        have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := univ) (w := P.prob x)
          (p := fun z => φ z ⬝ᵥ v) (fun y _ => P.nonneg x y) (P.row_sum x)
          (fun y _ => Set.mem_univ _)
        simpa only [smul_eq_mul] using h
    have hQg : ∑ x, π.val x * g x ^ 2 ≤ γ ^ 2 * Q v := by
      calc ∑ x, π.val x * g x ^ 2
          = γ ^ 2 * ∑ x, π.val x * (∑ z, P.prob x z * (φ z ⬝ᵥ v)) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun x _ => by simp only [g]; ring
        _ ≤ γ ^ 2 * ∑ x, π.val x * ∑ z, P.prob x z * (φ z ⬝ᵥ v) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hJ x) (π.nonneg x)) (sq_nonneg γ)
        _ = γ ^ 2 * Q v := by
            congr 1
            simp only [Q, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun z _ => ?_
            rw [← hπ' z, sum_mul]
            exact sum_congr rfl fun x _ => by ring
    -- the cross term, by the Cauchy–Schwarz inequality
    set X := ∑ x, π.val x * ((φ x ⬝ᵥ v) * (φ x ⬝ᵥ y))
    have hCS : X ^ 2 ≤ Q v * Q y := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun x => Real.sqrt (π.val x) * (φ x ⬝ᵥ v)) (fun x => Real.sqrt (π.val x) * (φ x ⬝ᵥ y))
      have e1 : ∀ x, Real.sqrt (π.val x) * (φ x ⬝ᵥ v) * (Real.sqrt (π.val x) * (φ x ⬝ᵥ y)) =
          π.val x * ((φ x ⬝ᵥ v) * (φ x ⬝ᵥ y)) := fun x => by
        have := Real.mul_self_sqrt (π.nonneg x)
        calc _ = (Real.sqrt (π.val x) * Real.sqrt (π.val x)) * ((φ x ⬝ᵥ v) * (φ x ⬝ᵥ y)) := by
              ring
          _ = _ := by rw [this]
      have e2 : ∀ x (u : ℝ), (Real.sqrt (π.val x) * u) ^ 2 = π.val x * u ^ 2 := fun x u => by
        rw [mul_pow, Real.sq_sqrt (π.nonneg x)]
      simp only [e1, e2] at h
      exact h
    have hQw : Q (M1 *ᵥ v) = (1 - s) ^ 2 * Q v + 2 * s * ((1 - s) * X) + s ^ 2 * Q y := by
      rw [hw]
      simp only [Q, X, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    have hQyv : Q y ≤ γ ^ 2 * Q v := hQy.trans hQg
    have hX : |X| ≤ γ * Q v := by
      have h1 : X ^ 2 ≤ (γ * Q v) ^ 2 := by
        nlinarith [hCS, mul_le_mul_of_nonneg_left hQyv (hQ0 v)]
      have h2 := sq_le_sq.1 h1
      rwa [abs_of_nonneg (mul_nonneg hγ0 (hQ0 v))] at h2
    have h1 : (1 - s) * X ≤ |1 - s| * (γ * Q v) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg _))
    calc Q (M1 *ᵥ v) = (1 - s) ^ 2 * Q v + 2 * s * ((1 - s) * X) + s ^ 2 * Q y := hQw
      _ ≤ |1 - s| ^ 2 * Q v + 2 * s * (|1 - s| * (γ * Q v)) + s ^ 2 * (γ ^ 2 * Q v) := by
          rw [sq_abs]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity)))
            (mul_le_mul_of_nonneg_left hQyv (sq_nonneg s))
      _ = ρ2 * Q v := by simp only [ρ2, ρ]; ring
  -- hence `M1 ^ n → 0`
  have hQpow : ∀ n v, Q (M1 ^ n *ᵥ v) ≤ ρ2 ^ n * Q v := fun n v => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      calc Q (M1 *ᵥ (M1 ^ n *ᵥ v)) ≤ ρ2 * Q (M1 ^ n *ᵥ v) := hcontr _
        _ ≤ ρ2 * (ρ2 ^ n * Q v) := mul_le_mul_of_nonneg_left ih hρ2_0
        _ = ρ2 ^ (n + 1) * Q v := by ring
  have hQtend : ∀ {u : ℕ → Fin d → ℝ}, Tendsto (fun n => Q (u n)) atTop (𝓝 0) →
      Tendsto u atTop (𝓝 0) := fun {u} hu => by
    have hfeat : ∀ x, Tendsto (fun n => φ x ⬝ᵥ u n) atTop (𝓝 0) := fun x => by
      have hsq : Tendsto (fun n => (φ x ⬝ᵥ u n) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
          (by simpa using hu.div_const (π.val x))
        rw [le_div_iff₀ (hπpos x), mul_comm]
        exact single_le_sum (f := fun x => π.val x * (φ x ⬝ᵥ u n) ^ 2)
          (fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _)) (mem_univ x)
      have habs : Tendsto (fun n => |φ x ⬝ᵥ u n|) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp hsq
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
      exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using habs)
    have hCu : Tendsto (fun n => Cm *ᵥ u n) atTop (𝓝 0) := by
      simp only [hCm]
      have := tendsto_finsetSum (univ : Finset (Fin (N + 1))) fun x _ =>
        ((tendsto_const_nhds (x := π.val x)).mul (hfeat x)).smul_const (φ x)
      simpa using this
    have h := tendsto_mulVec (tendsto_const_nhds (x := Cm⁻¹)) hCu
    simp only [mulVec_mulVec, nonsing_inv_mul _ hCunit, one_mulVec, mulVec_zero] at h
    exact h
  have hM1pow : Tendsto (fun n => M1 ^ n) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have hgeo : Tendsto (fun n => ρ2 ^ n * Q (Pi.single j 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ2_0 hρ2_1).mul_const (Q (Pi.single j 1))
      rwa [zero_mul] at this
    have hv := hQtend (u := fun n => M1 ^ n *ᵥ Pi.single j 1) (squeeze_zero (fun n => hQ0 _)
      (fun n => hQpow n _) hgeo)
    have hvi := tendsto_pi_nhds.1 hv i
    simp only [mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hvi
    simpa using hvi
  -- `Am` is invertible
  have hAdet : Am.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have hfix : M1 *ᵥ v = v := by
      simp only [M1, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
        smul_zero, sub_zero]
    have hpow : ∀ n, M1 ^ n *ᵥ v = v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hfix, ih]
    have h := tendsto_mulVec hM1pow (tendsto_const_nhds (x := v))
    simp only [hpow, zero_mulVec] at h
    exact hv0 (tendsto_nhds_unique tendsto_const_nhds h)
  have hAunit : IsUnit Am.det := isUnit_iff_ne_zero.2 hAdet
  set θs := Am⁻¹ *ᵥ bv
  -- the projected Bellman equation is `Am θ = bv`
  have hbell : ∀ θ, ∑ x, π.val x • ((∑ y, P.prob x y * (r x y + γ * (φ y ⬝ᵥ θ)) -
      φ x ⬝ᵥ θ) • φ x) = bv - Am *ᵥ θ := fun θ => by
    rw [hAm, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e : ∑ y, P.prob x y * (r x y + γ * (φ y ⬝ᵥ θ)) =
        ∑ y, P.prob x y * r x y + γ * ∑ y, P.prob x y * (φ y ⬝ᵥ θ) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    rw [e, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hθs : ∀ θ, Am *ᵥ θ = bv ↔ θ = θs := fun θ => by
    constructor
    · intro h
      calc θ = Am⁻¹ *ᵥ (Am *ᵥ θ) := by rw [mulVec_mulVec, nonsing_inv_mul _ hAunit, one_mulVec]
        _ = θs := by rw [h]
    · rintro rfl
      change Am *ᵥ (Am⁻¹ *ᵥ bv) = bv
      rw [mulVec_mulVec, mul_nonsing_inv _ hAunit, one_mulVec]
  refine ⟨θs, (fun θ => by rw [hbell, sub_eq_zero, eq_comm, hθs]), ?_⟩
  -- the event
  have hpair : ∀ᵐ ω ∂μ, ∀ x y, Tendsto (fun n : ℕ => (∑ k ∈ range n,
      (if X k ω = x then (1 : ℝ) else 0) * ((if X (k + 1) ω = y then 1 else 0) - P.prob x y)) / n)
      atTop (𝓝 0) :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_tendsto_transition_innovation hX x y
  filter_upwards [hX.occupation_strong_law hirr π hπ, hpair] with ω hev hpr
  obtain ⟨-, hocc⟩ := hev
  -- averages of functions of consecutive states
  have hpl : ∀ h : Fin (N + 1) → Fin (N + 1) → ℝ, Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, h (X k ω) (X (k + 1) ω)) / n) atTop
      (𝓝 (∑ x, π.val x * ∑ y, P.prob x y * h x y)) := fun h => by
    set g : Fin (N + 1) → ℝ := fun x => ∑ y, P.prob x y * h x y
    set E : Fin (N + 1) → Fin (N + 1) → ℕ → ℝ := fun x y k =>
      (if X k ω = x then (1 : ℝ) else 0) * ((if X (k + 1) ω = y then 1 else 0) - P.prob x y)
    have hsplit : ∀ k, h (X k ω) (X (k + 1) ω) = g (X k ω) + ∑ x, ∑ y, h x y * E x y k :=
      fun k => by
      rw [sum_eq_single (X k ω) (fun x _ hx => by simp [E, Ne.symm hx]) (by simp)]
      have e1 : ∑ y, h (X k ω) y * ((if X (k + 1) ω = y then (1 : ℝ) else 0) -
          P.prob (X k ω) y) = h (X k ω) (X (k + 1) ω) - g (X k ω) := by
        simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
          ite_true, g]
        congr 1
        exact sum_congr rfl fun y _ => mul_comm _ _
      simp only [E, ite_true, one_mul]
      rw [e1]
      ring
    have h1 := hocc g
    have h2 : Tendsto (fun n : ℕ => ∑ x, ∑ y, h x y * ((∑ k ∈ range n, E x y k) / n)) atTop
        (𝓝 0) := by
      have := tendsto_finsetSum (univ : Finset (Fin (N + 1))) fun x _ =>
        tendsto_finsetSum (univ : Finset (Fin (N + 1))) fun y _ =>
          (tendsto_const_nhds (x := h x y)).mul (hpr x y)
      simp only [mul_zero, sum_const_zero] at this
      exact this
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    have hB : ∑ k ∈ range n, ∑ x, ∑ y, h x y * E x y k =
        ∑ x, ∑ y, h x y * ∑ k ∈ range n, E x y k := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    rw [sum_congr rfl fun k _ => hsplit k, sum_add_distrib, add_div, hB,
      Finset.sum_div univ (fun x => ∑ y, h x y * ∑ k ∈ range n, E x y k)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div univ (fun y => h x y * ∑ k ∈ range n, E x y k)]
    exact sum_congr rfl fun y _ => (mul_div_assoc _ _ _).symm
  -- the empirical matrices and vector converge
  have hCk : Tendsto (fun k => C k ω) atTop (𝓝 Cm) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := hocc fun x => φ x i * φ x j
    have e : ∑ y, π.val y * (φ y i * φ y j) = Cm i j := by
      simp [Cm, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
    rw [e] at h
    refine h.congr fun k => ?_
    rw [hC]
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hAk : Tendsto (fun k => A k ω) atTop (𝓝 Am) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := hpl fun x y => φ x i * (φ x j - γ * φ y j)
    have e : ∑ x, π.val x * ∑ y, P.prob x y * (φ x i * (φ x j - γ * φ y j)) = Am i j := by
      simp only [Am, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Pi.sub_apply, Pi.smul_apply, Pφ, Finset.sum_apply]
      refine sum_congr rfl fun x _ => ?_
      have e : ∑ y, P.prob x y * (φ x i * (φ x j - γ * φ y j)) =
          φ x i * φ x j * ∑ y, P.prob x y - φ x i * γ * ∑ y, P.prob x y * φ y j := by
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [e, P.row_sum x]
      ring
    rw [e] at h
    refine h.congr fun k => ?_
    rw [hA]
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul,
      Pi.sub_apply, Pi.smul_apply]
    rw [inv_mul_eq_div]
  have hbk : Tendsto (fun k => b k ω) atTop (𝓝 bv) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := hpl fun x y => r x y * φ x i
    have e : ∑ x, π.val x * ∑ y, P.prob x y * (r x y * φ x i) = bv i := by
      simp only [bv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul, mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [e] at h
    refine h.congr fun k => ?_
    rw [hb]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  -- inverses converge
  have hCinv : Tendsto (fun k => (C k ω)⁻¹) atTop (𝓝 Cm⁻¹) :=
    (continuousAt_matrix_inv Cm
      (NormedRing.inverse_continuousAt (Units.mk0 Cm.det hCdet))).tendsto.comp hCk
  have hAinv : Tendsto (fun k => (A k ω)⁻¹) atTop (𝓝 Am⁻¹) :=
    (continuousAt_matrix_inv Am
      (NormedRing.inverse_continuousAt (Units.mk0 Am.det hAdet))).tendsto.comp hAk
  have hCev : ∀ᶠ k in atTop, (C k ω).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto Cm).comp hCk).eventually_ne hCdet
  have hAev : ∀ᶠ k in atTop, (A k ω).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto Am).comp hAk).eventually_ne hAdet
  refine ⟨hCev.and hAev, tendsto_mulVec hAinv hbk, fun θ hθ => ?_⟩
  -- LSPE: a linear iteration with converging coefficients
  have hMk : Tendsto (fun k => 1 - s • ((C k ω)⁻¹ * A k ω)) atTop (𝓝 M1) :=
    tendsto_const_nhds.sub ((hCinv.mul hAk).const_smul s)
  have hck : Tendsto (fun k => s • ((C k ω)⁻¹ *ᵥ b k ω)) atTop (𝓝 (s • (Cm⁻¹ *ᵥ bv))) :=
    (tendsto_mulVec hCinv hbk).const_smul s
  have hrec : ∀ᶠ k in atTop, θ (k + 1) =
      (1 - s • ((C k ω)⁻¹ * A k ω)) *ᵥ θ k + s • ((C k ω)⁻¹ *ᵥ b k ω) := by
    filter_upwards [hCev] with k hk
    rw [hθ k hk, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub]
    module
  obtain ⟨θs', hiff, hlim⟩ := tendsto_of_tendsto_mulVec_add hM1pow hMk hck hrec
  have hfixθ : θs = M1 *ᵥ θs + s • (Cm⁻¹ *ᵥ bv) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, (hθs θs).2 rfl]
    module
  rwa [(hiff θs).1 hfixθ]

end LeastSquares

end Cslib.MachineLearning.StochasticApproximation.LeastSquaresPolicyEvaluation
