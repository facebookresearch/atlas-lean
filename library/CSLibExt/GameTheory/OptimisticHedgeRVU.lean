/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticFollowTheRegularizedLeader
public import MathlibExt.Analysis.Convex.MirrorDescentEntropy
public import MathlibExt.GameTheory.OptimisticHedgeFixedPoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.Convex.EntropyStrongConvexity
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases

/-!
# The RVU property of optimistic follow the regularized leader and optimistic Hedge

An online algorithm on the probability simplex has the RVU property ("regret bounded by variation
in utilities") with parameters `α > 0` and `0 < β ≤ γ` when its regret over `T` rounds is at most
`α + β ∑ ‖ℓ_t - ℓ_{t-1}‖²_∞ - γ ∑ ‖x_t - x_{t-1}‖₁²` against every loss sequence
(`HasRVUProperty`). Optimistic follow the regularized leader with step size `η > 0` and a
regularizer `R` that is `1`-strongly convex for a norm, and such that every continuous linear
perturbation of `R` attains its minimum on the set played (which is what makes the algorithm
defined against every loss sequence), satisfies this bound with `α = (R(u) - R(x₀)) / η`, `β = η`
and `γ = 1 / (4η)` for the norm and its dual norm. Optimistic Hedge is its entropy case on the
simplex, with `α = log n / η`; the condition `β ≤ γ` is `η ≤ 1/2`. A fixed step size does not
give vanishing regret: against alternating losses on two actions, optimistic Hedge's regret grows
linearly (`rvu_optimisticFTRL_optimisticHedge`).

The optimistic Hedge iterates are given by their update rule. The construction
`MathlibExt.GameTheory.OptimisticHedge.optimisticHedge` of the repeated game is a wanted
definition, which the proved libraries do not import.

## Main results

* `rvu_optimisticFTRL_optimisticHedge`: the five items.

## Implementation notes

* `Cslib.MachineLearning.OptimisticFollowTheRegularizedLeader.regret_le` proves the bound for
  optimistic follow the regularized leader.
* The optimistic Hedge iterates are the softmax of the negated, scaled cumulative losses plus the
  prediction (`run_closed`), which minimizes the entropy-regularized loss on the simplex
  (`Real.softmax_minimizes_entropyRegularizedCost`), so they form a run of optimistic follow the
  regularized leader with the entropy, which is `1`-strongly convex on the simplex for `‖·‖₁`
  (`MathlibExt.Analysis.Convex.EntropyStrongConvexity.strongConvexOn_entropy`). The dual norm of a
  linear loss on `ℓ₁` is at most the largest absolute value of its coordinates.
* Against the alternating losses, the iterates alternate between two explicit points, so the
  regret gains `p₁ + p₂ - 1` every two rounds.

## References

* V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning
  in Games*, NeurIPS 2015, arXiv:1507.00407v5, Definition 3 and Proposition 7.
* A. Rakhlin and K. Sridharan, *Optimization, Learning, and Games with Predictable Sequences*,
  NeurIPS 2013, arXiv:1311.1869.
-/

@[expose] public section

namespace Cslib.GameTheory.OptimisticHedgeRVU

open Finset Real
open MathlibExt.GameTheory.OptimisticHedge (expWeight)
open Cslib.MachineLearning.OptimisticFollowTheRegularizedLeader

/-- **Online learning algorithm on the simplex.** An online learning algorithm on the probability
simplex $\Delta_n$ gives, for every loss sequence $\ell : \mathbb{N} \to \mathbb{R}^n$, a mixed
strategy $x_t \in \Delta_n$ (`play ℓ t`) for every round $t$; the strategy of round $t$
depends only on the losses $\ell_0, \dots, \ell_{t-1}$ of the earlier rounds. Round $0$ gives
the initial strategy, and $\ell_0$ is the initial prediction, which the losses
$\ell_1, \ell_2, \dots$ of the rounds $1, 2, \dots$ follow.

Source: introduced here. -/
structure SimplexAlgorithm (n : ℕ) where
  /-- The mixed strategy of each round against a loss sequence. -/
  play : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ
  /-- Every strategy is nonnegative. -/
  nonneg : ∀ ℓ t i, 0 ≤ play ℓ t i
  /-- Every strategy sums to $1$. -/
  sum_eq_one : ∀ ℓ t, ∑ i, play ℓ t i = 1
  /-- The strategy of round $t$ depends only on the losses of the earlier rounds. -/
  causal : ∀ ℓ ℓ' t, (∀ s < t, ℓ s = ℓ' s) → play ℓ t = play ℓ' t

/-- **The RVU property.** An online learning algorithm $A$ on the simplex $\Delta_n$ has the RVU
property ("regret bounded by variation in utilities") with parameters $\alpha$, $\beta$ and
$\gamma$ when $\alpha > 0$, $0 < \beta \le \gamma$, and for every loss sequence $\ell$, every $T$
and every mixed strategy $u \in \Delta_n$, its regret against $u$ over the rounds $1, \dots, T$
satisfies $\sum_{t=1}^{T} \langle \ell_t, x_t - u \rangle \le \alpha + \beta V_T - \gamma M_T$,
where $x_t$ is `A.play ℓ t`, $V_T = \sum_{t=1}^{T} \lVert \ell_t - \ell_{t-1} \rVert_\infty^2$,
$M_T = \sum_{t=1}^{T} \lVert x_t - x_{t-1} \rVert_1^2$, $\lVert v \rVert_\infty = \max_i |v_i|$
and $\lVert v \rVert_1 = \sum_i |v_i|$.

Source: introduced here, for the RVU property of V. Syrgkanis, A. Agarwal, H. Luo and
R. E. Schapire, *Fast Convergence of Regularized Learning in Games*, NeurIPS 2015,
arXiv:1507.00407v5, Definition 3, which is stated there for vanishing-regret algorithms, utilities
and a pair of dual norms. -/
def HasRVUProperty {n : ℕ} (A : SimplexAlgorithm n) (α β γ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ β ≤ γ ∧
    ∀ (ℓ : ℕ → Fin n → ℝ) (T : ℕ) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i = 1 →
      ∑ t ∈ range T, ∑ i, ℓ (t + 1) i * (A.play ℓ (t + 1) i - u i) ≤
        α + β * ∑ t ∈ range T, (⨆ i, |ℓ (t + 1) i - ℓ t i|) ^ 2 -
          γ * ∑ t ∈ range T, (∑ i, |A.play ℓ (t + 1) i - A.play ℓ t i|) ^ 2

/-! ### Optimistic Hedge as optimistic follow the regularized leader -/

section Hedge

open MathlibExt.Analysis.Convex.MirrorDescentEntropy
open MathlibExt.Analysis.Convex.EntropyStrongConvexity

variable {n : ℕ}

private theorem expWeight_pos {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (g : Fin n → ℝ) (i : Fin n) :
    0 < expWeight p g i := by
  have : Nonempty (Fin n) := ⟨i⟩
  exact div_pos (mul_pos (hp i) (exp_pos _))
    (sum_pos (fun l _ => mul_pos (hp l) (exp_pos _)) univ_nonempty)

private theorem sum_expWeight (hn : 0 < n) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (g : Fin n → ℝ) : ∑ i, expWeight p g i = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hZ : 0 < ∑ l, p l * exp (g l) :=
    sum_pos (fun l _ => mul_pos (hp l) (exp_pos _)) univ_nonempty
  simp only [expWeight, ← sum_div]
  exact div_self hZ.ne'

private theorem expWeight_expWeight {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (g h : Fin n → ℝ) :
    expWeight (expWeight p g) h = expWeight p (fun i => g i + h i) := by
  funext i
  have : Nonempty (Fin n) := ⟨i⟩
  have hZ : 0 < ∑ l, p l * exp (g l) :=
    sum_pos (fun l _ => mul_pos (hp l) (exp_pos _)) univ_nonempty
  have hZ' : 0 < ∑ l, p l * (exp (g l) * exp (h l)) :=
    sum_pos (fun l _ => mul_pos (hp l) (mul_pos (exp_pos _) (exp_pos _))) univ_nonempty
  have hden : ∑ l, p l * exp (g l) / (∑ k, p k * exp (g k)) * exp (h l) =
      (∑ l, p l * (exp (g l) * exp (h l))) / ∑ k, p k * exp (g k) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun l _ => by ring
  simp only [expWeight, exp_add]
  rw [hden]
  field_simp

private theorem expWeight_uniform (hn : 0 < n) (g : Fin n → ℝ) :
    expWeight (fun _ : Fin n => (1 : ℝ) / n) g = softmax g := by
  funext i
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [expWeight, softmax, ← mul_sum]
  field_simp

-- The optimistic Hedge iterates in closed form.
private theorem run_closed {η : ℝ} {ℓ x : ℕ → Fin n → ℝ} (hx0 : ∀ i, 0 < x 0 i)
    (hx1 : x 1 = expWeight (x 0) fun i => -η * ℓ 0 i)
    (hupd : ∀ t, 1 ≤ t → x (t + 1) = expWeight (x t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i))
    (t : ℕ) :
    x (t + 1) = expWeight (x 0) fun i => -η * (∑ s ∈ range t, ℓ (s + 1) i + ℓ t i) := by
  induction t with
  | zero => simpa using hx1
  | succ t ih =>
    rw [hupd (t + 1) (by omega), ih, expWeight_expWeight hx0]
    congr 1
    funext i
    simp only [Nat.add_sub_cancel, sum_range_succ]
    ring

private theorem linearForm_sub (a b : Fin n → ℝ) :
    linearForm a - linearForm b = linearForm (a - b) := by
  ext v
  simp [linearForm_apply, sub_mul, sum_sub_distrib]

private theorem norm_linearForm_le (c : Fin n → ℝ) : ‖linearForm c‖ ≤ ⨆ i, |c i| := by
  classical
  refine norm_le_of_abs_apply_single_le _ (Real.iSup_nonneg fun _ => abs_nonneg _) fun i => ?_
  have h : linearForm c (PiLp.single 1 i 1) = c i := by
    simp [linearForm_apply]
  rw [h]
  exact le_ciSup (Set.finite_range fun i => |c i|).bddAbove i

private theorem norm_toLp_sub (a b : Fin n → ℝ) :
    ‖(WithLp.toLp 1 a : L1 n) - WithLp.toLp 1 b‖ = ∑ i, |a i - b i| := by
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

-- The optimistic Hedge iterates form a run of optimistic follow the regularized leader.
private theorem hedge_run (hn : 0 < n) {η : ℝ} (hη : 0 < η) {ℓ x : ℕ → Fin n → ℝ}
    (hx0 : x 0 = fun _ => (1 : ℝ) / n) (hx1 : x 1 = expWeight (x 0) fun i => -η * ℓ 0 i)
    (hupd : ∀ t, 1 ≤ t → x (t + 1) = expWeight (x t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i)) :
    IsOptimisticFTRLRun (simplex n) entropy η (fun t => linearForm (ℓ t))
      (fun t => (WithLp.toLp 1 (x t) : L1 n)) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx0pos : ∀ i, 0 < x 0 i := fun i => by rw [hx0]; positivity
  -- the run in `ℓ₁`
  set ℓ' : ℕ → L1 n →L[ℝ] ℝ := fun t => linearForm (ℓ t)
  set x' : ℕ → L1 n := fun t => WithLp.toLp 1 (x t)
  set c : ℕ → Fin n → ℝ := fun t i => ∑ s ∈ range t, ℓ (s + 1) i + ℓ t i
  have hxc : ∀ t, x (t + 1) = softmax fun i => -η * c t i := fun t => by
    rw [run_closed hx0pos hx1 hupd t, hx0, expWeight_uniform hn]
  have hx'0 : x' 0 = uniform n := by
    simp only [x', hx0, uniform, one_div]
  have hmemx : ∀ t, x' (t + 1) ∈ simplex n := fun t => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [x', hxc t]
      exact (softmax_pos _ i).le
    · simp only [x', hxc t]
      exact sum_softmax _
  have hobj : ∀ t (y : L1 n), η * (∑ s ∈ range t, ℓ' (s + 1) y + ℓ' t y) + entropy y =
      η * entropyRegularizedCost (1 / η) (c t) (fun i => y i) := fun t y => by
    simp only [ℓ', c, linearForm_apply, entropyRegularizedCost, entropy, sum_add_distrib,
      mul_add, mul_sum]
    rw [sum_comm (s := range t)]
    have : ∀ i, η * (1 / η * (y i * log (y i))) = y i * log (y i) := fun i => by
      field_simp
    simp only [this]
    congr 1
    · congr 1
      · exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring
      · exact sum_congr rfl fun i _ => by ring
  change IsOptimisticFTRLRun (simplex n) entropy η ℓ' x'
  refine ⟨⟨hx'0 ▸ (uniform_mem_posSimplex hn |> posSimplex_subset_simplex),
    hx'0 ▸ isMinOn_entropy_uniform hn⟩, fun t => ⟨hmemx t, fun y hy => ?_⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change η * (∑ s ∈ range t, ℓ' (s + 1) (x' (t + 1)) + ℓ' t (x' (t + 1))) + entropy (x' (t + 1)) ≤
    η * (∑ s ∈ range t, ℓ' (s + 1) y + ℓ' t y) + entropy y
  rw [hobj, hobj]
  refine mul_le_mul_of_nonneg_left ?_ hη.le
  have hmin := (softmax_minimizes_entropyRegularizedCost (one_div_pos.2 hη) (c t)
    (fun i => y i) hy.1 hy.2).1
  have hs : (softmax fun i => -c t i / (1 / η)) = softmax fun i => -η * c t i := by
    congr 1
    funext i
    field_simp
  rw [hs] at hmin
  have hx : (fun i => x' (t + 1) i) = softmax fun i => -η * c t i := by
    funext i
    simp only [x', hxc t]
  rw [hx]
  exact hmin

-- The optimistic Hedge bound (item 2).
private theorem hedge_bound (hn : 0 < n) {η : ℝ} (hη : 0 < η) {ℓ x : ℕ → Fin n → ℝ}
    (hx0 : x 0 = fun _ => (1 : ℝ) / n) (hx1 : x 1 = expWeight (x 0) fun i => -η * ℓ 0 i)
    (hupd : ∀ t, 1 ≤ t → x (t + 1) = expWeight (x t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i))
    {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) (T : ℕ) :
    ∑ t ∈ range T, ∑ i, ℓ (t + 1) i * (x (t + 1) i - u i) ≤
      log n / η + η * ∑ t ∈ range T, (⨆ i, |ℓ (t + 1) i - ℓ t i|) ^ 2 -
        1 / (4 * η) * ∑ t ∈ range T, (∑ i, |x (t + 1) i - x t i|) ^ 2 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set ℓ' : ℕ → L1 n →L[ℝ] ℝ := fun t => linearForm (ℓ t)
  set x' : ℕ → L1 n := fun t => WithLp.toLp 1 (x t)
  have hx'0 : x' 0 = uniform n := by
    simp only [x', hx0, uniform, one_div]
  have hrun : IsOptimisticFTRLRun (simplex n) entropy η ℓ' x' := hedge_run hn hη hx0 hx1 hupd
  have hmin : ∀ c : L1 n →L[ℝ] ℝ, ∃ y ∈ simplex n,
      IsMinOn (fun z => c z + entropy z) (simplex n) y := fun c =>
    isCompact_simplex.exists_isMinOn ⟨uniform n, posSimplex_subset_simplex
      (uniform_mem_posSimplex hn)⟩ (c.continuous.add continuous_entropy).continuousOn
  have hu : (WithLp.toLp 1 u : L1 n) ∈ simplex n := ⟨fun i => hu0 i, hu1⟩
  have hmain := regret_le strongConvexOn_entropy hmin hη hrun hu T
  -- translating
  have hL : ∑ t ∈ range T, ℓ' (t + 1) (x' (t + 1) - WithLp.toLp 1 u) =
      ∑ t ∈ range T, ∑ i, ℓ (t + 1) i * (x (t + 1) i - u i) := by
    simp [ℓ', x', linearForm_apply]
  have hR : (entropy (WithLp.toLp 1 u) - entropy (x' 0)) / η ≤ log n / η := by
    rw [hx'0]
    exact div_le_div_of_nonneg_right (entropy_sub_entropy_uniform_le hn hu) hη.le
  have hV : η * ∑ t ∈ range T, ‖ℓ' (t + 1) - ℓ' t‖ ^ 2 ≤
      η * ∑ t ∈ range T, (⨆ i, |ℓ (t + 1) i - ℓ t i|) ^ 2 := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hη.le
    simp only [ℓ', linearForm_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_linearForm_le _) 2
  have hM : ∑ t ∈ range T, ‖x' (t + 1) - x' t‖ ^ 2 =
      ∑ t ∈ range T, (∑ i, |x (t + 1) i - x t i|) ^ 2 := by
    simp only [x', norm_toLp_sub]
  rw [hL, hM] at hmain
  linarith

-- An online algorithm following the optimistic Hedge update.
private noncomputable def ohPlay (n : ℕ) (η : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  if t = 0 then fun _ => (1 : ℝ) / n
  else expWeight (fun _ => (1 : ℝ) / n) fun i =>
    -η * (∑ s ∈ range (t - 1), ℓ (s + 1) i + ℓ (t - 1) i)

private theorem exists_optimisticHedge (hn : 0 < n) (η : ℝ) :
    ∃ A : SimplexAlgorithm n, (∀ ℓ, A.play ℓ 0 = fun _ => (1 : ℝ) / n) ∧
      (∀ ℓ, A.play ℓ 1 = expWeight (A.play ℓ 0) fun i => -η * ℓ 0 i) ∧
      ∀ ℓ t, 1 ≤ t →
        A.play ℓ (t + 1) = expWeight (A.play ℓ t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hu : ∀ i : Fin n, 0 < (fun _ : Fin n => (1 : ℝ) / n) i := fun i => by positivity
  refine ⟨⟨ohPlay n η, fun ℓ t i => ?_, fun ℓ t => ?_, fun ℓ ℓ' t h => ?_⟩, fun ℓ => ?_,
    fun ℓ => ?_, fun ℓ t ht => ?_⟩
  · unfold ohPlay
    split_ifs
    · positivity
    · exact (expWeight_pos hu _ i).le
  · unfold ohPlay
    split_ifs
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · exact sum_expWeight hn hu _
  · unfold ohPlay
    split_ifs with ht
    · rfl
    · have h1 : ℓ (t - 1) = ℓ' (t - 1) := h _ (by omega)
      have h2 : ∀ s ∈ range (t - 1), ℓ (s + 1) = ℓ' (s + 1) := fun s hs =>
        h _ (by simp at hs; omega)
      have hfun : (fun i => -η * (∑ s ∈ range (t - 1), ℓ (s + 1) i + ℓ (t - 1) i)) =
          fun i => -η * (∑ s ∈ range (t - 1), ℓ' (s + 1) i + ℓ' (t - 1) i) := by
        funext i
        rw [h1, sum_congr rfl fun s hs => by rw [h2 s hs]]
      rw [hfun]
  · simp [ohPlay]
  · simp [ohPlay]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [ohPlay, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
    rw [expWeight_expWeight hu]
    congr 1
    funext i
    simp only [sum_range_succ]
    ring

/-! ### The alternating losses -/

private noncomputable def alt (t : ℕ) : Fin 2 → ℝ :=
  if t = 0 then 0 else if t % 2 = 1 then ![1, 0] else ![0, 1]

private theorem alt_zero : alt 0 = 0 := by simp [alt]

private theorem alt_one : alt 1 = ![1, 0] := by simp [alt]

private theorem alt_odd (k : ℕ) : alt (2 * k + 1) = ![1, 0] := by
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  simp [alt, h2]

private theorem alt_even (k : ℕ) : alt (2 * k + 2) = ![0, 1] := by
  have h2 : (2 * k + 2) % 2 = 0 := by omega
  simp [alt, h2]

private theorem expWeight_two_eq {p g : Fin 2 → ℝ} {E0 E1 v0 v1 : ℝ} (hE0 : exp (g 0) = E0)
    (hE1 : exp (g 1) = E1) (h0 : p 0 * E0 / (p 0 * E0 + p 1 * E1) = v0)
    (h1 : p 1 * E1 / (p 0 * E0 + p 1 * E1) = v1) :
    expWeight p g = ![v0, v1] := by
  funext i
  fin_cases i
  · simpa [expWeight, Fin.sum_univ_two, hE0, hE1] using h0
  · simpa [expWeight, Fin.sum_univ_two, hE0, hE1] using h1

-- The iterates against the alternating losses.
private theorem alt_run {η : ℝ} {x : ℕ → Fin 2 → ℝ} (hx0 : x 0 = fun _ => (1 : ℝ) / 2)
    (hx1 : x 1 = expWeight (x 0) fun i => -η * alt 0 i)
    (hupd : ∀ t, 1 ≤ t →
      x (t + 1) = expWeight (x t) fun i => -η * (2 * alt t i - alt (t - 1) i)) :
    x 1 = (fun _ => (1 : ℝ) / 2) ∧
      ∀ k, x (2 * k + 2) = ![exp (-η) ^ 2 / (1 + exp (-η) ^ 2), 1 / (1 + exp (-η) ^ 2)] ∧
        x (2 * k + 3) = ![1 / (1 + exp (-η)), exp (-η) / (1 + exp (-η))] := by
  have e1 : exp η = (exp (-η))⁻¹ := by rw [exp_neg, inv_inv]
  have e2 : exp (-(η * 2)) = exp (-η) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  set a := exp (-η)
  have ha : 0 < a := exp_pos _
  have hx1' : x 1 = fun _ => (1 : ℝ) / 2 := by
    rw [hx1, alt_zero, hx0]
    exact MathlibExt.GameTheory.OptimisticHedge.expWeight_const
      (by norm_num [Fin.sum_univ_two]) (c := 0) fun i => by simp
  refine ⟨hx1', ?_⟩
  -- from `x (2k + 2)` to `x (2k + 3)`
  have stepA : ∀ k, x (2 * k + 2) = ![a ^ 2 / (1 + a ^ 2), 1 / (1 + a ^ 2)] →
      x (2 * k + 3) = ![1 / (1 + a), a / (1 + a)] := fun k hk => by
    rw [hupd (2 * k + 2) (by omega), show 2 * k + 2 - 1 = 2 * k + 1 by omega, alt_even, alt_odd,
      hk]
    refine expWeight_two_eq (E0 := a⁻¹) (E1 := a ^ 2) (by simp [e1]) (by simp [e2]) ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp
  -- from `x (2k + 3)` to `x (2k + 4)`
  have stepB : ∀ k, x (2 * k + 3) = ![1 / (1 + a), a / (1 + a)] →
      x (2 * (k + 1) + 2) = ![a ^ 2 / (1 + a ^ 2), 1 / (1 + a ^ 2)] := fun k hk => by
    have h3 : alt (2 * k + 3) = ![1, 0] := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, alt_odd]
    rw [show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by omega, hupd (2 * k + 3) (by omega),
      show 2 * k + 3 - 1 = 2 * k + 2 by omega, h3, alt_even, hk]
    refine expWeight_two_eq (E0 := a ^ 2) (E1 := a⁻¹) (by simp [e2]) (by simp [e1]) ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp <;> ring
  have h2 : x 2 = ![a ^ 2 / (1 + a ^ 2), 1 / (1 + a ^ 2)] := by
    rw [hupd 1 le_rfl, show (1 : ℕ) - 1 = 0 by rfl, alt_one, alt_zero, hx1']
    refine expWeight_two_eq (E0 := a ^ 2) (E1 := 1) (by simp [e2]) (by simp) ?_ ?_ <;>
      field_simp <;> ring
  intro k
  induction k with
  | zero => exact ⟨h2, stepA 0 h2⟩
  | succ k ih =>
    have h := stepB k ih.2
    exact ⟨h, stepA (k + 1) h⟩

-- The regret against the alternating losses grows linearly.
private theorem alt_regret {η : ℝ} (hη : 0 < η) {x : ℕ → Fin 2 → ℝ}
    (hx0 : x 0 = fun _ => (1 : ℝ) / 2) (hx1 : x 1 = expWeight (x 0) fun i => -η * alt 0 i)
    (hupd : ∀ t, 1 ≤ t →
      x (t + 1) = expWeight (x t) fun i => -η * (2 * alt t i - alt (t - 1) i))
    (b : Fin 2) (T : ℕ) :
    ((1 + exp (-η))⁻¹ + (1 + exp (-(2 * η)))⁻¹ - 1) / 2 * T - 1 ≤
      ∑ t ∈ range T, ∑ i, alt (t + 1) i * x (t + 1) i - ∑ t ∈ range T, alt (t + 1) b := by
  obtain ⟨hx1', hrun⟩ := alt_run hx0 hx1 hupd
  have e2 : exp (-(2 * η)) = exp (-η) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  rw [e2]
  set a := exp (-η)
  have ha : 0 < a := exp_pos _
  have ha1 : a < 1 := exp_lt_one_iff.2 (by linarith)
  set p₁ := (1 + a)⁻¹
  set p₂ := (1 + a ^ 2)⁻¹
  have hp₁ : 1 / 2 < p₁ ∧ p₁ < 1 := ⟨by rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith,
    inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hp₂ : 1 / 2 < p₂ ∧ p₂ < 1 := ⟨by rw [lt_inv_comm₀ (by norm_num) (by positivity)]; nlinarith,
    inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  set c := (p₁ + p₂ - 1) / 2
  -- the losses of each round
  set r : ℕ → ℝ := fun t => ∑ i, alt t i * x t i
  have r1 : r 1 = 1 / 2 := by
    simp only [r, hx1', alt_one, Fin.sum_univ_two]
    norm_num
  have r2 : ∀ k, r (2 * k + 2) = p₂ := fun k => by
    simp only [r, (hrun k).1, alt_even, Fin.sum_univ_two]
    simp [p₂]
  have r3 : ∀ k, r (2 * k + 3) = p₁ := fun k => by
    simp only [r]
    rw [(hrun k).2, show 2 * k + 3 = 2 * (k + 1) + 1 by omega, alt_odd, Fin.sum_univ_two]
    simp [p₁]
  have hb1 : ∀ k, alt (2 * k + 1) b + alt (2 * k + 2) b = 1 := fun k => by
    rw [alt_odd, alt_even]
    fin_cases b <;> simp
  have hb2 : ∀ k, alt (2 * k + 2) b + alt (2 * k + 3) b = 1 := fun k => by
    rw [alt_even, show 2 * k + 3 = 2 * (k + 1) + 1 by omega, alt_odd]
    fin_cases b <;> simp
  have hb0 : 0 ≤ alt 1 b ∧ alt 1 b ≤ 1 := by
    rw [alt_one]
    fin_cases b <;> simp
  have hc2 : 2 * c = p₁ + p₂ - 1 := by simp only [c]; ring
  set S : ℕ → ℝ := fun T => ∑ t ∈ range T, (r (t + 1) - alt (t + 1) b)
  have hS : ∀ T, ∑ t ∈ range T, ∑ i, alt (t + 1) i * x (t + 1) i -
      ∑ t ∈ range T, alt (t + 1) b = S T := fun T => by
    simp only [S, r, sum_sub_distrib]
  have key : ∀ k : ℕ, c * (2 * k + 1 : ℕ) - 1 ≤ S (2 * k + 1) ∧
      c * (2 * k + 2 : ℕ) - 1 ≤ S (2 * k + 2) := by
    intro k
    induction k with
    | zero =>
      have s1 : S 1 = 1 / 2 - alt 1 b := by simp [S, r1]
      have r2z : r 2 = p₂ := by simpa using r2 0
      have s2 : S 2 = 1 / 2 - alt 1 b + (p₂ - alt 2 b) := by
        simp only [S, sum_range_succ, sum_range_zero, zero_add]
        norm_num
        rw [r1, r2z]
      have hb : alt 1 b + alt 2 b = 1 := by simpa using hb1 0
      refine ⟨?_, ?_⟩
      · rw [s1]
        push_cast
        linarith [hb0.2]
      · rw [s2]
        push_cast
        linarith
    | succ k ih =>
      have s1 : S (2 * (k + 1) + 1) = S (2 * k + 1) + (p₂ - alt (2 * k + 2) b) +
          (p₁ - alt (2 * k + 3) b) := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
        simp only [S]
        rw [sum_range_succ, sum_range_succ]
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, show 2 * k + 2 + 1 = 2 * k + 3 by ring, r2,
          r3]
      have s2 : S (2 * (k + 1) + 2) = S (2 * k + 2) + (p₁ - alt (2 * k + 3) b) +
          (p₂ - alt (2 * (k + 1) + 2) b) := by
        rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring]
        simp only [S]
        rw [sum_range_succ, sum_range_succ]
        rw [show 2 * k + 2 + 1 = 2 * k + 3 by ring, show 2 * k + 3 + 1 = 2 * (k + 1) + 2 by ring,
          r3, r2]
      have hb' : alt (2 * k + 3) b + alt (2 * (k + 1) + 2) b = 1 := by
        have := hb1 (k + 1)
        rwa [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at this
      refine ⟨?_, ?_⟩
      · rw [s1]
        push_cast at ih ⊢
        linarith [ih.1, hb2 k]
      · rw [s2]
        push_cast at ih ⊢
        linarith [ih.2, hb']
  rw [hS]
  rcases Nat.even_or_odd T with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases m with _ | m
    · subst hm
      simp [S]
    · have := (key m).2
      rw [show T = 2 * m + 2 by omega]
      push_cast at this ⊢
      exact this
  · have := (key m).1
    rw [hm]
    push_cast at this ⊢
    exact this

end Hedge

/-! ### The theorem -/

universe u

open MathlibExt.Analysis.Convex.MirrorDescentEntropy in
/-- **Regret bounded by variation in utilities for optimistic algorithms.**
1. **Optimistic follow the regularized leader.** Let $K$ be a set in a real normed space, $R$ a
   regularizer that is 1-strongly convex on $K$ and such that $c + R$ attains its minimum on $K$
   for every continuous linear $c$, $\eta > 0$, $\ell_t$ continuous linear losses, and $x$ a run of
   optimistic follow the regularized leader with the previous loss as its prediction
   (`IsOptimisticFTRLRun`; $x_0$ minimizes $R$ on $K$). Then for every $u \in K$ and every $T$,
   $\sum_{t=1}^{T} \ell_t(x_t - u) \le (R(u) - R(x_0)) / \eta + \eta V_T - S_T / (4\eta)$, where
   $V_T = \sum_{t=1}^{T} \lVert \ell_t - \ell_{t-1} \rVert^2$ and
   $S_T = \sum_{t=1}^{T} \lVert x_t - x_{t-1} \rVert^2$, the norm of a loss being its operator
   norm (the dual norm); and if $R \le M$ on $K$, the same holds with $M - R(x_0)$ in place of
   $R(u) - R(x_0)$.
2. **Optimistic Hedge.** Let $n \ge 1$, $\eta > 0$, let $\ell_t \in \mathbb{R}^n$ be the loss of
   round $t \ge 1$ and $\ell_0$ the initial prediction, and let $x_0$ be the uniform strategy,
   $x_1(i) \propto x_0(i) \exp(-\eta \ell_0(i))$ and
   $x_{t+1}(i) \propto x_t(i) \exp(-\eta (2 \ell_t(i) - \ell_{t-1}(i)))$ for $t \ge 1$
   (`expWeight`). Then $x$, in $\mathbb{R}^n$ with the $\ell_1$ norm, is a run of optimistic
   follow the regularized leader on the simplex with the entropy $\sum_i x_i \log x_i$ as
   regularizer and the linear losses $y \mapsto \langle \ell_t, y \rangle$, and for every mixed
   strategy $u$ and every $T$,
   $\sum_{t=1}^{T} \langle \ell_t, x_t - u \rangle \le \log n / \eta + \eta V_T - S_T / (4\eta)$,
   where $V_T = \sum_{t=1}^{T} \lVert \ell_t - \ell_{t-1} \rVert_\infty^2$ and
   $S_T = \sum_{t=1}^{T} \lVert x_t - x_{t-1} \rVert_1^2$.
3. For $\eta > 0$, $\eta \le 1 / (4\eta)$ if and only if $\eta \le 1/2$.
4. For $n \ge 2$ and $0 < \eta \le 1/2$, there is an online learning algorithm on the simplex
   (`SimplexAlgorithm`) that starts from the uniform strategy and follows the update of item 2
   against every loss sequence, and every such algorithm has the RVU property with
   $\alpha = \log n / \eta$, $\beta = \eta$ and $\gamma = 1 / (4\eta)$ (`HasRVUProperty`).
5. **A fixed step size does not give vanishing regret.** For $\eta > 0$, two actions and the
   losses $\ell_0 = 0$, $\ell_t = (1, 0)$ for odd $t$ and $\ell_t = (0, 1)$ for even $t \ge 2$,
   every run of the update of item 2 from the uniform strategy has regret against each action $b$
   at least $c T - 1$ after $T$ rounds, where
   $c = \bigl(1 / (1 + e^{-\eta}) + 1 / (1 + e^{-2\eta}) - 1\bigr) / 2 > 0$.

Source: V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized
Learning in Games*, NeurIPS 2015, arXiv:1507.00407v5: Definition 3 (the RVU property, there for
vanishing-regret algorithms and a pair of dual norms), Proposition 7 with its proof in Appendix C
(item 1 on the simplex, with $\alpha = (\sup R - \inf R) / \eta$; the comparator's gap
$R(u) - R(x_0)$ appears in the proof of Theorem 19) and Section 5 (optimistic Hedge as optimistic
follow the regularized leader with the entropy). Item 1 on a set of a normed space under the
hypothesis that every linear perturbation of $R$ attains its minimum, item 2's constant $\log n$,
item 3, the condition $n \ge 2$ of item 4 and item 5 are derived here. -/
theorem rvu_optimisticFTRL_optimisticHedge :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) (R : E → ℝ) (η : ℝ)
        (ℓ : ℕ → E →L[ℝ] ℝ) (x : ℕ → E), StrongConvexOn K 1 R →
        (∀ c : E →L[ℝ] ℝ, ∃ y ∈ K, IsMinOn (fun z => c z + R z) K y) → 0 < η →
        IsOptimisticFTRLRun K R η ℓ x →
      (∀ u ∈ K, ∀ T : ℕ, ∑ t ∈ range T, ℓ (t + 1) (x (t + 1) - u) ≤
        (R u - R (x 0)) / η + η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2 -
          1 / (4 * η) * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2) ∧
      ∀ M : ℝ, (∀ y ∈ K, R y ≤ M) → ∀ u ∈ K, ∀ T : ℕ,
        ∑ t ∈ range T, ℓ (t + 1) (x (t + 1) - u) ≤
          (M - R (x 0)) / η + η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2 -
            1 / (4 * η) * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2) ∧
    (∀ (n : ℕ), 0 < n → ∀ η : ℝ, 0 < η → ∀ ℓ x : ℕ → Fin n → ℝ,
      x 0 = (fun _ => (1 : ℝ) / n) → x 1 = expWeight (x 0) (fun i => -η * ℓ 0 i) →
      (∀ t, 1 ≤ t → x (t + 1) = expWeight (x t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i)) →
      IsOptimisticFTRLRun (simplex n) entropy η (fun t => linearForm (ℓ t))
          (fun t => (WithLp.toLp 1 (x t) : L1 n)) ∧
      ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = 1 → ∀ T : ℕ,
        ∑ t ∈ range T, ∑ i, ℓ (t + 1) i * (x (t + 1) i - u i) ≤
          log n / η + η * ∑ t ∈ range T, (⨆ i, |ℓ (t + 1) i - ℓ t i|) ^ 2 -
            1 / (4 * η) * ∑ t ∈ range T, (∑ i, |x (t + 1) i - x t i|) ^ 2) ∧
    (∀ η : ℝ, 0 < η → (η ≤ 1 / (4 * η) ↔ η ≤ 1 / 2)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (∃ A : SimplexAlgorithm n, (∀ ℓ, A.play ℓ 0 = fun _ => (1 : ℝ) / n) ∧
        (∀ ℓ, A.play ℓ 1 = expWeight (A.play ℓ 0) fun i => -η * ℓ 0 i) ∧
        ∀ ℓ t, 1 ≤ t →
          A.play ℓ (t + 1) = expWeight (A.play ℓ t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i)) ∧
      ∀ A : SimplexAlgorithm n, (∀ ℓ, A.play ℓ 0 = fun _ => (1 : ℝ) / n) →
        (∀ ℓ, A.play ℓ 1 = expWeight (A.play ℓ 0) fun i => -η * ℓ 0 i) →
        (∀ ℓ t, 1 ≤ t →
          A.play ℓ (t + 1) = expWeight (A.play ℓ t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i)) →
        HasRVUProperty A (log n / η) η (1 / (4 * η))) ∧
    (∀ η : ℝ, 0 < η →
      let ℓ : ℕ → Fin 2 → ℝ := fun t => if t = 0 then 0 else if t % 2 = 1 then ![1, 0] else ![0, 1]
      let c : ℝ := ((1 + exp (-η))⁻¹ + (1 + exp (-(2 * η)))⁻¹ - 1) / 2
      0 < c ∧ ∀ x : ℕ → Fin 2 → ℝ, x 0 = (fun _ => (1 : ℝ) / 2) →
        x 1 = expWeight (x 0) (fun i => -η * ℓ 0 i) →
        (∀ t, 1 ≤ t → x (t + 1) = expWeight (x t) fun i => -η * (2 * ℓ t i - ℓ (t - 1) i)) →
        ∀ (b : Fin 2) (T : ℕ), c * T - 1 ≤
          ∑ t ∈ range T, ∑ i, ℓ (t + 1) i * x (t + 1) i - ∑ t ∈ range T, ℓ (t + 1) b) := by
  have hiii : ∀ η : ℝ, 0 < η → (η ≤ 1 / (4 * η) ↔ η ≤ 1 / 2) := fun η hη => by
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun E _ _ K R η ℓ x hR hmin hη hx => ⟨fun u hu T => regret_le hR hmin hη hx hu T,
    fun M hM u hu T => ?_⟩, fun n hn η hη ℓ x hx0 hx1 hupd =>
      ⟨hedge_run hn hη hx0 hx1 hupd, fun u hu0 hu1 T => hedge_bound hn hη hx0 hx1 hupd hu0 hu1 T⟩,
    hiii, fun n hn η hη hη2 => ?_, fun η hη => ?_⟩
  · have h := regret_le hR hmin hη hx hu T
    have : (R u - R (x 0)) / η ≤ (M - R (x 0)) / η :=
      div_le_div_of_nonneg_right (by linarith [hM u hu]) hη.le
    linarith
  · refine ⟨exists_optimisticHedge (by omega) η, fun A hA0 hA1 hA => ⟨?_, hη, (hiii η hη).2 hη2,
      fun ℓ T u hu0 hu1 => hedge_bound (by omega) hη (hA0 ℓ) (hA1 ℓ) (hA ℓ) hu0 hu1 T⟩⟩
    exact div_pos (log_pos (by exact_mod_cast hn)) hη
  · intro ℓ c
    have hℓ : ℓ = alt := rfl
    refine ⟨?_, fun x hx0 hx1 hupd b T => ?_⟩
    · have e2 : exp (-(2 * η)) = exp (-η) ^ 2 := by rw [sq, ← exp_add]; ring_nf
      set a := exp (-η)
      have ha : 0 < a := exp_pos _
      have ha1 : a < 1 := exp_lt_one_iff.2 (by linarith)
      have h1 : 1 / 2 < (1 + a)⁻¹ := by rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith
      have h2 : 1 / 2 < (1 + a ^ 2)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (by positivity)]; nlinarith
      simp only [c, e2]
      linarith
    · rw [hℓ] at hx1 hupd ⊢
      exact alt_regret hη hx0 hx1 hupd b T

end Cslib.GameTheory.OptimisticHedgeRVU
