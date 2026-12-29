/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
public import CSLibExt.MachineLearning.Bandit.Exp3Regret
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm

/-!
# How fine a grid online learning with Lipschitz losses needs

A parameter in a set $X$ with a pseudometric (a threshold, a temperature, a mixing weight) is chosen
in each of $T$ rounds, and the losses $\ell_t : X \to \mathbb{R}$ are $L$-Lipschitz with $L \ge 0$
and fixed in advance. The learner runs exponential weights on a finite grid $s_0, \dots, s_{N-1}$
such that every point of $X$ is within $\varepsilon$ of the grid. How fine must the grid be, and
what does a fine grid cost when all losses are seen, and when only the loss of the point played is
seen? In the bounds below, the grid enters through the term $L \varepsilon T$, and its size $N$
through $\sqrt{T \log N / 2}$ when all losses are seen and through $\sqrt{2 T N \log N}$ when only
the loss of the point played is seen.

* `gridLoss`: the mean loss of Hedge with rate $\eta$ from equal weights on the grid, when all
  losses of a round are seen at every grid point.
* `gridBanditLoss`: the mean loss of Exp3 with rate $\eta$ on the grid, when only the loss of the
  point played is seen.
* `cubePoint`: the $m^d$ centres $((2 j_k + 1)/(2m))_k$, $0 \le j_k < m$, of a regular grid of
  $[0, 1]^d$.
* `gridLoss_fin_one`: with one grid point, Hedge plays it.
* `grid_regret_le`: if $L \ge 0$, every point is within $\varepsilon$ of the grid, the losses lie in
  $[0, 1]$ at the grid points and all losses of a round are seen, then for every $x \in X$ the mean
  loss of Hedge exceeds $\sum_t \ell_t(x)$ by at most $\log N / \eta + \eta T / 8 + L \varepsilon T$
  for every $\eta > 0$, and by at most $\sqrt{T \log N / 2} + L \varepsilon T$ at
  $\eta = \sqrt{8 \log N / T}$.
* `cube_regret_le`: on $[0, 1]^d$ with the sup norm, for losses in $[0, 1]$ that are
  $L$-Lipschitz on the cube and all seen in each round, $L \ge 0$ and $m \ge 1$ centres per axis,
  the mean loss of Hedge at $\eta = \sqrt{8 d \log m / T}$ exceeds the loss of every point of the
  cube by at most $\sqrt{d T \log m / 2} + L T / (2m)$, so by at most
  $\sqrt{d T \log m / 2} + 1$ when $L T \le 2m$.
* `grid_bandit_regret_le`: under the hypotheses of `grid_regret_le` with $N \ge 1$, the mean loss
  of Exp3 at $\eta = \sqrt{2 \log N / (T N)}$ exceeds $\sum_t \ell_t(x)$ by at most
  $\sqrt{2 T N \log N} + L \varepsilon T$.
* `interval_bandit_regret_le`: on $[0, 1]$, for losses in $[0, 1]$ that are $L$-Lipschitz on
  $[0, 1]$, $L \ge 0$ and $m \ge 1$ centres, Exp3 exceeds the loss of every point of $[0, 1]$ by at
  most $\sqrt{2 T m \log m} + L T / (2m)$; for $m = \max(1, \lceil (L^2 T)^{1/3} \rceil)$, by at
  most $(L T^2)^{1/3} (2 \sqrt{\log(2 (L^2 T)^{1/3})} + 1/2)$.

**Reading.** When all losses of a round are seen, for losses in $[0, 1]$ that are $L$-Lipschitz on
$[0, 1]^d$, a grid of $m \ge \max(1, L T / 2)$ centres per axis gives the bound $\sqrt{d T \log m /
2} + 1$: a finer grid enters the bound only through $\log m$. On $[0, 1]$ with $L = 1$ and $T = 8$,
the centres $1/8, 3/8, 5/8, 7/8$ give the bound $2 \sqrt{\log 4} + 1$. When only the loss of the
point played is seen, the bound $\sqrt{2 T N \log N} + L \varepsilon T$ grows like
$\sqrt{N \log N}$ with the size $N$ of the grid; on $[0, 1]$ with $L = 1$ and $T = 8$, the two
centres $1/4, 3/4$ give the bound $8 \sqrt{\log 4} + 2$.

The bounds are not claimed to be the best possible.

## References

* O.-A. Maillard and R. Munos, *Online learning in adversarial Lipschitz environments*, Machine
  Learning and Knowledge Discovery in Databases (ECML PKDD 2010), Lecture Notes in Computer Science,
  Springer (2010).
* R. Kleinberg, *Nearly tight bounds for the continuum-armed bandit problem*, Advances in Neural
  Information Processing Systems 17 (NIPS 2004).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press
  (2006).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Theorem 11.2.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.LipschitzGrid

variable {X : Type*} {N T : ℕ}

/-- **Mean loss of Hedge on a grid.** Let $X$ be a set, $s_0, \dots, s_{N-1} \in X$ grid points,
$\eta$ a real rate and $\ell_0, \dots, \ell_{T-1} : X \to \mathbb{R}$ losses. For $N \ge 1$, Hedge
with rate $\eta$ from equal weights draws in round $t$ an index $i$ with probability $p_t(i) =
e^{-\eta \sum_{u < t} \ell_u(s_i)} / \sum_j e^{-\eta \sum_{u < t} \ell_u(s_j)}$ and plays the grid
point $s_i$, and its mean loss is

$$\sum_{t < T} \sum_{i < N} p_t(i)\, \ell_t(s_i).$$

All losses $\ell_t(s_i)$ of round $t$ are seen at every grid point. For $N = 0$ the sum is $0$.

Source: introduced here as notation. -/
noncomputable def gridLoss (η : ℝ) (s : Fin N → X) (ℓ : Fin T → X → ℝ) : ℝ :=
  Hedge.algLoss η (List.ofFn fun t i => ℓ t (s i)) (fun _ => 1)

/-- **Mean loss of Exp3 on a grid.** Let $X$ be a set, $N \ge 1$, $s_0, \dots, s_{N-1} \in X$ grid
points, $\eta$ a real rate and $\ell_0, \dots, \ell_{T-1} : X \to \mathbb{R}$ losses fixed in
advance. Exp3 with rate $\eta$ plays in round $t$, after the indices $a_0, \dots, a_{t-1}$ of the
points played, the index $j$ with probability $P_t(j) = e^{-\eta \hat S_t(j)} / \sum_l e^{-\eta \hat
S_t(l)}$, where $\hat S_t(j)$ is the sum, over the rounds $u < t$ with $a_u = j$, of $\ell_u(s_j) /
P_u(j)$: it sees only the loss of the point played. The mean loss is the mean of $\sum_{t < T}
\ell_t(s_{a_t})$ under the law of $(a_0, \dots, a_{T-1})$.

Source: introduced here as notation. -/
noncomputable def gridBanditLoss [NeZero N] (η : ℝ) (s : Fin N → X) (ℓ : Fin T → X → ℝ) : ℝ :=
  (Bandit.Adversarial.actionLaw (Bandit.Adversarial.exp3Hedge η)
    (fun t i => 1 - ℓ t (s i))).expect fun a => ∑ t, ℓ t (s (a t))

/-- **Centres of a regular grid of the cube.** For $d, m \in \mathbb{N}$, the $m^d$ points of $[0,
1]^d$ whose coordinates are $(2 j_k + 1) / (2m)$, $k < d$, with $j_k \in \{0, \dots, m - 1\}$: the
centres of the $m^d$ cubes of side $1/m$. They are indexed by $\{0, \dots, m^d - 1\}$ through the
base-$m$ digits $(j_0, \dots, j_{d-1})$.

Source: introduced here as notation. -/
noncomputable def cubePoint (d m : ℕ) (i : Fin (m ^ d)) : Fin d → ℝ :=
  fun k => (2 * (finFunctionFinEquiv.symm i k : ℝ) + 1) / (2 * m)

/-! ### Hedge on a grid against a grid point -/

open Hedge in
-- The total loss of a grid point is the total loss of its expert.
private theorem expertLoss_ofFn (s : Fin N → X) (ℓ : Fin T → X → ℝ) (i : Fin N) :
    expertLoss i (List.ofFn fun t j => ℓ t (s j)) = ∑ t, ℓ t (s i) := by
  simp [expertLoss, List.map_ofFn, List.sum_ofFn]

open Hedge in
private theorem bounded_ofFn (s : Fin N → X) (ℓ : Fin T → X → ℝ)
    (hℓ : ∀ t i, ℓ t (s i) ∈ Set.Icc (0 : ℝ) 1) : Bounded (List.ofFn fun t j => ℓ t (s j)) := by
  intro v hv i
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hv
  exact hℓ t i

open Hedge in
-- With one expert, Hedge plays it.
private theorem algLoss_fin_one (η : ℝ) :
    ∀ (ls : List (Fin 1 → ℝ)) (w : Fin 1 → ℝ), (∀ i, 0 < w i) →
      algLoss η ls w = expertLoss 0 ls
  | [], _, _ => by simp [algLoss, expertLoss]
  | v :: ls, w, hw => by
    rw [algLoss, algLoss_fin_one η ls _ (update_pos hw v)]
    have h0 := (hw 0).ne'
    simp only [roundLoss, total, Fin.sum_univ_one, expertLoss, List.map_cons, List.sum_cons]
    field_simp

/-- **With one grid point, Hedge plays it.** Let $X$ be a set, $s_0 \in X$ a single grid point,
$\eta$ a real rate and $\ell_0, \dots, \ell_{T-1} : X \to \mathbb{R}$ losses. Then the mean loss of
Hedge with rate $\eta$ from equal weights on the grid $\{s_0\}$ is $\sum_{t < T} \ell_t(s_0)$.

Source: derived here, with its proof. -/
theorem gridLoss_fin_one (η : ℝ) (s : Fin 1 → X) (ℓ : Fin T → X → ℝ) :
    gridLoss η s ℓ = ∑ t, ℓ t (s 0) := by
  rw [gridLoss, algLoss_fin_one _ _ _ fun _ => one_pos, expertLoss_ofFn]

-- Hedge on the grid with a rate `η > 0`, against a grid point.
private theorem gridLoss_le_grid (s : Fin N → X) (ℓ : Fin T → X → ℝ)
    (hℓ : ∀ t i, ℓ t (s i) ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) (i : Fin N) :
    gridLoss η s ℓ - ∑ t, ℓ t (s i) ≤ Real.log N / η + η * T / 8 := by
  have h := Hedge.regret_le_hoeffding hη _ (bounded_ofFn s ℓ hℓ) i
  rwa [expertLoss_ofFn, List.length_ofFn] at h

-- Hedge on the grid with the tuned rate, against a grid point.
private theorem gridLoss_tuned_le_grid (s : Fin N → X) (ℓ : Fin T → X → ℝ)
    (hℓ : ∀ t i, ℓ t (s i) ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) :
    gridLoss (√(8 * Real.log N / T)) s ℓ - ∑ t, ℓ t (s i) ≤ √(T * Real.log N / 2) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [gridLoss, Hedge.algLoss]
  rcases Nat.lt_or_ge 1 N with hN | hN
  · have h := Hedge.regret_le_sqrt_half _ (bounded_ofFn s ℓ hℓ) (by simpa using hT) hN i
    rwa [expertLoss_ofFn, List.length_ofFn] at h
  · obtain rfl : N = 1 :=
      le_antisymm hN (Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i.elim0)
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [gridLoss_fin_one, sub_self]
    exact Real.sqrt_nonneg _

-- A grid point within `ε` of `x` loses at most `L ε T` more than `x`.
private theorem sum_grid_le {Y : Type*} [PseudoMetricSpace Y] (ℓ : Fin T → Y → ℝ) {L ε : ℝ}
    (hL : 0 ≤ L) {x y : Y} (hxy : dist x y ≤ ε) (hlip : ∀ t, |ℓ t x - ℓ t y| ≤ L * dist x y) :
    ∑ t, ℓ t y ≤ ∑ t, ℓ t x + L * ε * T := by
  have : ∀ t, ℓ t y ≤ ℓ t x + L * ε := fun t => by
    have h1 := (abs_le.1 (hlip t)).1
    nlinarith [mul_le_mul_of_nonneg_left hxy hL]
  have hsum : ∑ t : Fin T, (ℓ t x + L * ε) = ∑ t, ℓ t x + L * ε * T := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact (sum_le_sum fun t _ => this t).trans hsum.le

/-! ### Exp3 on a grid against a grid point -/

-- Exp3 on the grid, against a grid point, through the regret of `exp3Hedge`.
private theorem gridBanditLoss_le_regret [NeZero N] (s : Fin N → X) (ℓ : Fin T → X → ℝ)
    (η : ℝ) (i : Fin N) :
    gridBanditLoss η s ℓ - ∑ t, ℓ t (s i) ≤
      Bandit.Adversarial.regret (Bandit.Adversarial.exp3Hedge η) (fun t j => 1 - ℓ t (s j)) := by
  rw [Bandit.Adversarial.regret_eq_expect_sub_inf']
  simp only [sub_sub_cancel]
  exact sub_le_sub_left (Finset.inf'_le (fun j => ∑ t, ℓ t (s j)) (mem_univ i)) _

private theorem gridBanditLoss_tuned_le_grid [NeZero N] (s : Fin N → X) (ℓ : Fin T → X → ℝ)
    (hℓ : ∀ t i, ℓ t (s i) ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) :
    gridBanditLoss (√(2 * Real.log N / (T * N))) s ℓ - ∑ t, ℓ t (s i) ≤
      √(2 * T * N * Real.log N) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [gridBanditLoss, PMF.expect_const]
  rcases Nat.lt_or_ge 1 N with hN | hN
  · refine (gridBanditLoss_le_regret s ℓ _ i).trans ?_
    have h := (Bandit.Adversarial.regret_exp3Hedge_le (k := N) hN hT (fun t j => 1 - ℓ t (s j))
      fun t j => ⟨by linarith [(hℓ t j).2], by linarith [(hℓ t j).1]⟩).2
    convert h using 3
  · obtain rfl : N = 1 := le_antisymm hN (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    have hc : ∀ a : Fin T → Fin 1, ∑ t, ℓ t (s (a t)) = ∑ t, ℓ t (s i) := fun a =>
      sum_congr rfl fun t _ => by rw [Subsingleton.elim (a t) i]
    simp only [gridBanditLoss, hc, PMF.expect_const, sub_self]
    exact Real.sqrt_nonneg _

/-! ### Centres of a regular grid -/

-- Every point of `[0, 1]` is within `1 / (2 m)` of a centre `(2 j + 1) / (2 m)`, `j < m`.
private theorem exists_centre {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin m, |y - (2 * (j : ℝ) + 1) / (2 * m)| ≤ 1 / (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set u := (m : ℝ) * y with hu
  have hu0 : 0 ≤ u := mul_nonneg hm0.le hy.1
  have hum : u ≤ m := by nlinarith [hy.2]
  -- A cell `[j, j + 1]` of the scaled point.
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin m, (j : ℝ) ≤ u ∧ u ≤ j + 1 := by
    by_cases hfl : ⌊u⌋₊ < m
    · exact ⟨⟨⌊u⌋₊, hfl⟩, Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
    · push Not at hfl
      have h3 : (m : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hfl
      have h4 := Nat.floor_le hu0
      refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
      · simp only [Nat.cast_sub hm, Nat.cast_one]
        linarith
      · simp only [Nat.cast_sub hm, Nat.cast_one]
        linarith
  refine ⟨j, ?_⟩
  have key : y - (2 * (j : ℝ) + 1) / (2 * m) = (2 * u - 2 * j - 1) / (2 * m) := by
    rw [hu]
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

-- The centres lie in `[0, 1]`.
private theorem centre_mem {m : ℕ} (j : Fin m) :
    (2 * (j : ℝ) + 1) / (2 * m) ∈ Set.Icc (0 : ℝ) 1 := by
  have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hm0 : (0 : ℝ) < m := by linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

-- The points of the cube grid lie in the cube.
private theorem cubePoint_mem (d m : ℕ) (i : Fin (m ^ d)) :
    cubePoint d m i ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun k => (centre_mem (finFunctionFinEquiv.symm i k)).1,
    fun k => (centre_mem (finFunctionFinEquiv.symm i k)).2⟩

-- Every point of the cube is within `1 / (2 m)` of a point of the cube grid, in the sup norm.
private theorem exists_cubePoint {d m : ℕ} (hm : 1 ≤ m) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : ∃ i, dist x (cubePoint d m i) ≤ 1 / (2 * m) := by
  have hc : ∀ k, ∃ j : Fin m, |x k - (2 * (j : ℝ) + 1) / (2 * m)| ≤ 1 / (2 * m) :=
    fun k => exists_centre hm ⟨hx.1 k, hx.2 k⟩
  choose J hJ using hc
  refine ⟨finFunctionFinEquiv J, ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro k
  rw [Real.dist_eq, cubePoint, Equiv.symm_apply_apply]
  exact hJ k

-- The cube of a cube root.
private theorem rpow_third_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

-- The explicit choice of the number of centres, for the bandit bound on `[0, 1]`.
private theorem explicit_bound {L : ℝ} (hL : 0 ≤ L) (T m : ℕ)
    (hm : m = max 1 ⌈(L ^ 2 * T) ^ (1 / 3 : ℝ)⌉₊) :
    √(2 * T * m * Real.log m) + L * T / (2 * m) ≤
      (L * T ^ 2) ^ (1 / 3 : ℝ) * (2 * √(Real.log (2 * (L ^ 2 * T) ^ (1 / 3 : ℝ))) + 1 / 2) := by
  set c := (L ^ 2 * T) ^ (1 / 3 : ℝ) with hc
  set B := (L * T ^ 2) ^ (1 / 3 : ℝ) with hB
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hc3 : c ^ 3 = L ^ 2 * T := rpow_third_pow (by positivity)
  have hB3 : B ^ 3 = L * T ^ 2 := rpow_third_pow (by positivity)
  have hBc : B * c = L * T := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hB3, hc3]
    ring
  have hBB : B ^ 2 = T * c := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hc3, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hB3]
    ring
  have hsq : 0 ≤ √(Real.log (2 * c)) := Real.sqrt_nonneg _
  rcases le_or_gt c 1 with hc1 | hc1
  · -- One centre.
    have hm1 : m = 1 := by
      rw [hm]
      have : ⌈c⌉₊ ≤ 1 := Nat.ceil_le.2 (by exact_mod_cast hc1)
      omega
    subst hm1
    simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, zero_add, mul_one]
    have hLT : L * T ≤ B := by
      refine (pow_le_pow_iff_left₀ (by positivity) hB0 (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
      rw [← hBc, mul_pow]
      have : c ^ 3 ≤ 1 := pow_le_one₀ hc0 hc1
      nlinarith [pow_nonneg hB0 3]
    nlinarith
  · -- The centres number `⌈c⌉`.
    have hceil : 1 ≤ ⌈c⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h
      rw [Nat.ceil_eq_zero] at h
      linarith)
    have hm' : m = ⌈c⌉₊ := by rw [hm]; exact max_eq_right hceil
    have hmc : c ≤ m := by rw [hm']; exact Nat.le_ceil c
    have hm2c : (m : ℝ) ≤ 2 * c := by
      rw [hm']
      have := Nat.ceil_lt_add_one hc0
      linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have hlog : Real.log m ≤ Real.log (2 * c) := Real.log_le_log hm0 hm2c
    have h1 : √(2 * T * m * Real.log m) ≤ 2 * B * √(Real.log (2 * c)) := by
      have hle : 2 * T * m * Real.log m ≤ (2 * B) ^ 2 * Real.log (2 * c) := by
        have : (2 * B) ^ 2 * Real.log (2 * c) = 2 * T * (2 * c) * Real.log (2 * c) := by
          rw [mul_pow, hBB]
          ring
        rw [this]
        have hTm : 2 * (T : ℝ) * m ≤ 2 * T * (2 * c) := by nlinarith
        calc 2 * T * m * Real.log m ≤ 2 * T * (2 * c) * Real.log m :=
              mul_le_mul_of_nonneg_right hTm hlogm
          _ ≤ 2 * T * (2 * c) * Real.log (2 * c) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
      calc √(2 * T * m * Real.log m) ≤ √((2 * B) ^ 2 * Real.log (2 * c)) := Real.sqrt_le_sqrt hle
        _ = 2 * B * √(Real.log (2 * c)) := by
            rw [Real.sqrt_mul' _ (by linarith), Real.sqrt_sq (by positivity)]
    have h2 : L * T / (2 * m) ≤ B / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), ← hBc]
      nlinarith
    nlinarith

/-- **If $L \ge 0$, every point is within $\varepsilon$ of a finite grid, the losses are
$L$-Lipschitz, fixed in advance and in $[0, 1]$ at the grid points, and all losses of a round are
seen at every grid point, then Hedge on the grid from equal weights has mean loss at most
$\log N / \eta + \eta T / 8 + L \varepsilon T$ above the loss of every point for every $\eta > 0$,
and at most $\sqrt{T \log N / 2} + L \varepsilon T$ above it at $\eta = \sqrt{8 \log N / T}$.** Let
$X$ be a set with a pseudometric $d$, $s_0, \dots, s_{N-1} \in X$ grid points and
$\varepsilon \in \mathbb{R}$ such that every $x \in X$ satisfies $d(x, s_i) \le \varepsilon$ for
some $i$, and let $L \ge 0$. Let $\ell_0, \dots, \ell_{T-1} : X \to \mathbb{R}$ be losses fixed in
advance with $\ell_t(s_i) \in [0, 1]$ for all $t$ and $i$ and
$|\ell_t(x) - \ell_t(y)| \le L\, d(x, y)$ for all $t$, $x$ and $y$. Let $G_\eta$ be the mean loss of
Hedge with rate $\eta$ from equal weights on the grid, which sees in each round the losses of all
grid points. Then for every $x \in X$:

1. $G_\eta - \sum_{t < T} \ell_t(x) \le \log N / \eta + \eta T / 8 + L \varepsilon T$ for every
   $\eta > 0$;
2. $G_\eta - \sum_{t < T} \ell_t(x) \le \sqrt{T \log N / 2} + L \varepsilon T$ for
   $\eta = \sqrt{8 \log N / T}$.

The rate of item 2 is $0$ when $T = 0$ or $N = 1$, since $x / 0 = 0$ and $\log 1 = 0$; with $N = 1$
Hedge plays the single grid point.

Source: against the grid points, the two items are the Hoeffding bound for Hedge and its tuned form:
N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press (2006).
The setting, online learning with adversarial Lipschitz losses on a metric space, is in substance
that of O.-A. Maillard and R. Munos, *Online learning in adversarial Lipschitz environments*,
Machine Learning and Knowledge Discovery in Databases (ECML PKDD 2010), Lecture Notes in Computer
Science, Springer (2010). Derived here: the two bounds against every point of $X$, with the term
$L \varepsilon T$, with their proofs. -/
theorem grid_regret_le [PseudoMetricSpace X] (s : Fin N → X) {ε L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ x, ∃ i, dist x (s i) ≤ ε) (ℓ : Fin T → X → ℝ)
    (hℓ : ∀ t i, ℓ t (s i) ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, |ℓ t x - ℓ t y| ≤ L * dist x y) (x : X) :
    (∀ η : ℝ, 0 < η →
      gridLoss η s ℓ - ∑ t, ℓ t x ≤ Real.log N / η + η * T / 8 + L * ε * T) ∧
    gridLoss (√(8 * Real.log N / T)) s ℓ - ∑ t, ℓ t x ≤ √(T * Real.log N / 2) + L * ε * T := by
  obtain ⟨i, hi⟩ := hs x
  have hcmp := sum_grid_le ℓ hL hi fun t => hlip t x (s i)
  refine ⟨fun η hη => ?_, ?_⟩
  · have := gridLoss_le_grid s ℓ hℓ hη i
    linarith
  · have := gridLoss_tuned_le_grid s ℓ hℓ i
    linarith

/-- **On the cube $[0, 1]^d$ with the sup norm, for $L \ge 0$, $m \ge 1$ centres per axis and losses
in $[0, 1]$ that are $L$-Lipschitz on the cube and fixed in advance, all seen in each round, Hedge
from equal weights on the centres with $\eta = \sqrt{8 d \log m / T}$ has mean loss at most
$\sqrt{d T \log m / 2} + L T / (2m)$ above the loss of every point of the cube, and at most
$\sqrt{d T \log m / 2} + 1$ above it when $L T \le 2m$.** Let $d \in \mathbb{N}$, $m \ge 1$,
$L \ge 0$, and let $\ell_0, \dots, \ell_{T-1} : \mathbb{R}^d \to \mathbb{R}$ be losses fixed in
advance with $\ell_t(x) \in [0, 1]$ and $|\ell_t(x) - \ell_t(y)| \le L \max_k |x_k - y_k|$ for all
$t$ and all $x, y \in [0, 1]^d$. Let $G$ be the mean loss of Hedge with rate
$\eta = \sqrt{8 d \log m / T}$ from equal weights, which sees in each round the losses of all grid
points, on the $m^d$ centres $((2 j_k + 1) / (2m))_k$, $0 \le j_k < m$. Then for every
$x \in [0, 1]^d$:

1. $G - \sum_{t < T} \ell_t(x) \le \sqrt{d T \log m / 2} + L T / (2m)$;
2. if $L T \le 2m$, then $G - \sum_{t < T} \ell_t(x) \le \sqrt{d T \log m / 2} + 1$.

For instance $m = \max(1, \lceil L T / 2 \rceil)$ satisfies $L T \le 2m$. With the convention
$x / 0 = 0$, the rate is $0$ when $T = 0$.

Source: the tuned Hoeffding bound for Hedge: N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning,
and Games*, Cambridge University Press (2006). A regret of order $\sqrt{d T}$ up to logarithmic
factors for Lipschitz losses on a $d$-dimensional set, there by exponential weights over the whole
set, is in substance in O.-A. Maillard and R. Munos, *Online learning in adversarial Lipschitz
environments*, Machine Learning and Knowledge Discovery in Databases (ECML PKDD 2010), Lecture Notes
in Computer Science, Springer (2010). Derived here: the covering of the cube by these centres within
$1/(2m)$ and the two bounds for Hedge on these centres, with their proofs. -/
theorem cube_regret_le {d m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    (ℓ : Fin T → (Fin d → ℝ) → ℝ)
    (hℓ : ∀ t x, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → ℓ t x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → y ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      |ℓ t x - ℓ t y| ≤ L * dist x y)
    (x : Fin d → ℝ) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    gridLoss (√(8 * d * Real.log m / T)) (cubePoint d m) ℓ - ∑ t, ℓ t x ≤
        √(d * T * Real.log m / 2) + L * T / (2 * m) ∧
      (L * T ≤ 2 * m → gridLoss (√(8 * d * Real.log m / T)) (cubePoint d m) ℓ - ∑ t, ℓ t x ≤
        √(d * T * Real.log m / 2) + 1) := by
  obtain ⟨i, hi⟩ := exists_cubePoint hm hx
  have hcmp := sum_grid_le ℓ hL hi fun t => hlip t x _ hx (cubePoint_mem d m i)
  have hN : ((m ^ d : ℕ) : ℝ) = (m : ℝ) ^ d := by push_cast; rfl
  have hlog : Real.log ((m ^ d : ℕ) : ℝ) = d * Real.log m := by rw [hN, Real.log_pow]
  have h := gridLoss_tuned_le_grid (cubePoint d m) ℓ (fun t j => hℓ t _ (cubePoint_mem d m j)) i
  rw [hlog] at h
  have e1 : 8 * (d * Real.log m) = 8 * d * Real.log m := by ring
  have e2 : (T : ℝ) * (d * Real.log m) / 2 = d * T * Real.log m / 2 := by ring
  rw [e1, e2] at h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e3 : L * (1 / (2 * m)) * T = L * T / (2 * m) := by field_simp
  rw [e3] at hcmp
  have item1 : gridLoss (√(8 * d * Real.log m / T)) (cubePoint d m) ℓ - ∑ t, ℓ t x ≤
      √(d * T * Real.log m / 2) + L * T / (2 * m) := by linarith
  refine ⟨item1, fun hLT => item1.trans ?_⟩
  have : L * T / (2 * m) ≤ 1 := by rw [div_le_one (by positivity)]; exact hLT
  linarith

/-- **If $L \ge 0$, every point is within $\varepsilon$ of a grid of $N \ge 1$ points, and the
losses are $L$-Lipschitz, fixed in advance and in $[0, 1]$ at the grid points, then Exp3 on the grid
with $\eta = \sqrt{2 \log N / (T N)}$, which sees only the loss of the point played, has mean loss
at most $\sqrt{2 T N \log N} + L \varepsilon T$ above the loss of every point.** Let $X$ be a set
with a pseudometric $d$, $s_0, \dots, s_{N-1} \in X$ grid points and $\varepsilon \in \mathbb{R}$
such that every $x \in X$ satisfies $d(x, s_i) \le \varepsilon$ for some $i$, and let $L \ge 0$. Let
$\ell_0, \dots, \ell_{T-1} : X \to \mathbb{R}$ be losses fixed in advance with
$\ell_t(s_i) \in [0, 1]$ for all $t$ and $i$ and $|\ell_t(x) - \ell_t(y)| \le L\, d(x, y)$ for all
$t$, $x$ and $y$. Assume $N \ge 1$, and let $B$ be the mean loss of Exp3 with rate
$\eta = \sqrt{2 \log N / (T N)}$ on the grid. Then for every $x \in X$,

$$B - \sum_{t < T} \ell_t(x) \le \sqrt{2 T N \log N} + L \varepsilon T.$$

With the convention $x / 0 = 0$, the rate is $0$ when $T = 0$; the bound is $L \varepsilon T$ when
$N = 1$.

Source: against the grid points, the bound is that of Exp3 with this rate, for the losses
$1 - \ell_t(s_i)$ read as rewards: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press (2020), Theorem 11.2. Running a bandit algorithm on a grid for Lipschitz losses is
in substance the method of R. Kleinberg, *Nearly tight bounds for the continuum-armed bandit
problem*, Advances in Neural Information Processing Systems 17 (NIPS 2004). Derived here: the bound
against every point of $X$, with the term $L \varepsilon T$, with its proof. -/
theorem grid_bandit_regret_le [PseudoMetricSpace X] [NeZero N] (s : Fin N → X) {ε L : ℝ}
    (hL : 0 ≤ L) (hs : ∀ x, ∃ i, dist x (s i) ≤ ε) (ℓ : Fin T → X → ℝ)
    (hℓ : ∀ t i, ℓ t (s i) ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, |ℓ t x - ℓ t y| ≤ L * dist x y) (x : X) :
    gridBanditLoss (√(2 * Real.log N / (T * N))) s ℓ - ∑ t, ℓ t x ≤
      √(2 * T * N * Real.log N) + L * ε * T := by
  obtain ⟨i, hi⟩ := hs x
  have hcmp := sum_grid_le ℓ hL hi fun t => hlip t x (s i)
  have := gridBanditLoss_tuned_le_grid s ℓ hℓ i
  linarith

/-- **On $[0, 1]$, for $L \ge 0$, $m \ge 1$ centres and losses in $[0, 1]$ that are $L$-Lipschitz
on $[0, 1]$ and fixed in advance, Exp3 on the centres with $\eta = \sqrt{2 \log m / (T m)}$ has mean
loss at most $\sqrt{2 T m \log m} + L T / (2m)$ above the loss of every point of $[0, 1]$, and for
$m = \max(1, \lceil (L^2 T)^{1/3} \rceil)$ at most
$(L T^2)^{1/3} (2 \sqrt{\log(2 (L^2 T)^{1/3})} + 1/2)$.** Let $m \ge 1$, $L \ge 0$, and let
$\ell_0, \dots, \ell_{T-1} : \mathbb{R} \to \mathbb{R}$ be losses fixed in advance with
$\ell_t(x) \in [0, 1]$ and $|\ell_t(x) - \ell_t(y)| \le L |x - y|$ for all $t$ and all
$x, y \in [0, 1]$. Let $B$ be the mean loss of Exp3 with rate $\eta = \sqrt{2 \log m / (T m)}$ on
the centres $(2 j + 1) / (2m)$, $0 \le j < m$. Then for every $x \in [0, 1]$:

1. $B - \sum_{t < T} \ell_t(x) \le \sqrt{2 T m \log m} + L T / (2m)$;
2. if $m = \max(1, \lceil (L^2 T)^{1/3} \rceil)$, then
   $$B - \sum_{t < T} \ell_t(x) \le (L T^2)^{1/3}
   \Bigl(2 \sqrt{\log\bigl(2 (L^2 T)^{1/3}\bigr)} + \frac{1}{2}\Bigr).$$

In item 2, if $L^2 T < 1$, then $m = 1$; the logarithm $\log(2 (L^2 T)^{1/3})$ is negative for $0 <
(L^2 T)^{1/3} < 1/2$, where its square root is read as $0$, and it is $0$ by convention for $L^2 T =
0$. If $L^2 T \ge 1$, the bound of item 2 is $(L T^2)^{1/3} (2 \sqrt{\log 2 + \log(L^2 T) / 3} +
1/2)$. With the convention $x / 0 = 0$, the rate is $0$ when $T = 0$.

Source: Exp3 with this rate on the centres: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Cambridge University Press (2020), Theorem 11.2. Running a bandit algorithm on a regular grid of
$[0, 1]$ for Lipschitz losses, and, for losses chosen by an adversary, a regret of order $T^{2/3}$
up to a logarithmic factor with Exp3 on a grid of about $T^{1/3}$ points, are in substance the
method and a result of R. Kleinberg, *Nearly tight bounds for the continuum-armed bandit problem*,
Advances in Neural Information Processing Systems 17 (NIPS 2004). Derived here: item 1, and item 2
with this choice of $m$ and these constants, with their proofs. -/
theorem interval_bandit_regret_le {m : ℕ} [NeZero m] {L : ℝ} (hL : 0 ≤ L) (ℓ : Fin T → ℝ → ℝ)
    (hℓ : ∀ t x, x ∈ Set.Icc (0 : ℝ) 1 → ℓ t x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |ℓ t x - ℓ t y| ≤ L * |x - y|)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gridBanditLoss (√(2 * Real.log m / (T * m))) (fun j : Fin m => (2 * (j : ℝ) + 1) / (2 * m))
        ℓ - ∑ t, ℓ t x ≤ √(2 * T * m * Real.log m) + L * T / (2 * m) ∧
      (m = max 1 ⌈(L ^ 2 * T) ^ (1 / 3 : ℝ)⌉₊ →
        gridBanditLoss (√(2 * Real.log m / (T * m)))
          (fun j : Fin m => (2 * (j : ℝ) + 1) / (2 * m)) ℓ - ∑ t, ℓ t x ≤
        (L * T ^ 2) ^ (1 / 3 : ℝ) *
          (2 * √(Real.log (2 * (L ^ 2 * T) ^ (1 / 3 : ℝ))) + 1 / 2)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨j, hj⟩ := exists_centre hm hx
  have hcmp := sum_grid_le ℓ hL (ε := 1 / (2 * m)) (x := x) (y := (2 * (j : ℝ) + 1) / (2 * m))
    (by rwa [Real.dist_eq])
    fun t => by rw [Real.dist_eq]; exact hlip t x _ hx (centre_mem j)
  have h := gridBanditLoss_tuned_le_grid (fun j : Fin m => (2 * (j : ℝ) + 1) / (2 * m)) ℓ
    (fun t i => hℓ t _ (centre_mem i)) j
  have e : L * (1 / (2 * m)) * T = L * T / (2 * m) := by field_simp
  rw [e] at hcmp
  have item1 : gridBanditLoss (√(2 * Real.log m / (T * m)))
      (fun j : Fin m => (2 * (j : ℝ) + 1) / (2 * m)) ℓ - ∑ t, ℓ t x ≤
        √(2 * T * m * Real.log m) + L * T / (2 * m) := by linarith
  exact ⟨item1, fun hmc => item1.trans (explicit_bound hL T m hmc)⟩

end Cslib.MachineLearning.LipschitzGrid
