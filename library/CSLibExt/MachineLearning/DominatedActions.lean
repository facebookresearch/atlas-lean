/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Hedge
public import CSLibExt.MachineLearning.PolynomialWeights
public import MathlibExt.GameTheory.Regret
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Multiplicative updates and dominated actions

Hedge with rate `η > 0` puts total weight at most `1 / (1 - e^{-η ε})` on an action `j` whose loss
in every round exceeds by at least `ε > 0` the average loss under one fixed mixed strategy `y`.
The multiplicative weights (polynomial weights) algorithm with rate `η > 0` puts total weight at
most `1 / (η ε)` on `j` when one fixed action `k` with nonnegative losses has, in every round, a
loss at least `ε > 0` below that of `j`, and every factor `1 - η ℓ_s(i)` is positive. Both bounds
hold whatever the horizon. Low external regret alone gives no such guarantee: a deterministic play
of nonpositive external regret can play, half of the time, an action that another fixed action
beats by `ε` in every round.

## Main results

* `multiplicativeUpdates_dominatedWeight`: the two bounds and the low-regret play.

The bounds for each algorithm, `Hedge.sum_play_le_of_dominated` and
`PolynomialWeights.sum_polynomialWeights_le_of_dominated`, the low-regret play
`exists_lowRegret_play_dominated` and the lemmas behind them are private, with comments.

## Implementation notes

* Hedge is `Cslib.MachineLearning.Hedge`, with losses given as a list of rounds and run from unit
  weights; its play in round `t` is the weights after the first `t` rounds divided by their total.
  Polynomial weights is `Cslib.MachineLearning.PolynomialWeights`, with losses given as a function
  of the round.
* The Hedge bound compares the weight of `j` with `exp` of the `y`-average of the logarithms of
  the weights, which is at most the total weight (convexity of `exp`). The polynomial-weights
  bound compares the weight of `j` with that of the dominating action `k`, round by round.
* External regret is `MathlibExt.GameTheory.Regret.externalRegret`, with each round's play the
  point mass at the action played.

## References

* A. Blum and Y. Mansour, "Learning, regret minimization, and equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4 (published version, not read); read as posted by A. Blum,
  with its numbering, https://www.cs.cmu.edu/~avrim/ML07/avrim/Papers/regret-chapter.pdf:
  dominated strategies (p. 19) and Exercise 4.8 (p. 28).
-/

@[expose] public section

namespace Cslib.MachineLearning

open Finset Real

-- For `0 ≤ r < 1`, the partial sums of the geometric series `∑ r ^ t` are at most `1 / (1 - r)`.
private theorem sum_pow_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ t ∈ range T, r ^ t ≤ 1 / (1 - r) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hr0 hr1
  rwa [← range_eq_Ico, pow_zero] at h

namespace Hedge

variable {n : ℕ}

-- If in every round of `l` the loss of `j` exceeds the `y`-average loss by `ε`, then
-- `∑ i, y i L_i + ε |l| ≤ L_j` for the experts' total losses `L` over `l`.
private theorem sum_mul_expertLoss_add_le {y : Fin n → ℝ} {j : Fin n} {ε : ℝ} :
    ∀ l : List (Fin n → ℝ), (∀ ℓ ∈ l, ∑ i, y i * ℓ i + ε ≤ ℓ j) →
      ∑ i, y i * expertLoss i l + ε * l.length ≤ expertLoss j l
  | [], _ => by simp [expertLoss]
  | ℓ :: l, h => by
      have ih := sum_mul_expertLoss_add_le l fun ℓ' hℓ' => h ℓ' (List.mem_cons_of_mem _ hℓ')
      have hℓ := h ℓ List.mem_cons_self
      have hsplit : ∀ i, expertLoss i (ℓ :: l) = ℓ i + expertLoss i l := fun i => by
        simp [expertLoss]
      simp only [hsplit, mul_add, sum_add_distrib, List.length_cons]
      push_cast
      linarith

-- After the rounds of `l`, Hedge from unit weights puts on `j` at most `e^{-η ε |l|}`, when `j` is
-- `ε`-dominated by the mixed strategy `y` in every round of `l`.
private theorem play_le_of_dominated {η ε : ℝ} (hη : 0 < η) {y : Fin n → ℝ} {j : Fin n}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) (l : List (Fin n → ℝ))
    (hl : ∀ ℓ ∈ l, ∑ i, y i * ℓ i + ε ≤ ℓ j) :
    weights η l (fun _ => 1) j / total (weights η l (fun _ => 1)) ≤
      exp (-(η * ε)) ^ l.length := by
  have hw : ∀ i, weights η l (fun _ => 1) i = exp (-η * expertLoss i l) := fun i => by
    rw [weights_apply, one_mul]
  have hjensen : exp (∑ i, y i * (-η * expertLoss i l)) ≤
      ∑ i, y i * exp (-η * expertLoss i l) := by
    have h := convexOn_exp.map_sum_le (t := univ) (w := y)
      (p := fun i => -η * expertLoss i l) (fun i _ => hy0 i) hy1 (fun i _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using h
  have hyle : ∀ i, y i ≤ 1 := fun i => by
    have h := single_le_sum (fun k _ => hy0 k) (mem_univ i)
    rwa [hy1] at h
  have htot : ∑ i, y i * exp (-η * expertLoss i l) ≤ total (weights η l (fun _ => 1)) := by
    unfold total
    simp only [hw]
    refine sum_le_sum fun i _ => ?_
    have he := exp_pos (-η * expertLoss i l)
    nlinarith [hy0 i, hyle i]
  have hdom := sum_mul_expertLoss_add_le l hl
  have hS : ∑ i, y i * (-η * expertLoss i l) = -η * ∑ i, y i * expertLoss i l := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hw j]
  calc exp (-η * expertLoss j l) / total (weights η l (fun _ => 1))
      ≤ exp (-η * expertLoss j l) / exp (∑ i, y i * (-η * expertLoss i l)) :=
        div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (hjensen.trans htot)
    _ = exp (-η * expertLoss j l - ∑ i, y i * (-η * expertLoss i l)) := (exp_sub _ _).symm
    _ ≤ exp (l.length * -(η * ε)) := by
        refine exp_le_exp.mpr ?_
        rw [hS]
        have h := mul_le_mul_of_nonneg_left hdom hη.le
        nlinarith
    _ = exp (-(η * ε)) ^ l.length := exp_nat_mul _ _

-- Over the rounds of `ls`, Hedge from unit weights puts total weight at most `1 / (1 - e^{-η ε})`
-- on `j`, when `j` is `ε`-dominated by the mixed strategy `y` in every round.
private theorem sum_play_le_of_dominated {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) {y : Fin n → ℝ}
    {j : Fin n} (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) (ls : List (Fin n → ℝ))
    (hls : ∀ ℓ ∈ ls, ∑ i, y i * ℓ i + ε ≤ ℓ j) :
    ∑ t ∈ range ls.length, weights η (ls.take t) (fun _ => 1) j /
        total (weights η (ls.take t) (fun _ => 1)) ≤ 1 / (1 - exp (-(η * ε))) := by
  have hr1 : exp (-(η * ε)) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  calc _ ≤ ∑ t ∈ range ls.length, exp (-(η * ε)) ^ t := by
        refine sum_le_sum fun t ht => ?_
        have hlen : (ls.take t).length = t := by
          rw [List.length_take]
          exact min_eq_left (mem_range.mp ht).le
        have h := play_le_of_dominated hη hy0 hy1 (ls.take t)
          fun ℓ hℓ => hls ℓ (List.mem_of_mem_take hℓ)
        rwa [hlen] at h
    _ ≤ 1 / (1 - exp (-(η * ε))) := sum_pow_le_one_div (exp_pos _).le hr1 _

end Hedge

namespace PolynomialWeights

variable {K : Type*} [Fintype K]

omit [Fintype K] in
-- While the factors are positive and `k` dominates `j` by `ε` with `ℓ s k ≥ 0`, the weight of `j`
-- after `t` rounds is at most `(1 - η ε) ^ t` times that of `k`.
private theorem weight_le_of_dominated {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) {ℓ : ℕ → K → ℝ} {j k : K}
    {T : ℕ} (hpos : ∀ s < T, ∀ i, 0 < 1 - η * ℓ s i)
    (hk : ∀ s < T, 0 ≤ ℓ s k ∧ ℓ s k + ε ≤ ℓ s j) :
    ∀ t ≤ T, weight η ℓ t j ≤ (1 - η * ε) ^ t * weight η ℓ t k := by
  intro t
  induction t with
  | zero => intro _; simp [weight]
  | succ t ih =>
    intro ht
    have hts : t < T := Nat.lt_of_succ_le ht
    have ih' := ih hts.le
    obtain ⟨hk0, hkj⟩ := hk t hts
    have hj := hpos t hts j
    have hkk := hpos t hts k
    have hfac : 1 - η * ℓ t j ≤ (1 - η * ε) * (1 - η * ℓ t k) := by
      have h1 : 0 ≤ η * η * ε * ℓ t k := by positivity
      nlinarith
    have hc : 0 < 1 - η * ε := by nlinarith [lt_of_lt_of_le hj hfac]
    have hwk : 0 < weight η ℓ t k :=
      weight_pos (fun s hs i => by linarith [hpos s (hs.trans hts) i]) k
    simp only [weight]
    calc weight η ℓ t j * (1 - η * ℓ t j)
        ≤ (1 - η * ε) ^ t * weight η ℓ t k * (1 - η * ℓ t j) :=
          mul_le_mul_of_nonneg_right ih' hj.le
      _ ≤ (1 - η * ε) ^ t * weight η ℓ t k * ((1 - η * ε) * (1 - η * ℓ t k)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (1 - η * ε) ^ (t + 1) * (weight η ℓ t k * (1 - η * ℓ t k)) := by ring

-- Over `T` rounds, polynomial weights puts total weight at most `1 / (η ε)` on `j` while the
-- factors are positive and some `k` with `ℓ s k ≥ 0` dominates `j` by `ε` in every round.
private theorem sum_polynomialWeights_le_of_dominated {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    {ℓ : ℕ → K → ℝ} {j k : K} {T : ℕ} (hpos : ∀ s < T, ∀ i, 0 < 1 - η * ℓ s i)
    (hk : ∀ s < T, 0 ≤ ℓ s k ∧ ℓ s k + ε ≤ ℓ s j) :
    ∑ t ∈ range T, polynomialWeights η ℓ t j ≤ 1 / (η * ε) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [range_zero, sum_empty]
    positivity
  have hc : 0 < 1 - η * ε := by
    obtain ⟨hk0, hkj⟩ := hk 0 hT
    have hj := hpos 0 hT j
    nlinarith
  have hpt : ∀ t ∈ range T, polynomialWeights η ℓ t j ≤ (1 - η * ε) ^ t := by
    intro t ht
    have htT := mem_range.mp ht
    have h' : ∀ s < t, ∀ i, η * ℓ s i < 1 := fun s hs i => by
      linarith [hpos s (hs.trans htT) i]
    have hsum : weight η ℓ t k ≤ ∑ i, weight η ℓ t i :=
      single_le_sum (fun i _ => (weight_pos h' i).le) (mem_univ k)
    have htot : 0 < ∑ i, weight η ℓ t i := (weight_pos h' k).trans_le hsum
    have hw := weight_le_of_dominated hη hε hpos hk t htT.le
    rw [polynomialWeights, div_le_iff₀ htot]
    calc weight η ℓ t j ≤ (1 - η * ε) ^ t * weight η ℓ t k := hw
      _ ≤ (1 - η * ε) ^ t * ∑ i, weight η ℓ t i :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hc.le t)
  calc ∑ t ∈ range T, polynomialWeights η ℓ t j ≤ ∑ t ∈ range T, (1 - η * ε) ^ t :=
        sum_le_sum hpt
    _ ≤ 1 / (1 - (1 - η * ε)) := sum_pow_le_one_div hc.le (by nlinarith) T
    _ = 1 / (η * ε) := by ring_nf

end PolynomialWeights

open MathlibExt.GameTheory.Regret in
-- A deterministic play over `2m` rounds of nonpositive external regret that plays action `2`,
-- which action `0` dominates by `ε` in every round, in `m` rounds: action `2` in the first `m`
-- rounds, with losses `(0, 1, ε)`, and action `1` in the last `m`, with losses `(ε, 0, 2ε)`.
private theorem exists_lowRegret_play_dominated {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (m : ℕ) :
    ∃ (a : Fin (2 * m) → Fin 3) (loss : Fin (2 * m) → Fin 3 → ℝ),
      (∀ t b, 0 ≤ loss t b ∧ loss t b ≤ 1) ∧ (∀ t, loss t 0 + ε ≤ loss t 2) ∧
      externalRegret (fun t => Pi.single (a t) 1) loss ≤ 0 ∧
      #{t | a t = 2} = m := by
  let g : ℕ → Fin 3 := fun t => if t < m then 2 else 1
  let L : ℕ → Fin 3 → ℝ := fun t => if t < m then ![0, 1, ε] else ![ε, 0, 2 * ε]
  refine ⟨fun t => g t, fun t => L t, fun t b => ?_, fun t => ?_, ?_, ?_⟩
  · simp only [L]
    split_ifs <;> fin_cases b <;> simp <;> constructor <;> linarith
  · simp only [L]
    split_ifs <;> simp
    linarith
  · -- The play's loss is `m ε`; the fixed actions lose `m ε`, `m` and `3 m ε`.
    have hsplit : ∀ f : ℕ → ℝ, ∑ t : Fin (2 * m), f t =
        ∑ x ∈ range m, f x + ∑ x ∈ range m, f (m + x) := fun f => by
      rw [Fin.sum_univ_eq_sum_range f, two_mul, sum_range_add]
    have hhigh : ∀ x, ¬ m + x < m := fun x => by omega
    have hA : ∑ x ∈ range m, L x (g x) = m * ε := by
      rw [sum_congr rfl fun x hx => (show L x (g x) = ε by simp [L, g, mem_range.mp hx])]
      simp
    have hB : ∑ x ∈ range m, L (m + x) (g (m + x)) = 0 :=
      sum_eq_zero fun x _ => by simp [L, g, hhigh x]
    have hC : ∀ b, ∑ x ∈ range m, L x b = m * ![0, 1, ε] b := fun b => by
      rw [sum_congr rfl fun x hx => (show L x b = ![0, 1, ε] b by simp [L, mem_range.mp hx])]
      simp
    have hD : ∀ b, ∑ x ∈ range m, L (m + x) b = m * ![ε, 0, 2 * ε] b := fun b => by
      rw [sum_congr rfl fun x _ => (show L (m + x) b = ![ε, 0, 2 * ε] b by simp [L, hhigh x])]
      simp
    have hplay : ∀ t : Fin (2 * m),
        ∑ c, (Pi.single (g t) 1 : Fin 3 → ℝ) c * L t c = L t (g t) := fun t => by
      simp [Pi.single_apply, ite_mul]
    unfold externalRegret expectedLoss cumulativeLoss
    rw [sub_nonpos]
    refine le_inf' _ _ fun b _ => ?_
    simp only [hplay]
    rw [hsplit (fun x => L x (g x)), hsplit (fun x => L x b), hA, hB, hC b, hD b]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    match b with
    | 0 => simp
    | 1 => simp; nlinarith
    | 2 => simp; nlinarith
  · rw [card_filter, Fin.sum_univ_eq_sum_range (fun x => if g x = 2 then 1 else 0), two_mul,
      sum_range_add]
    have h1 : ∑ x ∈ range m, (if g x = 2 then 1 else 0) = m := by
      rw [sum_congr rfl fun x hx => (show (if g x = 2 then 1 else 0) = 1 by
        simp [g, mem_range.mp hx])]
      simp
    have h2 : ∑ x ∈ range m, (if g (m + x) = 2 then 1 else 0) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have hx : ¬ m + x < m := by omega
      simp [g, hx]
    rw [h1, h2, add_zero]

open MathlibExt.GameTheory.Regret in
/-- **Multiplicative updates bound the weight on dominated actions; low regret alone does not.**
Let $X$ be a finite set of actions, let $\eta > 0$, and let $\ell_0, \ell_1, \dots \in \mathbb{R}^X$
be the loss vectors of the rounds. An algorithm plays a distribution $p_t$ on $X$ in round $t$,
computed from the losses of the rounds before $t$, and the first $T$ rounds are the rounds $t < T$.

1. Hedge with rate $\eta$ starts every action at weight $1$, multiplies the weight of action $i$
   by $e^{-\eta \ell_t(i)}$ after round $t$, and plays the weights divided by their total. If
   $\varepsilon > 0$ and an action $j$ is $\varepsilon$-dominated by a mixed strategy $y$, a
   probability distribution on $X$, in each of the first $T$ rounds, that is
   $\sum_i y(i) \ell_s(i) + \varepsilon \le \ell_s(j)$ for every $s < T$, then Hedge satisfies
   $\sum_{t < T} p_t(j) \le 1/(1 - e^{-\eta\varepsilon})$.
2. The multiplicative weights (polynomial weights) algorithm with rate $\eta$ starts every action
   at weight $1$, multiplies the weight of action $i$ by $1 - \eta \ell_t(i)$ after round $t$, and
   plays the weights divided by their total. If $\varepsilon > 0$, all the factors
   $1 - \eta \ell_s(i)$ with $s < T$ are positive, and actions $j$ and $k$ have $0 \le \ell_s(k)$
   and $\ell_s(k) + \varepsilon \le \ell_s(j)$ for every $s < T$, then the algorithm satisfies
   $\sum_{t < T} p_t(j) \le 1/(\eta\varepsilon)$.
3. For every $\varepsilon \in [0, 1/2]$ and every natural number $m$, there are actions
   $a_0, \dots, a_{2m-1}$ among the three actions $0$, $1$ and $2$, played deterministically, and
   losses $\ell_t \in [0, 1]^3$ over the $2m$ rounds $t < 2m$ such that action $2$ is
   $\varepsilon$-dominated by action $0$ in every round, $\ell_t(0) + \varepsilon \le \ell_t(2)$,
   the external regret $\sum_t \ell_t(a_t) - \min_i \sum_t \ell_t(i)$ is at most $0$, and
   action $2$ is played in $m$ rounds.

Source: derived here, for Exercise 4.8 of A. Blum and Y. Mansour, "Learning, regret minimization,
and equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic
Game Theory*, Cambridge University Press (2007), Chapter 4 (published version, not read), p. 28,
with the dominated actions of p. 19 (read as posted by A. Blum, with its numbering), which is
stated there, for losses in $[0, 1]$, as giving $\varepsilon$-dominated actions small weight under
the algorithms RWM and PW, and high weight in some cases of small external regret. There, RWM
multiplies the weight of an action by $(1 - \eta)^{\ell}$ for a loss $\ell$, which is Hedge with
rate $-\ln(1 - \eta)$, and an action is $\varepsilon$-dominated when the inequality holds against
every action of the other players, while here it is assumed for the losses of each round. -/
theorem multiplicativeUpdates_dominatedWeight :
    (∀ {n : ℕ} {η ε : ℝ}, 0 < η → 0 < ε →
      ∀ (y : Fin n → ℝ) (j : Fin n) (ls : List (Fin n → ℝ)),
      (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → (∀ ℓ ∈ ls, ∑ i, y i * ℓ i + ε ≤ ℓ j) →
      ∑ t ∈ range ls.length, Hedge.weights η (ls.take t) (fun _ => 1) j /
        Hedge.total (Hedge.weights η (ls.take t) (fun _ => 1)) ≤ 1 / (1 - exp (-(η * ε)))) ∧
    (∀ {K : Type*} [Fintype K] {η ε : ℝ}, 0 < η → 0 < ε → ∀ (ℓ : ℕ → K → ℝ) (j k : K) (T : ℕ),
      (∀ s < T, ∀ i, 0 < 1 - η * ℓ s i) → (∀ s < T, 0 ≤ ℓ s k ∧ ℓ s k + ε ≤ ℓ s j) →
      ∑ t ∈ range T, PolynomialWeights.polynomialWeights η ℓ t j ≤ 1 / (η * ε)) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 → ∀ m : ℕ,
      ∃ (a : Fin (2 * m) → Fin 3) (loss : Fin (2 * m) → Fin 3 → ℝ),
        (∀ t b, 0 ≤ loss t b ∧ loss t b ≤ 1) ∧ (∀ t, loss t 0 + ε ≤ loss t 2) ∧
        externalRegret (fun t => Pi.single (a t) 1) loss ≤ 0 ∧ #{t | a t = 2} = m) :=
  ⟨fun hη hε _ _ ls hy0 hy1 hls => Hedge.sum_play_le_of_dominated hη hε hy0 hy1 ls hls,
    fun hη hε _ _ _ _ hpos hk =>
      PolynomialWeights.sum_polynomialWeights_le_of_dominated hη hε hpos hk,
    fun hε0 hε1 m => exists_lowRegret_play_dominated hε0 hε1 m⟩

end Cslib.MachineLearning
