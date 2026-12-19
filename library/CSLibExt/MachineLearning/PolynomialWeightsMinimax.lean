/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PolynomialWeights
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Order.Lattice
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# The minimax theorem from polynomial-weights self-play

Let `M : I → J → ℝ` be a matrix game on finite nonempty sets: the row player pays `M i j` to the
column player, so the row player minimizes and the column player maximizes. Write
`D = max M - min M` for the range of the entries and `N = max |I| |J|`. Over `T` rounds both
players run the multiplicative weights (polynomial weights) algorithm with the capped rate
`min (√(log n / T)) (1/2)`, `n` the player's number of actions. In round `t` the row player's
loss for row `i` is `(∑ⱼ qₜ(j) M i j - min M) / D` and the column player's loss for column `j` is
`(max M - ∑ᵢ pₜ(i) M i j) / D`, both `0` when `D = 0`; each player's play in round `t` reads only
the losses of the earlier rounds.

## Main results

* `minimax_of_selfPlay`: the average strategies `p̄`, `q̄` of the first `T` rounds have duality gap
  `max_j ∑ᵢ p̄(i) M i j - min_i ∑ⱼ q̄(j) M i j ≤ 4 D √(log N / T)`; hence
  `max_q min_i ∑ⱼ q(j) M i j = min_p max_j ∑ᵢ p(i) M i j` over the probability simplices, both
  optima are attained, and `p̄`, `q̄` are optimal up to `4 D √(log N / T)`.

## Implementation notes

The helper `exists_selfPlay` gives a run of the self-play for every horizon.

Each player's rescaled losses lie in `[0, 1]`, so `polynomialWeights_regret` bounds the regret of
each by `2 √(T log n)`; in the original units the two regrets are at most `2 D √(T log N)` each.
The row player's total loss against a fixed row and the column player's total gain against a
fixed column then differ by at most `4 D √(T log N)`, which bounds the gap of the averages. The
minimax theorem follows as in Blum and Mansour: weak duality `min_i ∑ⱼ q(j) M i j ≤
max_j ∑ᵢ p(i) M i j` holds for all mixed strategies, the gap bound holds for every horizon, and
`4 D √(log N / T) → 0`; both optima exist because the simplices are compact.

## References

* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, Section 4.4 (the proof of the minimax theorem from
  external-regret algorithms) and Theorem 4.6; read in the authors' copy.
* Y. Freund and R. E. Schapire, *Adaptive game playing using multiplicative weights*, Games and
  Economic Behavior 29 (1999), 79–103, Section 5; read in the authors' copy.
-/

@[expose] public section

namespace Cslib.MachineLearning.PolynomialWeights

open Finset Convexity Filter Topology

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

-- The smallest entry of `M`.
noncomputable def minEntry (M : I → J → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun x : I × J => M x.1 x.2

-- The largest entry of `M`.
noncomputable def maxEntry (M : I → J → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun x : I × J => M x.1 x.2

-- The row player's loss vector against the column strategy `q`, rescaled by the range of `M`.
noncomputable def rowLoss (M : I → J → ℝ) (q : J → ℝ) (i : I) : ℝ :=
  ((∑ j, q j * M i j) - minEntry M) / (maxEntry M - minEntry M)

-- The column player's loss vector against the row strategy `p`, rescaled by the range of `M`.
noncomputable def colLoss (M : I → J → ℝ) (p : I → ℝ) (j : J) : ℝ :=
  (maxEntry M - ∑ i, p i * M i j) / (maxEntry M - minEntry M)

-- What the column strategy `q` secures: its smallest expected entry over the rows.
noncomputable def rowValue (M : I → J → ℝ) (q : J → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => ∑ j, q j * M i j

-- What the row strategy `p` concedes: its largest expected entry over the columns.
noncomputable def colValue (M : I → J → ℝ) (p : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j => ∑ i, p i * M i j

-- The joint weights of the two players after `t` rounds of self-play over horizon `T`.
noncomputable def selfPlayWeights (M : I → J → ℝ) (T : ℕ) : ℕ → (I → ℝ) × (J → ℝ)
  | 0 => (fun _ => 1, fun _ => 1)
  | t + 1 =>
    ((fun i => (selfPlayWeights M T t).1 i *
        (1 - min √(Real.log (Fintype.card I) / T) (1 / 2) *
          rowLoss M (fun j => (selfPlayWeights M T t).2 j / ∑ j', (selfPlayWeights M T t).2 j')
            i)),
      (fun j => (selfPlayWeights M T t).2 j *
        (1 - min √(Real.log (Fintype.card J) / T) (1 / 2) *
          colLoss M (fun i => (selfPlayWeights M T t).1 i / ∑ i', (selfPlayWeights M T t).1 i')
            j)))

/-! ### Convex combinations -/

-- A convex combination lies between the smallest and the largest value.
private theorem inf'_le_sum_mul {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (g : α → ℝ) :
    univ.inf' univ_nonempty g ≤ ∑ a, p a * g a ∧ ∑ a, p a * g a ≤ univ.sup' univ_nonempty g := by
  constructor
  · calc univ.inf' univ_nonempty g = ∑ a, p a * univ.inf' univ_nonempty g := by
          rw [← sum_mul, hp1, one_mul]
      _ ≤ ∑ a, p a * g a := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ a)) (hp0 a)
  · calc ∑ a, p a * g a ≤ ∑ a, p a * univ.sup' univ_nonempty g := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ a)) (hp0 a)
      _ = univ.sup' univ_nonempty g := by rw [← sum_mul, hp1, one_mul]

-- Every entry lies between the smallest and the largest entry.
private theorem minEntry_le (M : I → J → ℝ) (i : I) (j : J) : minEntry M ≤ M i j :=
  inf'_le (fun x : I × J => M x.1 x.2) (mem_univ (i, j))

private theorem le_maxEntry (M : I → J → ℝ) (i : I) (j : J) : M i j ≤ maxEntry M :=
  le_sup' (fun x : I × J => M x.1 x.2) (mem_univ (i, j))

private theorem minEntry_le_maxEntry (M : I → J → ℝ) : minEntry M ≤ maxEntry M :=
  (minEntry_le M (Classical.arbitrary I) (Classical.arbitrary J)).trans (le_maxEntry M _ _)

-- Against a mixed strategy, every expected entry lies between the smallest and largest entry.
private theorem sum_mul_mem_Icc (M : I → J → ℝ) {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) (i : I) :
    minEntry M ≤ ∑ j, q j * M i j ∧ ∑ j, q j * M i j ≤ maxEntry M := by
  constructor
  · calc minEntry M = ∑ j, q j * minEntry M := by rw [← sum_mul, hq1, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (minEntry_le M i j) (hq0 j)
  · calc ∑ j, q j * M i j ≤ ∑ j, q j * maxEntry M :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_maxEntry M i j) (hq0 j)
      _ = maxEntry M := by rw [← sum_mul, hq1, one_mul]

private theorem sum_mul_mem_Icc' (M : I → J → ℝ) {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (j : J) :
    minEntry M ≤ ∑ i, p i * M i j ∧ ∑ i, p i * M i j ≤ maxEntry M :=
  sum_mul_mem_Icc (fun j i => M i j) hp0 hp1 j |>.imp
    (fun h => le_trans (le_inf' _ _ fun x _ => minEntry_le M x.2 x.1) h)
    (fun h => h.trans (sup'_le _ _ fun x _ => le_maxEntry M x.2 x.1))

-- Against a mixed strategy, the rescaled losses lie in `[0, 1]`.
private theorem rowLoss_mem (M : I → J → ℝ) {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) (i : I) : rowLoss M q i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := sum_mul_mem_Icc M hq0 hq1 i
  have hD := minEntry_le_maxEntry M
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

private theorem colLoss_mem (M : I → J → ℝ) {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (j : J) : colLoss M p j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := sum_mul_mem_Icc' M hp0 hp1 j
  have hD := minEntry_le_maxEntry M
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

-- Weak duality: what a column strategy secures is at most what a row strategy concedes.
private theorem rowValue_le_colValue (M : I → J → ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    rowValue M q ≤ colValue M p := by
  have h1 := (inf'_le_sum_mul hp0 hp1 fun i => ∑ j, q j * M i j).1
  have h2 := (inf'_le_sum_mul hq0 hq1 fun j => ∑ i, p i * M i j).2
  have hswap : ∑ i, p i * ∑ j, q j * M i j = ∑ j, q j * ∑ i, p i * M i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  exact h1.trans (hswap ▸ h2)

-- The average of the first `T` plays is a mixed strategy when each play is.
private theorem avg_mem {α : Type*} [Fintype α] {T : ℕ} (hT : 1 ≤ T) (r : ℕ → α → ℝ)
    (hr : ∀ t < T, (∀ a, 0 ≤ r t a) ∧ ∑ a, r t a = 1) :
    (∀ a, 0 ≤ (∑ t ∈ range T, r t a) / T) ∧ ∑ a, (∑ t ∈ range T, r t a) / T = 1 := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun a => div_nonneg (sum_nonneg fun t ht => (hr t (mem_range.1 ht)).1 a)
    hTpos.le, ?_⟩
  rw [← sum_div, sum_comm, sum_congr rfl fun t ht => (hr t (mem_range.1 ht)).2]
  simp [hTpos.ne']

-- The weights of the simplex point built from `f` are `f`.
private theorem coe_ofWeights {α : Type*} [Fintype α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∑ a, f a = 1) : ⇑(StdSimplex.ofWeights f h0 h1).weights = f :=
  funext (StdSimplex.ofWeights_weights f h0 h1)

/-! ### One round in the original units -/

-- The row player's rescaled regret in one round against row `i₀`.
private theorem row_round (M : I → J → ℝ) {p : I → ℝ} (hp1 : ∑ i, p i = 1) (q : J → ℝ)
    (i₀ : I) :
    ∑ i, p i * rowLoss M q i - rowLoss M q i₀ =
      ((∑ i, p i * ∑ j, q j * M i j) - ∑ j, q j * M i₀ j) / (maxEntry M - minEntry M) := by
  simp only [rowLoss, mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul, hp1,
    one_mul]
  rw [div_sub_div_same]
  ring_nf

-- The column player's rescaled regret in one round against column `j₀`.
private theorem col_round (M : I → J → ℝ) (p : I → ℝ) {q : J → ℝ} (hq1 : ∑ j, q j = 1)
    (j₀ : J) :
    ∑ j, q j * colLoss M p j - colLoss M p j₀ =
      ((∑ i, p i * M i j₀) - ∑ i, p i * ∑ j, q j * M i j) / (maxEntry M - minEntry M) := by
  have hswap : ∑ j, q j * ∑ i, p i * M i j = ∑ i, p i * ∑ j, q j * M i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [colLoss, mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul, hq1,
    one_mul, hswap]
  rw [div_sub_div_same]
  ring_nf

/-! ### The gap of the averages -/

-- The duality gap of the averages of a self-play run, and the averages are mixed strategies.
private theorem selfPlay_gap (M : I → J → ℝ) {T : ℕ} (hT : 1 ≤ T) (p : ℕ → I → ℝ)
    (q : ℕ → J → ℝ)
    (hp : ∀ t < T, p t = polynomialWeights (min √(Real.log (Fintype.card I) / T) (1 / 2))
      (fun s => rowLoss M (q s)) t)
    (hq : ∀ t < T, q t = polynomialWeights (min √(Real.log (Fintype.card J) / T) (1 / 2))
      (fun s => colLoss M (p s)) t) :
    ((∀ i, 0 ≤ (∑ t ∈ range T, p t i) / T) ∧ ∑ i, (∑ t ∈ range T, p t i) / T = 1) ∧
    ((∀ j, 0 ≤ (∑ t ∈ range T, q t j) / T) ∧ ∑ j, (∑ t ∈ range T, q t j) / T = 1) ∧
    colValue M (fun i => (∑ t ∈ range T, p t i) / T) -
        rowValue M (fun j => (∑ t ∈ range T, q t j) / T) ≤
      4 * (maxEntry M - minEntry M) *
        √(Real.log (max (Fintype.card I) (Fintype.card J) : ℕ) / T) := by
  set ηr := min √(Real.log (Fintype.card I) / T) (1 / 2) with hηr
  set ηc := min √(Real.log (Fintype.card J) / T) (1 / 2) with hηc
  set D := maxEntry M - minEntry M with hDdef
  have hD0 : 0 ≤ D := sub_nonneg.2 (minEntry_le_maxEntry M)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hηr0 : 0 ≤ ηr := le_min (Real.sqrt_nonneg _) (by norm_num)
  have hηr2 : ηr ≤ 1 / 2 := min_le_right _ _
  have hηc0 : 0 ≤ ηc := le_min (Real.sqrt_nonneg _) (by norm_num)
  have hηc2 : ηc ≤ 1 / 2 := min_le_right _ _
  -- every play of the first `T` rounds is a mixed strategy
  have hdist : ∀ t < T, ((∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1) ∧
      ((∀ j, 0 ≤ q t j) ∧ ∑ j, q t j = 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hr : ∀ s < t, ∀ i, ηr * rowLoss M (q s) i < 1 := fun s hs i => by
        obtain ⟨-, ⟨hq0, hq1⟩⟩ := ih s hs (hs.trans ht)
        have := rowLoss_mem M hq0 hq1 i
        nlinarith [this.1, this.2]
      have hc : ∀ s < t, ∀ j, ηc * colLoss M (p s) j < 1 := fun s hs j => by
        obtain ⟨⟨hp0, hp1⟩, -⟩ := ih s hs (hs.trans ht)
        have := colLoss_mem M hp0 hp1 j
        nlinarith [this.1, this.2]
      rw [hp t ht, hq t ht]
      exact ⟨⟨fun i => div_nonneg (weight_pos hr i).le (sum_nonneg fun k _ => (weight_pos hr k).le),
          sum_polynomialWeights hr⟩,
        ⟨fun j => div_nonneg (weight_pos hc j).le (sum_nonneg fun k _ => (weight_pos hc k).le),
          sum_polynomialWeights hc⟩⟩
  refine ⟨avg_mem hT p fun t ht => (hdist t ht).1, avg_mem hT q fun t ht => (hdist t ht).2, ?_⟩
  -- the two players' regrets in the original units
  set A := ∑ t ∈ range T, ∑ i, p t i * ∑ j, q t j * M i j with hA
  have hlogI : Real.log (Fintype.card I) ≤
      Real.log ((max (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast le_max_left _ _)
  have hlogJ : Real.log (Fintype.card J) ≤
      Real.log ((max (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast le_max_right _ _)
  set S := √(T * Real.log ((max (Fintype.card I) (Fintype.card J) : ℕ) : ℝ)) with hS
  have hSI : √(T * Real.log (Fintype.card I)) ≤ S :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogI hTpos.le)
  have hSJ : √(T * Real.log (Fintype.card J)) ≤ S :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogJ hTpos.le)
  have hrow : ∀ i₀, A - ∑ t ∈ range T, ∑ j, q t j * M i₀ j ≤ 2 * D * S := by
    intro i₀
    have h := (polynomialWeights_regret (K := I)).2 (fun s => rowLoss M (q s)) T i₀ hT
      fun t ht i => rowLoss_mem M (hdist t ht).2.1 (hdist t ht).2.2 i
    rw [← hηr] at h
    have heq : ∑ t ∈ range T, ∑ i, polynomialWeights ηr (fun s => rowLoss M (q s)) t i *
          rowLoss M (q t) i - ∑ t ∈ range T, rowLoss M (q t) i₀ =
        (A - ∑ t ∈ range T, ∑ j, q t j * M i₀ j) / D := by
      rw [← sum_sub_distrib, hA, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun t ht => ?_
      rw [← hp t (mem_range.1 ht)]
      exact row_round M (hdist t (mem_range.1 ht)).1.2 (q t) i₀
    rw [heq] at h
    rcases eq_or_lt_of_le hD0 with hD | hD
    · -- a constant matrix: both sides are `0`
      have hM : ∀ i j, M i j = minEntry M := fun i j =>
        le_antisymm (by linarith [le_maxEntry M i j]) (minEntry_le M i j)
      have h1 : A = ∑ t ∈ range T, minEntry M := by
        rw [hA]
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨⟨-, hp1⟩, ⟨-, hq1⟩⟩ := hdist t (mem_range.1 ht)
        simp only [hM, ← sum_mul, hq1, one_mul, hp1]
      have h2 : ∑ t ∈ range T, ∑ j, q t j * M i₀ j = ∑ t ∈ range T, minEntry M := by
        refine sum_congr rfl fun t ht => ?_
        simp only [hM, ← sum_mul, (hdist t (mem_range.1 ht)).2.2, one_mul]
      rw [h1, h2, sub_self, ← hD]
      simp
    · have := (div_le_iff₀ hD).1 h
      nlinarith [hSI, Real.sqrt_nonneg (T * Real.log (Fintype.card I))]
  have hcol : ∀ j₀, ∑ t ∈ range T, ∑ i, p t i * M i j₀ - A ≤ 2 * D * S := by
    intro j₀
    have h := (polynomialWeights_regret (K := J)).2 (fun s => colLoss M (p s)) T j₀ hT
      fun t ht j => colLoss_mem M (hdist t ht).1.1 (hdist t ht).1.2 j
    rw [← hηc] at h
    have heq : ∑ t ∈ range T, ∑ j, polynomialWeights ηc (fun s => colLoss M (p s)) t j *
          colLoss M (p t) j - ∑ t ∈ range T, colLoss M (p t) j₀ =
        (∑ t ∈ range T, ∑ i, p t i * M i j₀ - A) / D := by
      rw [← sum_sub_distrib, hA, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun t ht => ?_
      rw [← hq t (mem_range.1 ht)]
      exact col_round M (p t) (hdist t (mem_range.1 ht)).2.2 j₀
    rw [heq] at h
    rcases eq_or_lt_of_le hD0 with hD | hD
    · have hM : ∀ i j, M i j = minEntry M := fun i j =>
        le_antisymm (by linarith [le_maxEntry M i j]) (minEntry_le M i j)
      have h1 : A = ∑ t ∈ range T, minEntry M := by
        rw [hA]
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨⟨-, hp1⟩, ⟨-, hq1⟩⟩ := hdist t (mem_range.1 ht)
        simp only [hM, ← sum_mul, hq1, one_mul, hp1]
      have h2 : ∑ t ∈ range T, ∑ i, p t i * M i j₀ = ∑ t ∈ range T, minEntry M := by
        refine sum_congr rfl fun t ht => ?_
        simp only [hM, ← sum_mul, (hdist t (mem_range.1 ht)).1.2, one_mul]
      rw [h1, h2, sub_self, ← hD]
      simp
    · have := (div_le_iff₀ hD).1 h
      nlinarith [hSJ, Real.sqrt_nonneg (T * Real.log (Fintype.card J))]
  -- the gap of the averages
  obtain ⟨j₀, -, hj₀⟩ := exists_mem_eq_sup' (univ_nonempty (α := J))
    fun j => ∑ i, (∑ t ∈ range T, p t i) / T * M i j
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := I))
    fun i => ∑ j, (∑ t ∈ range T, q t j) / T * M i j
  have hcolavg : ∑ i, (∑ t ∈ range T, p t i) / T * M i j₀ =
      (∑ t ∈ range T, ∑ i, p t i * M i j₀) / T := by
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div, sum_mul]
  have hrowavg : ∑ j, (∑ t ∈ range T, q t j) / T * M i₀ j =
      (∑ t ∈ range T, ∑ j, q t j * M i₀ j) / T := by
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div, sum_mul]
  have hSeq : S / T = √(Real.log ((max (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) / T) := by
    rw [hS, div_eq_iff hTpos.ne', ← Real.sqrt_sq hTpos.le, ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq hTpos.le]
    congr 1
    field_simp
  simp only [colValue, rowValue]
  rw [hj₀, hi₀, hcolavg, hrowavg, ← sub_div, ← hSeq, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hTpos.le
  linarith [hrow i₀, hcol j₀]

/-! ### Existence of a run -/

-- The plays read off the joint weights.
private theorem selfPlayWeights_eq (M : I → J → ℝ) (T : ℕ) (t : ℕ) :
    (selfPlayWeights M T t).1 = weight (min √(Real.log (Fintype.card I) / T) (1 / 2))
        (fun s => rowLoss M fun j => (selfPlayWeights M T s).2 j /
          ∑ j', (selfPlayWeights M T s).2 j') t ∧
      (selfPlayWeights M T t).2 = weight (min √(Real.log (Fintype.card J) / T) (1 / 2))
        (fun s => colLoss M fun i => (selfPlayWeights M T s).1 i /
          ∑ i', (selfPlayWeights M T s).1 i') t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · simp only [selfPlayWeights, weight]
      rw [← ih.1]
    · simp only [selfPlayWeights, weight]
      rw [← ih.2]

-- For every horizon `T` the self-play has a run: plays `p`, `q` with `p t` the polynomial-weights
-- play on the row losses induced by `q 0, …, q (t - 1)`, and symmetrically for `q t`.
theorem exists_selfPlay (M : I → J → ℝ) (T : ℕ) :
    ∃ (p : ℕ → I → ℝ) (q : ℕ → J → ℝ),
      (∀ t, p t = polynomialWeights (min √(Real.log (Fintype.card I) / T) (1 / 2))
        (fun s => rowLoss M (q s)) t) ∧
      (∀ t, q t = polynomialWeights (min √(Real.log (Fintype.card J) / T) (1 / 2))
        (fun s => colLoss M (p s)) t) := by
  refine ⟨fun t i => (selfPlayWeights M T t).1 i / ∑ i', (selfPlayWeights M T t).1 i',
    fun t j => (selfPlayWeights M T t).2 j / ∑ j', (selfPlayWeights M T t).2 j', ?_, ?_⟩
  · intro t
    funext i
    simp only [polynomialWeights]
    rw [← (selfPlayWeights_eq M T t).1]
  · intro t
    funext j
    simp only [polynomialWeights]
    rw [← (selfPlayWeights_eq M T t).2]

/-! ### The minimax theorem -/

/-- **Von Neumann's minimax theorem from polynomial-weights self-play.** Let `M : I → J → ℝ` with
`I`, `J` finite and nonempty, `D = max M - min M` and `N = max |I| |J|`, and let `T ≥ 1`. Let the
row player play `pₜ` and the column player `qₜ`, each by the multiplicative weights (polynomial
weights) algorithm with the rate `min (√(log n / T)) (1/2)`, `n = |I|` respectively `|J|`, where
in round `t` the row player's loss for `i` is `(∑ⱼ qₜ(j) M i j - min M) / D` and the column
player's loss for `j` is `(max M - ∑ᵢ pₜ(i) M i j) / D`, read as `0` when `D = 0`. Let
`p̄ = (1/T) ∑_{t<T} pₜ`, `q̄ = (1/T) ∑_{t<T} qₜ` and `ε = 4 D √(log N / T)`. Then
`max_j ∑ᵢ p̄(i) M i j - min_i ∑ⱼ q̄(j) M i j ≤ ε`. Moreover the minimax theorem holds for `M`:
some mixed strategy `q⋆` maximizes `min_i ∑ⱼ q(j) M i j` over the probability simplex on `J`,
some mixed strategy `p⋆` minimizes `max_j ∑ᵢ p(i) M i j` over the simplex on `I`, the two optima
are equal, and `p̄`, `q̄` are optimal up to `ε`:
`max_j ∑ᵢ p̄(i) M i j ≤ max_j ∑ᵢ p⋆(i) M i j + ε` and
`min_i ∑ⱼ q⋆(j) M i j - ε ≤ min_i ∑ⱼ q̄(j) M i j`.

Source: Blum and Mansour, *Learning, regret minimization, and equilibria*, in *Algorithmic Game
Theory* (Cambridge University Press, 2007), Chapter 4,
[Blum's CMU copy](https://www.cs.cmu.edu/~avrim/ML07/avrim/Papers/regret-chapter.pdf):
Section 4.3, Theorem 4.6, p. 13 (regret), and Section 4.4, pp. 16–17 (minimax from external
regret). Freund and Schapire, *Games and Economic Behavior* 29 (1999), 79–103,
[Freund's author copy dated 30 April 1999](https://cseweb.ucsd.edu/~yfreund/papers/games_long.pdf),
Section 5, prove minimax using exponential weights against a best response. Derived here:
the stated finite-horizon bound for two players using polynomial weights. -/
theorem minimax_of_selfPlay (M : I → J → ℝ) {T : ℕ} (hT : 1 ≤ T) (p : ℕ → I → ℝ)
    (q : ℕ → J → ℝ)
    (hp : ∀ t < T, p t = polynomialWeights (min √(Real.log (Fintype.card I) / T) (1 / 2))
      (fun s => rowLoss M (q s)) t)
    (hq : ∀ t < T, q t = polynomialWeights (min √(Real.log (Fintype.card J) / T) (1 / 2))
      (fun s => colLoss M (p s)) t) :
    colValue M (fun i => (∑ t ∈ range T, p t i) / T) -
        rowValue M (fun j => (∑ t ∈ range T, q t j) / T) ≤
      4 * (maxEntry M - minEntry M) *
        √(Real.log (max (Fintype.card I) (Fintype.card J) : ℕ) / T) ∧
    ∃ (qstar : StdSimplex ℝ J) (pstar : StdSimplex ℝ I),
      (∀ q' : StdSimplex ℝ J, rowValue M q'.weights ≤ rowValue M qstar.weights) ∧
      (∀ p' : StdSimplex ℝ I, colValue M pstar.weights ≤ colValue M p'.weights) ∧
      rowValue M qstar.weights = colValue M pstar.weights ∧
      colValue M (fun i => (∑ t ∈ range T, p t i) / T) ≤ colValue M pstar.weights +
        4 * (maxEntry M - minEntry M) *
          √(Real.log (max (Fintype.card I) (Fintype.card J) : ℕ) / T) ∧
      rowValue M qstar.weights - 4 * (maxEntry M - minEntry M) *
          √(Real.log (max (Fintype.card I) (Fintype.card J) : ℕ) / T) ≤
        rowValue M (fun j => (∑ t ∈ range T, q t j) / T) := by
  set D := maxEntry M - minEntry M with hDdef
  set L := Real.log ((max (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) with hL
  obtain ⟨⟨hpb0, hpb1⟩, ⟨hqb0, hqb1⟩, hgap⟩ := selfPlay_gap M hT p q hp hq
  refine ⟨hgap, ?_⟩
  -- both optima are attained, by compactness of the simplices
  have hrowc : Continuous fun x : StdSimplex ℝ J => rowValue M x.weights :=
    Continuous.finset_inf'_apply univ_nonempty fun i _ =>
      continuous_finsetSum _ fun j _ =>
        (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const
  have hcolc : Continuous fun x : StdSimplex ℝ I => colValue M x.weights :=
    Continuous.finset_sup'_apply univ_nonempty fun j _ =>
      continuous_finsetSum _ fun i _ =>
        (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const
  have hJne : (Set.univ : Set (StdSimplex ℝ J)).Nonempty :=
    ⟨StdSimplex.single (Classical.arbitrary J), Set.mem_univ _⟩
  have hIne : (Set.univ : Set (StdSimplex ℝ I)).Nonempty :=
    ⟨StdSimplex.single (Classical.arbitrary I), Set.mem_univ _⟩
  obtain ⟨qstar, -, hqstar⟩ := isCompact_univ.exists_isMaxOn hJne hrowc.continuousOn
  obtain ⟨pstar, -, hpstar⟩ := isCompact_univ.exists_isMinOn hIne hcolc.continuousOn
  rw [isMaxOn_univ_iff] at hqstar
  rw [isMinOn_univ_iff] at hpstar
  -- the averages as points of the simplices
  have hrowbar : rowValue M (fun j => (∑ t ∈ range T, q t j) / T) ≤ rowValue M qstar.weights := by
    have := hqstar (StdSimplex.ofWeights _ hqb0 hqb1)
    rwa [coe_ofWeights] at this
  have hcolbar : colValue M pstar.weights ≤ colValue M (fun i => (∑ t ∈ range T, p t i) / T) := by
    have := hpstar (StdSimplex.ofWeights _ hpb0 hpb1)
    rwa [coe_ofWeights] at this
  -- the minimax equality: the gap bound for every horizon, and `4 D √(L / T') → 0`
  have hle : colValue M pstar.weights - rowValue M qstar.weights ≤ 0 := by
    have hlim : Tendsto (fun T' : ℕ => 4 * D * √(L / T')) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T' : ℕ => L / T') atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat L
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      simpa using h2.const_mul (4 * D)
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun T' hT' => ?_)
    obtain ⟨p', q', hp', hq'⟩ := exists_selfPlay M T'
    obtain ⟨⟨hp0', hp1'⟩, ⟨hq0', hq1'⟩, hgap'⟩ :=
      selfPlay_gap M hT' p' q' (fun t _ => hp' t) (fun t _ => hq' t)
    have h1 := hqstar (StdSimplex.ofWeights _ hq0' hq1')
    have h2 := hpstar (StdSimplex.ofWeights _ hp0' hp1')
    rw [coe_ofWeights] at h1 h2
    linarith
  have hge := rowValue_le_colValue M (fun i => pstar.nonneg i) (StdSimplex.total_of_fintype pstar)
    (fun j => qstar.nonneg j) (StdSimplex.total_of_fintype qstar)
  have heq : rowValue M qstar.weights = colValue M pstar.weights := by linarith
  refine ⟨qstar, pstar, hqstar, hpstar, heq, ?_, ?_⟩
  · linarith
  · linarith

end Cslib.MachineLearning.PolynomialWeights
