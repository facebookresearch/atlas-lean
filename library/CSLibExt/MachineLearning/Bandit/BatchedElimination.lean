/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SuccessiveElimination.Confidence
public import CSLibExt.MachineLearning.SuccessiveElimination.Phases
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Batched elimination

In clinical trials or experiments on many users, the rewards of a bandit problem arrive in
batches, and a strategy can look at its data only a few times. Here a strategy that looks at the
data $M$ times, with $M$ of order $\log \log n$ for a horizon $n$, has regret of order
$\sqrt{K n \log(K n)} \log \log n$ for $K$ arms with rewards in $[0, 1]$, the minimax order
$\sqrt{K n}$ up to logarithmic factors.

With $N = \lfloor n/K \rfloor$, the strategy fixes the sample sizes $n_0 = 0$ and
$n_j = \lceil N^{1 - 2^{-j}} \rceil$ for $j = 1, \dots, M$ (that is $\lceil \sqrt N \rceil$,
$\lceil N^{3/4} \rceil$, $\lceil N^{7/8} \rceil$, …). In batch $j$ every arm still active is
played until it has $n_j$ samples; then the strategy looks at the data and keeps the arms whose
empirical mean is less than $2\sqrt{\log(K n)/n_j}$ below that of every other active arm. After
batch $M$ it plays one active arm until the horizon. The sample sizes make every batch cost the
same, at most $8\sqrt{K n \log(K n)}$.

* `batched_elimination_regret`: the arms kept after batch $j$ depend only on the first $n_j$
  rewards of each arm, the numbers of plays add up to $n$, and the expected regret is at most
  $8 M \sqrt{K n \log(K n)} + 2\sqrt{K n} + 2$ whenever $\log_2 N \le 2^M$; this holds for
  $M = \lceil \log_2 \log_2 n \rceil$.

## Implementation notes

The rewards are given as reward stacks under the product law of `UCB.stackLaw`: entry `x m i` is
the `(m + 1)`-th reward of arm `i`, and the strategy is a function of the stacks. The arms kept
after each batch are the active sets of successive elimination
(`SuccessiveElimination.active`), with the empirical means after $n_j$ samples as estimates and
$\sqrt{\log(K n)/n_j}$ as radii, frozen after batch $M$. On the event where every estimate is
within its radius, an arm of largest mean stays active and an arm active after batch $j$ has gap
less than $4\sqrt{\log(K n)/n_j}$; by Hoeffding's inequality and a union bound the event fails
with probability at most $2 M/(K n^2)$. The sample sizes satisfy
$n_{j+1}^2 \le 4 N N^{1 - 2^{-j}} \le 4 N n_j$, because $2(1 - 2^{-j-1}) = 1 + (1 - 2^{-j})$; so
batch $j + 1$ costs at most $4 K \sqrt{\log(K n)/n_j}\, n_{j+1} \le 8\sqrt{K n \log(K n)}$. The
condition $\log_2 N \le 2^M$ gives $n_M \ge N/2$, which bounds the cost of the rounds after the
last batch in the same way. The plays are measurable because the active sets are determined by
finitely many comparisons of empirical means.

## References

* V. Perchet, P. Rigollet, S. Chassang and E. Snowberg, *Batched Bandit Problems*, Annals of
  Statistics 44 (2016) (not read; unverified).
* Z. Gao, Y. Han, Z. Ren and Z. Zhou, *Batched Multi-Armed Bandits Problem*, NeurIPS 2019 (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.BatchedElimination

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.SuccessiveElimination

variable {K n : ℕ}

-- The number of samples of each active arm after batch `j`: `0` for `j = 0`, and
-- `⌈N ^ (1 - 2^{-j})⌉` for `j ≥ 1`.
@[nolint docBlame]
noncomputable def sampleSize (N j : ℕ) : ℕ :=
  if j = 0 then 0 else ⌈(N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j)⌉₊

-- The estimate of arm `i` after `t` batches (frozen after batch `M`): the mean of the first
-- `n_{min t M}` rewards of arm `i`, with `N = n / K`.
@[nolint docBlame]
noncomputable def estimate (n M : ℕ) (x : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  UCB.empMean (fun m => x m i) (sampleSize (n / K) (min t M))

-- The radius after `t` batches (frozen after batch `M`): `√(log (K n) / n_{min t M})`.
@[nolint docBlame]
noncomputable def batchRadius (K n M t : ℕ) : ℝ :=
  √(Real.log (K * n) / sampleSize (n / K) (min t M))

-- The plays of arm `a` in the batches: batch `j + 1` (for `j < M`) plays every arm still active
-- after `j` batches `n_{j+1} - n_j` times.
@[nolint docBlame]
noncomputable def batchPlays (n M : ℕ) (x : ℕ → Fin K → ℝ) (a : Fin K) : ℕ :=
  ∑ j ∈ range M, if a ∈ active (estimate n M x) (batchRadius K n M) j then
    sampleSize (n / K) (j + 1) - sampleSize (n / K) j else 0

-- The arm played after the last batch: the smallest arm active after `M` batches (arm `0` if
-- there is none).
@[nolint docBlame]
noncomputable def lastArm [NeZero K] (n M : ℕ) (x : ℕ → Fin K → ℝ) : Fin K :=
  if h : (active (estimate n M x) (batchRadius K n M) M).Nonempty then
    (active (estimate n M x) (batchRadius K n M) M).min' h else 0

-- The total number of plays of arm `a` in `n` rounds: its plays in the batches, plus the
-- rounds left after the batches if it is the arm played after the last batch.
@[nolint docBlame]
noncomputable def plays [NeZero K] (n M : ℕ) (x : ℕ → Fin K → ℝ) (a : Fin K) : ℕ :=
  batchPlays n M x a + if a = lastArm n M x then n - ∑ j, batchPlays n M x j else 0

/-! ### Sample sizes -/

section SampleSize

variable {N : ℕ}

-- The exponent `1 - 2^{-j}` lies in `[0, 1]`.
private lemma exponent_mem (j : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

-- `1 ≤ N ^ a` for `N ≥ 1` and `a ≥ 0`.
private lemma one_le_rpow' (hN : 1 ≤ N) (j : ℕ) : 1 ≤ (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) :=
  Real.one_le_rpow (by exact_mod_cast hN) (exponent_mem j).1

-- The sample size is the ceiling of `N ^ (1 - 2^{-j})` for `j ≥ 1`.
private lemma sampleSize_of_pos {j : ℕ} (hj : j ≠ 0) :
    sampleSize N j = ⌈(N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j)⌉₊ := by
  simp [sampleSize, hj]

-- At least one sample after a batch.
private lemma one_le_sampleSize (hN : 1 ≤ N) {j : ℕ} (hj : j ≠ 0) : 1 ≤ sampleSize N j := by
  rw [sampleSize_of_pos hj, Nat.one_le_ceil_iff]
  linarith [one_le_rpow' hN j]

-- At most `N` samples.
private lemma sampleSize_le (hN : 1 ≤ N) (j : ℕ) : sampleSize N j ≤ N := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [sampleSize]
  rw [sampleSize_of_pos hj, Nat.ceil_le]
  calc (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (exponent_mem j).2
    _ = N := Real.rpow_one _

-- The sample sizes increase with the batch.
private lemma sampleSize_mono (hN : 1 ≤ N) : Monotone (sampleSize N) := by
  intro j j' hjj'
  rcases eq_or_ne j 0 with rfl | hj
  · simp [sampleSize]
  have hj' : j' ≠ 0 := by omega
  rw [sampleSize_of_pos hj, sampleSize_of_pos hj']
  refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_)
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hjj'
  linarith

-- `N ^ (1 - 2^{-j}) ≤ n_j` for `j ≥ 1`.
private lemma rpow_le_sampleSize {j : ℕ} (hj : j ≠ 0) :
    (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) ≤ sampleSize N j := by
  rw [sampleSize_of_pos hj]
  exact Nat.le_ceil _

-- The key inequality: `n_{j+1}² ≤ 4 N N ^ (1 - 2^{-j})`.
private lemma sq_sampleSize_succ_le (hN : 1 ≤ N) (j : ℕ) :
    (sampleSize N (j + 1) : ℝ) ^ 2 ≤ 4 * N * (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set a := (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) with ha
  have h1 : 1 ≤ a := one_le_rpow' hN (j + 1)
  have hle : (sampleSize N (j + 1) : ℝ) ≤ 2 * a := by
    rw [sampleSize_of_pos (Nat.succ_ne_zero j)]
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ a)
    linarith
  have hsq : a ^ 2 = N * (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) := by
    have e : (N : ℝ) * (N : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) =
        (N : ℝ) ^ ((1 : ℝ) + (1 - (1 / 2 : ℝ) ^ j)) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    rw [e, ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have h0 : (0 : ℝ) ≤ sampleSize N (j + 1) := Nat.cast_nonneg _
  nlinarith

-- With `log₂ N ≤ 2^M` and `M ≥ 1`, the last sample size is at least `N / 2`.
private lemma half_le_sampleSize (hN : 1 ≤ N) {M : ℕ} (hM : M ≠ 0)
    (hlog : Real.logb 2 N ≤ 2 ^ M) : (N : ℝ) / 2 ≤ sampleSize N M := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_trans ?_ (rpow_le_sampleSize hM)
  have hc : (N : ℝ) ^ ((1 / 2 : ℝ) ^ M) ≤ 2 := by
    have e : (N : ℝ) ^ ((1 / 2 : ℝ) ^ M) = (2 : ℝ) ^ (Real.logb 2 N * (1 / 2 : ℝ) ^ M) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN0]
    rw [e]
    calc (2 : ℝ) ^ (Real.logb 2 N * (1 / 2 : ℝ) ^ M) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h2 : (0 : ℝ) < 2 ^ M := by positivity
          have e2 : (1 / 2 : ℝ) ^ M = 1 / 2 ^ M := by rw [one_div_pow]
          rw [e2, mul_one_div, div_le_one h2]
          exact hlog
      _ = 2 := Real.rpow_one 2
  have hpos : 0 < (N : ℝ) ^ ((1 / 2 : ℝ) ^ M) := Real.rpow_pos_of_pos hN0 _
  rw [Real.rpow_sub hN0, Real.rpow_one]
  rw [div_le_div_iff₀ (by norm_num) hpos]
  nlinarith

end SampleSize

/-! ### The structure of the strategy -/

-- The active sets depend only on the estimates up to the current batch.
private lemma active_congr {q q' : ℕ → Fin K → ℝ} {r : ℕ → ℝ} :
    ∀ j, (∀ t ≤ j, q t = q' t) → active q r j = active q' r j
  | 0, _ => rfl
  | j + 1, h => by
    have ih := active_congr (r := r) j fun t ht => h t (by omega)
    rw [active_succ, active_succ, ih, h (j + 1) le_rfl]

-- The estimates up to batch `j ≤ M` depend only on the first `n_j` rewards of each arm.
private lemma estimate_congr [NeZero K] (hKn : K ≤ n) {M j : ℕ} {x y : ℕ → Fin K → ℝ}
    (hxy : ∀ m < sampleSize (n / K) j, ∀ i, x m i = y m i) :
    ∀ t ≤ j, estimate n M x t = estimate n M y t := by
  intro t ht
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  funext i
  have hle : sampleSize (n / K) (min t M) ≤ sampleSize (n / K) j :=
    sampleSize_mono hN ((min_le_left t M).trans ht)
  simp only [estimate, UCB.empMean]
  congr 1
  exact sum_congr rfl fun m hm => hxy m ((mem_range.1 hm).trans_le hle) i

-- The arms active after `j ≤ M` batches depend only on the first `n_j` rewards of each arm.
private lemma active_estimate_congr [NeZero K] (hKn : K ≤ n) {M j : ℕ} {x y : ℕ → Fin K → ℝ}
    (hxy : ∀ m < sampleSize (n / K) j, ∀ i, x m i = y m i) :
    ∀ t ≤ j, active (estimate n M x) (batchRadius K n M) t =
      active (estimate n M y) (batchRadius K n M) t := fun t ht =>
  active_congr t fun t' ht' => estimate_congr hKn hxy t' (ht'.trans ht)

-- The plays of an arm in the batches are at most `n_M`.
private lemma batchPlays_le [NeZero K] (hKn : K ≤ n) (M : ℕ) (x : ℕ → Fin K → ℝ) (i : Fin K) :
    batchPlays n M x i ≤ sampleSize (n / K) M := by
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  calc batchPlays n M x i
      ≤ ∑ j ∈ range M, (sampleSize (n / K) (j + 1) - sampleSize (n / K) j) :=
        sum_le_sum fun j _ => by split_ifs <;> simp
    _ = sampleSize (n / K) M := by
        rw [sum_range_tsub (sampleSize_mono hN)]
        simp [sampleSize]

-- All the plays in the batches fit in the horizon.
private lemma sum_batchPlays_le [NeZero K] (hKn : K ≤ n) (M : ℕ) (x : ℕ → Fin K → ℝ) :
    ∑ j, batchPlays n M x j ≤ n := by
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  calc ∑ j, batchPlays n M x j ≤ ∑ _j : Fin K, sampleSize (n / K) M :=
        sum_le_sum fun j _ => batchPlays_le hKn M x j
    _ ≤ ∑ _j : Fin K, n / K := sum_le_sum fun _ _ => sampleSize_le hN M
    _ = K * (n / K) := by simp
    _ ≤ n := Nat.mul_div_le n K

-- The plays of all arms add up to the horizon.
private lemma sum_plays [NeZero K] (hKn : K ≤ n) (M : ℕ) (x : ℕ → Fin K → ℝ) :
    ∑ i, plays n M x i = n := by
  simp only [plays, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have := sum_batchPlays_le hKn M x
  omega

-- Membership in the active sets is a measurable property of the reward stacks.
private lemma measurable_mem_active (n M : ℕ) :
    ∀ (t : ℕ) (i : Fin K),
      Measurable fun x : ℕ → Fin K → ℝ => i ∈ active (estimate n M x) (batchRadius K n M) t
  | 0, i => by simp only [active_zero, mem_univ]; exact measurable_const
  | t + 1, i => by
    simp only [mem_active_succ]
    refine (measurable_mem_active n M t i).and (Measurable.forall fun j =>
      (measurable_mem_active n M t j).imp ?_)
    exact measurableSet_setOfPred.1 (measurableSet_lt
      ((UCB.measurable_empMean_entry j _).sub (UCB.measurable_empMean_entry i _))
      measurable_const)

-- A natural number computed from the active sets up to batch `M` is a measurable function of
-- the reward stacks.
private lemma measurable_of_active (n M : ℕ) (F : (ℕ → Finset (Fin K)) → ℕ)
    (hF : ∀ A A' : ℕ → Finset (Fin K), (∀ t ≤ M, A t = A' t) → F A = F A') :
    Measurable fun x : ℕ → Fin K → ℝ => F (active (estimate n M x) (batchRadius K n M)) := by
  let V : (ℕ → Fin K → ℝ) → Fin (M + 1) → Finset (Fin K) :=
    fun x t => active (estimate n M x) (batchRadius K n M) t
  let E : (Fin (M + 1) → Finset (Fin K)) → ℕ → Finset (Fin K) :=
    fun B t => if ht : t < M + 1 then B ⟨t, ht⟩ else ∅
  have key : ∀ x, F (active (estimate n M x) (batchRadius K n M)) = F (E (V x)) := fun x =>
    hF _ _ fun t ht => by
      have htM : t < M + 1 := Nat.lt_succ_of_le ht
      simp only [E, V, dite_eq_left htM]
  refine measurable_to_countable' fun v => ?_
  have hset : (fun x => F (active (estimate n M x) (batchRadius K n M))) ⁻¹' {v} =
      ⋃ B : Fin (M + 1) → Finset (Fin K), {x | V x = B ∧ F (E B) = v} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, key]
    exact ⟨fun h => ⟨V x, rfl, h⟩, fun ⟨B, hB, h⟩ => hB ▸ h⟩
  rw [hset]
  refine MeasurableSet.iUnion fun B => measurableSet_setOfPred.2 (Measurable.and ?_
    measurable_const)
  have hV : (fun x => V x = B) = fun x => ∀ t : Fin (M + 1), ∀ i : Fin K,
      (i ∈ V x t ↔ i ∈ B t) := by
    funext x
    simp only [funext_iff, Finset.ext_iff]
  rw [hV]
  exact Measurable.forall fun t => Measurable.forall fun i =>
    (measurable_mem_active n M t i).iff measurable_const

-- The number of plays of an arm is a measurable function of the reward stacks.
private lemma measurable_plays [NeZero K] (n M : ℕ) (i : Fin K) :
    Measurable fun x : ℕ → Fin K → ℝ => plays n M x i := by
  let G : (ℕ → Finset (Fin K)) → Fin K → ℕ := fun A l => ∑ j ∈ range M,
    if l ∈ A j then sampleSize (n / K) (j + 1) - sampleSize (n / K) j else 0
  let L : (ℕ → Finset (Fin K)) → Fin K := fun A =>
    if h : (A M).Nonempty then (A M).min' h else 0
  let F : (ℕ → Finset (Fin K)) → ℕ := fun A =>
    G A i + if i = L A then n - ∑ l, G A l else 0
  have hF : ∀ A A' : ℕ → Finset (Fin K), (∀ t ≤ M, A t = A' t) → F A = F A' := by
    intro A A' h
    have hG : ∀ l, G A l = G A' l := fun l =>
      sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj).le]
    have hL : L A = L A' := by simp only [L, h M le_rfl]
    simp only [F, hG, hL]
  exact measurable_of_active n M F hF

/-! ### Deviations of the estimates -/

-- Hoeffding's inequality for the mean of the first `s` rewards of an arm.
private lemma measureReal_le_abs_empMean_sub {ν : StochasticBandit K}
    (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1) {s : ℕ} (hs : 0 < s) (i : Fin K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (UCB.stackLaw ν).real {x | ε ≤ |UCB.empMean (fun m => x m i) s - ν.mean i|} ≤
      2 * Real.exp (-2 * s * ε ^ 2) := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hm : ∀ m : ℕ, Measurable fun x : ℕ → Fin K → ℝ => x m i := fun m =>
    (measurable_pi_apply i).comp (measurable_pi_apply m)
  have hrange : ∀ m : Fin s, ∀ᵐ x ∂UCB.stackLaw ν, x m i ∈ Set.Icc (0 : ℝ) 1 := fun m => by
    have h := hν i
    rw [← map_stack_apply ν m i] at h
    exact ae_of_ae_map (hm m).aemeasurable h
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (iIndepFun_stack_fin ν s i) (fun m => (hm m).aemeasurable) hrange hε
  have havg : ∀ x : ℕ → Fin K → ℝ, (1 / s : ℝ) * ∑ m : Fin s, x m i -
      (1 / s : ℝ) * ∑ m : Fin s, ∫ y, y m i ∂UCB.stackLaw ν =
      UCB.empMean (fun m => x m i) s - ν.mean i := fun x => by
    simp only [integral_stack_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      UCB.empMean]
    rw [← Finset.sum_range (fun m => x m i)]
    field_simp
  have hset : {x : ℕ → Fin K → ℝ | ε ≤ |UCB.empMean (fun m => x m i) s - ν.mean i|} =
      {x | ε ≤ |(1 / s : ℝ) * ∑ m : Fin s, x m i -
        (1 / s : ℝ) * ∑ m : Fin s, ∫ y, y m i ∂UCB.stackLaw ν|} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, havg]
  rw [hset]
  refine hH.trans (le_of_eq ?_)
  congr 2
  ring

/-! ### Arithmetic of the batches -/

-- `a ≤ c √X` as soon as `a² ≤ c² X` and `c ≥ 0`.
private lemma le_mul_sqrt {a c X : ℝ} (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2 * X) : a ≤ c * √X := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.le_sqrt_of_sq_le h

-- `K N ≤ n` and `n ≤ 2 K N` for `N = n / K` and `n ≥ K ≥ 1`.
private lemma div_bounds [NeZero K] (hKn : K ≤ n) :
    (K : ℝ) * (n / K : ℕ) ≤ n ∧ (n : ℝ) ≤ 2 * K * (n / K : ℕ) := by
  have hK := NeZero.pos K
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff hK).2 hKn
  constructor
  · exact_mod_cast Nat.mul_div_le n K
  · have h1 := Nat.lt_mul_div_succ n hK
    have h2 : K * (n / K + 1) ≤ 2 * K * (n / K) := by nlinarith
    exact_mod_cast (h1.trans_le h2).le

-- The first batch costs at most `2 √(K n)`.
private lemma first_batch_le [NeZero K] (hKn : K ≤ n) :
    (K : ℝ) * sampleSize (n / K) 1 ≤ 2 * √(K * n) := by
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  have h := sq_sampleSize_succ_le hN 0
  simp only [pow_zero, sub_self, Real.rpow_zero, mul_one, zero_add] at h
  have hd := (div_bounds hKn).1
  refine le_mul_sqrt (by norm_num) ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (K : ℝ)),
    mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 4 * K)]

-- A later batch costs at most `8 √(K n log (K n))`.
private lemma middle_batch_le [NeZero K] (hKn : K ≤ n) {L : ℝ} (hL : 0 ≤ L) {j : ℕ}
    (hj : j ≠ 0) :
    K * (4 * √(L / sampleSize (n / K) j)) * sampleSize (n / K) (j + 1) ≤
      8 * √(K * n * L) := by
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  have hsq := sq_sampleSize_succ_le hN j
  have hr := rpow_le_sampleSize (N := n / K) hj
  have hs1 : (1 : ℝ) ≤ sampleSize (n / K) j := by exact_mod_cast one_le_sampleSize hN hj
  have hd := (div_bounds hKn).1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hN0 : (0 : ℝ) ≤ (n / K : ℕ) := Nat.cast_nonneg _
  have key : (sampleSize (n / K) (j + 1) : ℝ) ^ 2 ≤ 4 * (n / K : ℕ) * sampleSize (n / K) j :=
    hsq.trans (by gcongr)
  refine le_mul_sqrt (by norm_num) ?_
  have hpos : (0 : ℝ) < sampleSize (n / K) j := by linarith
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL hpos.le)]
  have e : (L / sampleSize (n / K) j) * (sampleSize (n / K) (j + 1) : ℝ) ^ 2 ≤
      L * (4 * (n / K : ℕ)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ 16 * (K : ℝ) ^ 2),
    mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 64 * K * L)]

-- The rounds after the last batch cost at most `8 √(K n log (K n))`.
private lemma last_phase_le [NeZero K] (hKn : K ≤ n) {L : ℝ} (hL : 0 ≤ L) {M : ℕ} (hM : M ≠ 0)
    (hlog : Real.logb 2 ((n / K : ℕ) : ℝ) ≤ 2 ^ M) :
    4 * √(L / sampleSize (n / K) M) * n ≤ 8 * √(K * n * L) := by
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  have hhalf := half_le_sampleSize hN hM hlog
  have hd := (div_bounds hKn).2
  have hs1 : (1 : ℝ) ≤ sampleSize (n / K) M := by exact_mod_cast one_le_sampleSize hN hM
  have hpos : (0 : ℝ) < sampleSize (n / K) M := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : (n : ℝ) ≤ 4 * K * sampleSize (n / K) M := by nlinarith
  refine le_mul_sqrt (by norm_num) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL hpos.le)]
  have e : (L / sampleSize (n / K) M) * (n : ℝ) ^ 2 ≤ L * (4 * K * n) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have : (n : ℝ) ^ 2 ≤ 4 * K * n * sampleSize (n / K) M := by nlinarith
    nlinarith
  nlinarith [e]

/-! ### The regret on the good event -/

-- On the event where every estimate is within its radius, the regret of the allocation is at
-- most `2 √(K n) + 8 M √(K n log (K n))`.
private lemma regret_le_of_band [NeZero K] (ν : StochasticBandit K)
    (hμ : ∀ i, ν.mean i ∈ Set.Icc (0 : ℝ) 1) (hKn : K ≤ n) (hn : 2 ≤ n) {M : ℕ} (hM : M ≠ 0)
    (hlog : Real.logb 2 ((n / K : ℕ) : ℝ) ≤ 2 ^ M) {x : ℕ → Fin K → ℝ}
    (hband : ∀ t, 0 < t → ∀ i, |estimate n M x t i - ν.mean i| < batchRadius K n M t) :
    ∑ i, (ν.maxMean - ν.mean i) * (plays n M x i : ℝ) ≤
      2 * √(K * n) + 8 * M * √(K * n * Real.log (K * n)) := by
  set L := Real.log (K * n) with hLdef
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast NeZero.one_le
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  set A := active (estimate n M x) (batchRadius K n M) with hA
  set Q := √(K * n * L) with hQ
  obtain ⟨b, hb⟩ := ν.exists_mean_eq_maxMean
  have hbest : ∀ j, ν.mean j ≤ ν.mean b := fun j => hb ▸ ν.mean_le_maxMean j
  have hgap : ∀ t, 0 < t → ∀ i ∈ A t, ν.maxMean - ν.mean i < 4 * batchRadius K n M t := by
    intro t ht i hi
    by_contra hc
    push Not at hc
    rw [← hb] at hc
    exact notMem_active_of_four_mul_le hbest hband ht hc hi
  have hΔ0 : ∀ i, 0 ≤ ν.maxMean - ν.mean i := fun i => sub_nonneg.2 (ν.mean_le_maxMean i)
  have hΔ1 : ∀ i, ν.maxMean - ν.mean i ≤ 1 := fun i => by
    rw [← hb]
    linarith [(hμ b).2, (hμ i).1]
  have hrad : ∀ t, t ≤ M → batchRadius K n M t = √(L / sampleSize (n / K) t) := fun t ht => by
    simp only [batchRadius, min_eq_left ht, hLdef]
  have hr0 : ∀ t, 0 ≤ batchRadius K n M t := fun t => Real.sqrt_nonneg _
  -- The plays, as real numbers.
  set d : ℕ → ℝ := fun j => ((sampleSize (n / K) (j + 1) - sampleSize (n / K) j : ℕ) : ℝ)
    with hd
  set S := ∑ l, batchPlays n M x l with hS
  have hplays : ∀ i, (plays n M x i : ℝ) = (∑ j ∈ range M, if i ∈ A j then d j else 0) +
      if i = lastArm n M x then ((n - S : ℕ) : ℝ) else 0 := fun i => by
    simp only [plays, batchPlays, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, hA, hd,
      hS]
  have hsplit : ∑ i, (ν.maxMean - ν.mean i) * (plays n M x i : ℝ) =
      ∑ j ∈ range M, ∑ i, (ν.maxMean - ν.mean i) * (if i ∈ A j then d j else 0) +
        (ν.maxMean - ν.mean (lastArm n M x)) * ((n - S : ℕ) : ℝ) := by
    simp_rw [hplays, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    simp [mul_ite]
  -- The first batch.
  have hfirst : ∑ i, (ν.maxMean - ν.mean i) * (if i ∈ A 0 then d 0 else 0) ≤ 2 * √(K * n) := by
    have hd0 : d 0 = sampleSize (n / K) 1 := by simp [hd, sampleSize]
    calc ∑ i, (ν.maxMean - ν.mean i) * (if i ∈ A 0 then d 0 else 0)
        ≤ ∑ _i : Fin K, (sampleSize (n / K) 1 : ℝ) := sum_le_sum fun i _ => by
          simp only [hA, active_zero, mem_univ, ↓reduceIte, hd0]
          have := hΔ1 i
          have h0 : (0 : ℝ) ≤ sampleSize (n / K) 1 := Nat.cast_nonneg _
          nlinarith
      _ = K * sampleSize (n / K) 1 := by simp
      _ ≤ 2 * √(K * n) := first_batch_le hKn
  -- A later batch.
  have hmid : ∀ j, j ≠ 0 → j < M →
      ∑ i, (ν.maxMean - ν.mean i) * (if i ∈ A j then d j else 0) ≤ 8 * Q := by
    intro j hj hjM
    have hdj : 0 ≤ d j ∧ d j ≤ sampleSize (n / K) (j + 1) :=
      ⟨Nat.cast_nonneg _, by simp only [hd]; exact_mod_cast Nat.sub_le _ _⟩
    calc ∑ i, (ν.maxMean - ν.mean i) * (if i ∈ A j then d j else 0)
        ≤ ∑ _i : Fin K, 4 * batchRadius K n M j * sampleSize (n / K) (j + 1) :=
          sum_le_sum fun i _ => by
            split_ifs with hi
            · have hg := (hgap j (Nat.pos_of_ne_zero hj) i hi).le
              have := hr0 j
              nlinarith [hΔ0 i]
            · have := hr0 j
              simp only [mul_zero]
              positivity
      _ = K * (4 * √(L / sampleSize (n / K) j)) * sampleSize (n / K) (j + 1) := by
          rw [hrad j hjM.le]
          simp
          ring
      _ ≤ 8 * Q := middle_batch_le hKn hL hj
  -- After the last batch.
  have hlast : (ν.maxMean - ν.mean (lastArm n M x)) * ((n - S : ℕ) : ℝ) ≤ 8 * Q := by
    have hne : (A M).Nonempty := ⟨b, mem_active_of_forall_le hbest hband M⟩
    have hmem : lastArm n M x ∈ A M := by
      simp only [lastArm, ← hA, hne, ↓reduceDIte]
      exact min'_mem _ _
    have hg := (hgap M (Nat.pos_of_ne_zero hM) _ hmem).le
    have hnS : ((n - S : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    have h0 : (0 : ℝ) ≤ ((n - S : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (ν.maxMean - ν.mean (lastArm n M x)) * ((n - S : ℕ) : ℝ)
        ≤ 4 * batchRadius K n M M * n := by
          have := hr0 M
          nlinarith [hΔ0 (lastArm n M x)]
      _ = 4 * √(L / sampleSize (n / K) M) * n := by rw [hrad M le_rfl]
      _ ≤ 8 * Q := last_phase_le hKn hL hM hlog
  -- The total.
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [hsplit, sum_range_succ']
  have hrest : ∑ j ∈ range M', ∑ i, (ν.maxMean - ν.mean i) *
      (if i ∈ A (j + 1) then d (j + 1) else 0) ≤ M' * (8 * Q) := by
    calc _ ≤ ∑ _j ∈ range M', 8 * Q := sum_le_sum fun j hj =>
          hmid (j + 1) (Nat.succ_ne_zero j) (by simp at hj; omega)
      _ = M' * (8 * Q) := by simp
  push_cast
  nlinarith [hfirst, hrest, hlast]

/-! ### The theorem -/

-- Rewards in `[0, 1]` have a mean in `[0, 1]`.
private lemma mean_mem_Icc (ν : StochasticBandit K) (i : Fin K)
    (h : ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1) : ν.mean i ∈ Set.Icc (0 : ℝ) 1 := by
  have hi : Integrable (fun y : ℝ => y) (ν.law i) := by
    apply (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [h] with y hy
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
  refine ⟨integral_nonneg_of_ae (h.mono fun _ hy => hy.1), ?_⟩
  calc ν.mean i ≤ ∫ _, (1 : ℝ) ∂ν.law i :=
        integral_mono_ae hi (integrable_const _) (h.mono fun _ hy => hy.2)
    _ = 1 := by simp

-- The plays depend only on the active sets up to batch `M`.
private lemma plays_congr [NeZero K] {M : ℕ} {x y : ℕ → Fin K → ℝ}
    (h : ∀ t ≤ M, active (estimate n M x) (batchRadius K n M) t =
      active (estimate n M y) (batchRadius K n M) t) (i : Fin K) :
    plays n M x i = plays n M y i := by
  have hb : ∀ l, batchPlays n M x l = batchPlays n M y l := fun l =>
    sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj).le]
  have hl : lastArm n M x = lastArm n M y := by simp only [lastArm, h M le_rfl]
  simp only [plays, hb, hl]

-- The estimates and radii after `t` batches are those after `min t M` batches.
private lemma estimate_min (M : ℕ) (x : ℕ → Fin K → ℝ) (t : ℕ) :
    estimate n M x t = estimate n M x (min t M) ∧
      batchRadius K n M t = batchRadius K n M (min t M) := by
  have h : min (min t M) M = min t M := min_eq_left (min_le_right t M)
  refine ⟨?_, ?_⟩
  · funext i
    simp only [estimate, h]
  · simp only [batchRadius, h]

-- With `M = ⌈log₂ log₂ n⌉` batches the condition `log₂ ⌊n/K⌋ ≤ 2^M` holds.
theorem logb_div_le_two_pow_ceil {K n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 ((n / K : ℕ) : ℝ) ≤ 2 ^ ⌈Real.logb 2 (Real.logb 2 n)⌉₊ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hn2
  have h1 : Real.logb 2 ((n / K : ℕ) : ℝ) ≤ Real.logb 2 n := by
    rcases Nat.eq_zero_or_pos (n / K) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      linarith
    · refine Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) ?_
      exact_mod_cast Nat.div_le_self n K
  have h2 : Real.logb 2 n = (2 : ℝ) ^ Real.logb 2 (Real.logb 2 n) :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  have h3 : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 n) ≤
      (2 : ℝ) ^ ((⌈Real.logb 2 (Real.logb 2 n)⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h3
  linarith

-- Without any batch, `n ≤ 3 K`, so the horizon is at most `2 √(K n)`.
private lemma le_two_mul_sqrt [NeZero K] (hlog : Real.logb 2 ((n / K : ℕ) : ℝ) ≤ 1) :
    (n : ℝ) ≤ 2 * √(K * n) := by
  have hN2 : n / K ≤ 2 := by
    by_contra hc
    have hc' : (3 : ℝ) ≤ ((n / K : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n / K)
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_one] at hlog
    linarith
  have hn3 : n ≤ 3 * K := by
    have h1 := Nat.lt_mul_div_succ n (NeZero.pos K)
    have h2 := Nat.mul_le_mul_left K (by omega : n / K + 1 ≤ 3)
    linarith
  have hn3R : (n : ℝ) ≤ 3 * K := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (n : ℝ) / 2 ≤ √(K * n) := Real.le_sqrt_of_sq_le (by
    nlinarith [mul_le_mul_of_nonneg_right hn3R hn0])
  linarith

/-- **Regret of batched elimination.** Let $K \ge 1$ arms have independent rewards with values in
$[0, 1]$ and means $\mu_1, \dots, \mu_K$, and let $\mu^* = \max_i \mu_i$. Let $n \ge K$ and
$n \ge 2$ be the horizon, $N = \lfloor n/K \rfloor$ and $L = \log(K n)$, and let $M \ge 0$ be a
number of batches with $\log_2 N \le 2^M$. The sample sizes are $n_0 = 0$ and
$n_j = \lceil N^{1 - 2^{-j}} \rceil$ for $j \ge 1$. The strategy keeps a set of active arms, all
arms at first. For $j = 1, \dots, M$, batch $j$ plays every active arm $n_j - n_{j-1}$ more times;
then the strategy looks at the data and keeps the active arms whose mean over their first $n_j$
rewards is less than $2\sqrt{L/n_j}$ below the mean over the first $n_j$ rewards of every other
active arm. After batch $M$ the smallest active arm is played in all the rounds left. Let $T_i$ be
the number of plays of arm $i$ in the $n$ rounds. Then:

1. the arms kept after batch $j \le M$ depend only on the first $n_j$ rewards of each arm, and
   the numbers of plays $T_1, \dots, T_K$ depend only on the first $n_M$ rewards of each arm: the
   strategy looks at the data $M$ times;
2. $T_1 + \dots + T_K = n$ for all rewards;
3. each $T_i$ is a measurable function of the rewards;
4. the expected regret satisfies
   $\sum_i (\mu^* - \mu_i)\, E[T_i] \le 8 M \sqrt{K n L} + 2\sqrt{K n} + 2$;
5. the condition $\log_2 N \le 2^M$ holds for $M = \lceil \log_2 \log_2 n \rceil$, so that number
   of looks at the data suffices.

Source: derived here. Background: V. Perchet, P. Rigollet, S. Chassang and E. Snowberg, *Batched
Bandit Problems*, Annals of Statistics 44 (2016) (not read; unverified); Z. Gao, Y. Han, Z. Ren and
Z. Zhou, *Batched Multi-Armed Bandits Problem*, NeurIPS 2019 (not read; unverified). -/
theorem batched_elimination_regret [NeZero K] (ν : StochasticBandit K)
    (hν : ∀ a, ∀ᵐ y ∂ν.law a, y ∈ Set.Icc (0 : ℝ) 1) {n M : ℕ} (hKn : K ≤ n) (hn : 2 ≤ n)
    (hlog : Real.logb 2 ((n / K : ℕ) : ℝ) ≤ 2 ^ M) :
    (∀ j ≤ M, ∀ x y : ℕ → Fin K → ℝ, (∀ m < sampleSize (n / K) j, ∀ a, x m a = y m a) →
      active (estimate n M x) (batchRadius K n M) j =
        active (estimate n M y) (batchRadius K n M) j) ∧
    (∀ x y : ℕ → Fin K → ℝ, (∀ m < sampleSize (n / K) M, ∀ a, x m a = y m a) →
      plays n M x = plays n M y) ∧
    (∀ x : ℕ → Fin K → ℝ, ∑ a, plays n M x a = n) ∧
    (∀ a : Fin K, Measurable fun x : ℕ → Fin K → ℝ => plays n M x a) ∧
    ∑ a, (ν.maxMean - ν.mean a) * ∫ x, (plays n M x a : ℝ) ∂UCB.stackLaw ν ≤
      8 * M * √(K * n * Real.log (K * n)) + 2 * √(K * n) + 2 ∧
    Real.logb 2 ((n / K : ℕ) : ℝ) ≤ 2 ^ ⌈Real.logb 2 (Real.logb 2 n)⌉₊ := by
  refine ⟨fun j _ x y hxy => active_estimate_congr hKn hxy j le_rfl,
    fun x y hxy => funext (plays_congr (active_estimate_congr hKn hxy)),
    sum_plays hKn M, measurable_plays n M, ?_, logb_div_le_two_pow_ceil hn⟩
  set P := UCB.stackLaw ν with hP
  set L := Real.log (K * n) with hLdef
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast NeZero.one_le
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hKn2 : (2 : ℝ) ≤ K * n := by nlinarith
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hN : 1 ≤ n / K := (Nat.one_le_div_iff (NeZero.pos K)).2 hKn
  have hμ := fun i => mean_mem_Icc ν i (hν i)
  have hΔ0 : ∀ i, 0 ≤ ν.maxMean - ν.mean i := fun i => sub_nonneg.2 (ν.mean_le_maxMean i)
  have hΔ1 : ∀ i, ν.maxMean - ν.mean i ≤ 1 := fun i => by
    obtain ⟨b, hb⟩ := ν.exists_mean_eq_maxMean
    rw [← hb]
    linarith [(hμ b).2, (hμ i).1]
  -- The plays are integrable and bounded by the horizon.
  have hmeas : ∀ i : Fin K, Measurable fun x : ℕ → Fin K → ℝ => (plays n M x i : ℝ) := fun i =>
    measurable_from_nat.comp (measurable_plays n M i)
  have hle : ∀ (x : ℕ → Fin K → ℝ) (i : Fin K), (plays n M x i : ℝ) ≤ n := fun x i => by
    have := single_le_sum (f := fun l => plays n M x l) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [sum_plays hKn M x] at this
    exact_mod_cast this
  have hint : ∀ i : Fin K, Integrable (fun x => (plays n M x i : ℝ)) P := fun i =>
    Integrable.of_bound (hmeas i).aestronglyMeasurable n (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hle x i)
  set R : (ℕ → Fin K → ℝ) → ℝ := fun x => ∑ i, (ν.maxMean - ν.mean i) * (plays n M x i : ℝ)
    with hR
  have hRint : Integrable R P := integrable_finsetSum _ fun i _ => (hint i).const_mul _
  have hlhs : ∑ i, (ν.maxMean - ν.mean i) * ∫ x, (plays n M x i : ℝ) ∂P = ∫ x, R x ∂P := by
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    simp_rw [integral_const_mul]
  have hRn : ∀ x : ℕ → Fin K → ℝ, R x ≤ n := fun x => by
    calc R x ≤ ∑ i, (plays n M x i : ℝ) := sum_le_sum fun i _ => by
          have := hΔ1 i
          have := hΔ0 i
          have h0 : (0 : ℝ) ≤ plays n M x i := Nat.cast_nonneg _
          nlinarith
      _ = n := by exact_mod_cast sum_plays hKn M x
  have hEn : ∫ x, R x ∂P ≤ n := by
    calc ∫ x, R x ∂P ≤ ∫ _x, (n : ℝ) ∂P := integral_mono hRint (integrable_const _) hRn
      _ = n := by simp
  -- Without any batch the regret is at most the horizon.
  rcases Nat.eq_zero_or_pos M with hM00 | hMpos
  · rw [hM00, pow_zero] at hlog
    have h1 := le_two_mul_sqrt hlog
    have h2 : 0 ≤ 8 * (M : ℝ) * √(K * n * L) := by positivity
    rw [hlhs]
    linarith
  have hM0 : M ≠ 0 := hMpos.ne'
  -- The bad event and its probability.
  set U : Set (ℕ → Fin K → ℝ) := ⋃ j ∈ range M, ⋃ i : Fin K,
    {x | batchRadius K n M (j + 1) ≤ |estimate n M x (j + 1) i - ν.mean i|} with hU
  have hUm : MeasurableSet U := by
    refine Finset.measurableSet_biUnion _ fun j _ => MeasurableSet.iUnion fun i => ?_
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((UCB.measurable_empMean_entry i _).sub_const _))
  have hPU : P.real U ≤ M * (K * (2 * ((K * n : ℝ) ^ 2)⁻¹)) := by
    calc P.real U ≤ ∑ j ∈ range M, P.real (⋃ i : Fin K,
          {x | batchRadius K n M (j + 1) ≤ |estimate n M x (j + 1) i - ν.mean i|}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ range M, (K * (2 * ((K * n : ℝ) ^ 2)⁻¹)) := sum_le_sum fun j hj => by
          refine (measureReal_iUnion_fintype_le _).trans ?_
          calc _ ≤ ∑ _i : Fin K, 2 * ((K * n : ℝ) ^ 2)⁻¹ := sum_le_sum fun i _ => by
                set s := sampleSize (n / K) (min (j + 1) M) with hs
                have hs1 : 1 ≤ s := one_le_sampleSize hN (by omega)
                have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
                have h := measureReal_le_abs_empMean_sub hν (s := s) (by omega) i
                  (Real.sqrt_nonneg (L / s))
                have e : -2 * (s : ℝ) * √(L / s) ^ 2 = -(2 * L) := by
                  rw [Real.sq_sqrt (div_nonneg hL hsR.le)]
                  field_simp
                have e2 : Real.exp (-(2 * L)) = ((K * n : ℝ) ^ 2)⁻¹ := by
                  rw [Real.exp_neg, show 2 * L = Real.log ((K * n : ℝ) ^ 2) by
                    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
                rw [e, e2] at h
                exact h
            _ = K * (2 * ((K * n : ℝ) ^ 2)⁻¹) := by simp
      _ = M * (K * (2 * ((K * n : ℝ) ^ 2)⁻¹)) := by simp
  -- The regret off the bad event.
  set B := 2 * √(K * n) + 8 * M * √(K * n * L) with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ x : ℕ → Fin K → ℝ, R x ≤ B + n * U.indicator 1 x := fun x => by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      linarith [hRn x]
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      refine regret_le_of_band ν hμ hKn hn hM0 hlog fun t ht i => ?_
      obtain ⟨e1, e2⟩ := estimate_min (n := n) M x t
      rw [e1, e2]
      obtain ⟨j, hj⟩ : ∃ j, min t M = j + 1 := ⟨min t M - 1, by omega⟩
      rw [hj]
      have hjM : j ∈ range M := mem_range.2 (by omega)
      simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hx
      exact hx j hjM i
  have hi1 : Integrable (U.indicator (1 : (ℕ → Fin K → ℝ) → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hUm
  have hint2 : Integrable (fun x => B + n * U.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x) P :=
    (integrable_const B).add (hi1.const_mul (n : ℝ))
  have hE : ∫ x, R x ∂P ≤ B + n * P.real U := by
    calc ∫ x, R x ∂P ≤ ∫ x, (B + n * U.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x) ∂P :=
          integral_mono hRint hint2 hpt
      _ = B + n * P.real U := by
          rw [integral_add (integrable_const B) (hi1.const_mul (n : ℝ)), integral_const_mul,
            integral_indicator_one hUm, integral_const, probReal_univ, one_smul]
  rw [hlhs]
  rcases le_or_gt (M : ℝ) (K * n) with hMK | hMK
  · have hbad : (n : ℝ) * P.real U ≤ 2 := by
      have hpos : (0 : ℝ) < K * n := by linarith
      calc (n : ℝ) * P.real U ≤ n * (M * (K * (2 * ((K * n : ℝ) ^ 2)⁻¹))) :=
            mul_le_mul_of_nonneg_left hPU (Nat.cast_nonneg n)
        _ = 2 * (M / (K * n)) := by
            field_simp
        _ ≤ 2 * 1 := by gcongr; exact (div_le_one hpos).2 hMK
        _ = 2 := by ring
    have : ∫ x, R x ∂P ≤ B + 2 := hE.trans (by linarith)
    linarith
  · have hQ : 1 ≤ √(K * n * L) := by
      have hlog2 : (1 / 2 : ℝ) ≤ L := by
        have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < K * n)
        have : ((K : ℝ) * n)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        linarith
      rw [Real.one_le_sqrt]
      nlinarith
    have hnM : (n : ℝ) ≤ M := by nlinarith
    have : (n : ℝ) ≤ 8 * M * √(K * n * L) := by
      have hM1 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have h2 : 0 ≤ 2 * √(K * n) := by positivity
    linarith

end Cslib.MachineLearning.Bandit.BatchedElimination
