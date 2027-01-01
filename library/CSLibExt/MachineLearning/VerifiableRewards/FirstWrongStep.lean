/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BPPAmplification
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Fintype.Vector

/-!
# How many checks find the first wrong step of a solution?

A solution has $H$ steps. A verifier can say whether the first $k$ steps are all right. How many
checks find the first wrong step, or that there is none, in the worst case? What if the verifier
errs?

The unknown is the number $v \in \{0, \dots, H\}$ of right steps before the first wrong one
($v = H$ when all are right), and a check at $k$ answers whether $k \le v$. A strategy with $m$
checks chooses each question from the previous answers and its guess from all of them. Bisection,
which halves an interval containing $v$ at each check, finds $v$ with $\lceil \log_2(H + 1) \rceil$
checks for every $v \le H$, and a strategy with $m$ checks that is right for every $v \le H$ has
$H + 1 \le 2^m$. When, for every check and every question at most $H$, the verifier is wrong with
probability at most $\delta$, with no condition on the dependence between checks, bisection fails
with probability at most $\lceil \log_2(H + 1) \rceil \delta$. When each answer is the majority of
$r$ independent votes, each wrong with probability at most $q < 1/2$, this is at most
$\lceil \log_2(H + 1) \rceil e^{-2r(1/2 - q)^2}$.

## Main results

* `first_wrong_step_calls`: bisection is right with $\lceil \log_2(H + 1) \rceil$ checks, and no
  strategy is right for every $v$ with fewer.
* `noisy_first_wrong_step`: the error probability with a verifier that errs, and with majorities of
  votes.

## Implementation notes

A strategy (`Strategy`) is a pair of functions: the next question from the list of the answers so
far, and the guess from the list of all the answers. The answers of a run (`answers`) are defined
for an oracle that takes the number of the check and the question, so that a random verifier can
answer each check afresh; the exact verifier is `truth`, and bisection is `bisection`, with the step
`bisectStep`.

* After $n$ exact answers, the interval of bisection contains $v$, is contained in $[0, H]$, and its
  width times $2^n$ is at most $H$, since the question $\lfloor (\ell + h + 1)/2 \rfloor$ at least
  halves the width. With $2^m \ge H + 1$ checks the width is $0$.
* The answers of a strategy that is right for every $v \le H$ determine $v$, so $v \mapsto$ the
  answers is injective from a set of $H + 1$ elements into the $2^m$ lists of $m$ Boolean answers.
* If the random answers agree with the exact ones at the questions of the exact run, which do not
  depend on the randomness, the run is the exact run. So a wrong guess implies an error at one of
  $m$ fixed pairs of a check and a question, and the union bound gives $m \delta$.
* A wrong majority of $r$ votes has at least $r/2$ wrong votes, so the average of the indicators of
  the wrong votes exceeds its mean, at most $q$, by at least $1/2 - q$; Hoeffding's inequality
  bounds the probability by $e^{-2r(1/2 - q)^2}$.

## References

* D. E. Knuth, *The Art of Computer Programming*, volume 3, *Sorting and Searching*, Addison-Wesley
  (1973) (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.FirstWrongStep

open Finset MeasureTheory ProbabilityTheory

/-! ### Strategies -/

-- An adaptive strategy: the next question from the answers so far, and the guess from all the
-- answers.
@[nolint docBlame]
structure Strategy where
  /-- The next question, from the answers so far. -/
  query : List Bool → ℕ
  /-- The guess, from all the answers. -/
  guess : List Bool → ℕ

-- The answers to the first `n` calls of `S`, when the call number `j` with the question `k` is
-- answered by `o j k`.
@[nolint docBlame]
def answers (S : Strategy) (o : ℕ → ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => answers S o n ++ [o n (S.query (answers S o n))]

-- The exact verifier when the first `v` steps are right: the question `k` gets the answer
-- whether `k ≤ v`.
@[nolint docBlame]
def truth (v : ℕ) : ℕ → ℕ → Bool :=
  fun _ k => decide (k ≤ v)

-- One step of bisection on the interval `[lo, hi]`: the question is `k = (lo + hi + 1) / 2`, the
-- answer yes gives `[k, hi]` and the answer no gives `[lo, k - 1]`.
@[nolint docBlame]
def bisectStep (I : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then ((I.1 + I.2 + 1) / 2, I.2) else (I.1, (I.1 + I.2 + 1) / 2 - 1)

-- Bisection from the interval `[0, H]`: ask the middle of the current interval, guess its left
-- end.
@[nolint docBlame]
def bisection (H : ℕ) : Strategy where
  query h := let I := h.foldl bisectStep (0, H); (I.1 + I.2 + 1) / 2
  guess h := (h.foldl bisectStep (0, H)).1

/-! ### Bisection is right -/

private theorem answers_length (S : Strategy) (o : ℕ → ℕ → Bool) (n : ℕ) :
    (answers S o n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [answers, ih]

-- After `n` exact answers, the interval contains `v` and its width times `2 ^ n` is at most `H`.
private theorem bisection_invariant {H v : ℕ} (hv : v ≤ H) (n : ℕ) :
    let I := (answers (bisection H) (truth v) n).foldl bisectStep (0, H)
    I.1 ≤ v ∧ v ≤ I.2 ∧ I.2 ≤ H ∧ (I.2 - I.1) * 2 ^ n ≤ H := by
  induction n with
  | zero => simp [answers, hv]
  | succ n ih =>
    simp only [answers, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h4, h3⟩ := ih
    set I := (answers (bisection H) (truth v) n).foldl bisectStep (0, H)
    have hq : (bisection H).query (answers (bisection H) (truth v) n) = (I.1 + I.2 + 1) / 2 := rfl
    rw [hq]
    simp only [truth, bisectStep]
    by_cases hk : (I.1 + I.2 + 1) / 2 ≤ v
    · have hb : decide ((I.1 + I.2 + 1) / 2 ≤ v) = true := decide_eq_true hk
      simp only [hb, ↓reduceIte]
      refine ⟨hk, h2, h4, ?_⟩
      have : (I.2 - (I.1 + I.2 + 1) / 2) * 2 ≤ I.2 - I.1 := by omega
      calc (I.2 - (I.1 + I.2 + 1) / 2) * 2 ^ (n + 1)
          = (I.2 - (I.1 + I.2 + 1) / 2) * 2 * 2 ^ n := by ring
        _ ≤ (I.2 - I.1) * 2 ^ n := Nat.mul_le_mul_right _ this
        _ ≤ H := h3
    · have hb : decide ((I.1 + I.2 + 1) / 2 ≤ v) = false := decide_eq_false hk
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨h1, by omega, by omega, ?_⟩
      have : ((I.1 + I.2 + 1) / 2 - 1 - I.1) * 2 ≤ I.2 - I.1 := by omega
      calc ((I.1 + I.2 + 1) / 2 - 1 - I.1) * 2 ^ (n + 1)
          = ((I.1 + I.2 + 1) / 2 - 1 - I.1) * 2 * 2 ^ n := by ring
        _ ≤ (I.2 - I.1) * 2 ^ n := Nat.mul_le_mul_right _ this
        _ ≤ H := h3

private theorem bisection_correct {H v : ℕ} (hv : v ≤ H) :
    (bisection H).guess (answers (bisection H) (truth v) (Nat.clog 2 (H + 1))) = v := by
  obtain ⟨h1, h2, -, h3⟩ := bisection_invariant hv (Nat.clog 2 (H + 1))
  have hpow : H + 1 ≤ 2 ^ Nat.clog 2 (H + 1) := Nat.le_pow_clog (by norm_num) _
  set I := (answers (bisection H) (truth v) (Nat.clog 2 (H + 1))).foldl bisectStep (0, H)
  have hw : I.2 - I.1 = 0 := by
    by_contra hne
    have : 2 ^ Nat.clog 2 (H + 1) ≤ (I.2 - I.1) * 2 ^ Nat.clog 2 (H + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  change I.1 = v
  omega

/-! ### Fewer calls do not suffice -/

-- A strategy right for every `v ≤ H` with `m` calls gives an injection into the answers.
private theorem card_le_of_correct (S : Strategy) {H m : ℕ}
    (h : ∀ v, v ≤ H → S.guess (answers S (truth v) m) = v) : H + 1 ≤ 2 ^ m := by
  let f : Fin (H + 1) → List.Vector Bool m := fun v =>
    ⟨answers S (truth v) m, answers_length S _ m⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hab' : answers S (truth a) m = answers S (truth b) m := congrArg Subtype.val hab
    have ha := h a (Nat.lt_succ_iff.mp a.2)
    have hb := h b (Nat.lt_succ_iff.mp b.2)
    rw [hab'] at ha
    exact Fin.ext (ha.symm.trans hb)
  have := Fintype.card_le_of_injective f hf
  simpa [card_vector] using this

-- The questions of the exact run of bisection are at most `H`.
private theorem bisection_query_le {H v : ℕ} (hv : v ≤ H) (n : ℕ) :
    (bisection H).query (answers (bisection H) (truth v) n) ≤ H := by
  obtain ⟨h1, h2, h4, -⟩ := bisection_invariant hv n
  set I := (answers (bisection H) (truth v) n).foldl bisectStep (0, H)
  have hq : (bisection H).query (answers (bisection H) (truth v) n) = (I.1 + I.2 + 1) / 2 := rfl
  rw [hq]
  omega

/-! ### A verifier that errs -/

-- If the oracle agrees with the truth at the questions of the exact run, the answers are those of
-- the exact run.
private theorem answers_eq_of_agree (S : Strategy) (v : ℕ) (o : ℕ → ℕ → Bool) (n : ℕ)
    (h : ∀ j < n, o j (S.query (answers S (truth v) j)) =
      truth v j (S.query (answers S (truth v) j))) :
    answers S o n = answers S (truth v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    simp only [answers, ih', h n (Nat.lt_succ_self n)]

-- The union bound: some of `m` events of probability at most `δ` happens with probability at most
-- `m δ`.
private theorem measureReal_iUnion_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (m : ℕ)
    (E : ℕ → Set Ω) {δ : ℝ} (hE : ∀ j < m, μ.real (E j) ≤ δ) :
    μ.real (⋃ j ∈ range m, E j) ≤ m * δ := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ j ∈ range m, μ.real (E j) ≤ ∑ _j ∈ range m, δ :=
        sum_le_sum fun j hj => hE j (mem_range.mp hj)
    _ = m * δ := by rw [sum_const, card_range, nsmul_eq_mul]

-- With an oracle wrong with probability at most `δ` at each call and each question at most `H`,
-- bisection errs with probability at most `⌈log₂ (H + 1)⌉ δ`.
private theorem noisy_bisection {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H v : ℕ} (hv : v ≤ H) (O : Ω → ℕ → ℕ → Bool) {δ : ℝ}
    (hO : ∀ j, ∀ k ≤ H, μ.real {ω | O ω j k ≠ decide (k ≤ v)} ≤ δ) :
    μ.real {ω | (bisection H).guess (answers (bisection H) (O ω) (Nat.clog 2 (H + 1))) ≠ v} ≤
      Nat.clog 2 (H + 1) * δ := by
  set m := Nat.clog 2 (H + 1)
  set k : ℕ → ℕ := fun j => (bisection H).query (answers (bisection H) (truth v) j)
  have hsub : {ω | (bisection H).guess (answers (bisection H) (O ω) m) ≠ v} ⊆
      ⋃ j ∈ range m, {ω | O ω j (k j) ≠ decide (k j ≤ v)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_range, not_exists, not_not] at hnot
    have heq := answers_eq_of_agree (bisection H) v (O ω) m fun j hj => hnot j hj
    rw [Set.mem_ofPred_eq, heq, bisection_correct hv] at hω
    exact hω rfl
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact measureReal_iUnion_le m _ fun j _ => hO j (k j) (bisection_query_le hv j)

open Cslib.Complexity.BPPAmplification in
-- A wrong majority of `r` votes has at least `r / 2` wrong votes.
private theorem half_le_wrong_of_majority_ne {r : ℕ} (v : Fin r → Bool) {b : Bool}
    (h : majority v ≠ b) : (r : ℝ) / 2 ≤ ∑ i, (if v i ≠ b then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have hsplit := univ.card_filter_add_card_filter_not (fun i => v i = true)
  rw [card_univ, Fintype.card_fin] at hsplit
  unfold majority at h
  cases b with
  | true =>
    have hT : (univ.filter fun i => v i = true).card ≤ r / 2 := by
      by_contra hc
      exact h (decide_eq_true (Nat.lt_of_not_ge hc))
    have hf : (univ.filter fun i => v i ≠ true) = univ.filter fun i => ¬ v i = true := rfl
    rw [hf]
    have h2 : r ≤ 2 * (univ.filter fun i => ¬ v i = true).card := by omega
    have h3 : (r : ℝ) ≤ 2 * ((univ.filter fun i => ¬ v i = true).card : ℝ) := by exact_mod_cast h2
    linarith
  | false =>
    have hT : r / 2 < (univ.filter fun i => v i = true).card := by
      by_contra hc
      exact h (decide_eq_false hc)
    have hf : (univ.filter fun i => v i ≠ false) = univ.filter fun i => v i = true := by
      ext i
      simp
    rw [hf]
    have h2 : r ≤ 2 * (univ.filter fun i => v i = true).card := by omega
    have h3 : (r : ℝ) ≤ 2 * ((univ.filter fun i => v i = true).card : ℝ) := by exact_mod_cast h2
    linarith

open Cslib.Complexity.BPPAmplification in
-- A majority of `r` independent votes, each wrong with probability at most `q < 1/2`, is wrong
-- with probability at most `exp (-2 r (1/2 - q)²)`.
private theorem majority_wrong_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ} (V : Ω → Fin r → Bool) (b : Bool) {q : ℝ} (hq : q < 1 / 2)
    (hmeas : ∀ i, Measurable fun ω => V ω i) (hind : iIndepFun (fun i ω => V ω i) μ)
    (herr : ∀ i, μ.real {ω | V ω i ≠ b} ≤ q) :
    μ.real {ω | majority (V ω) ≠ b} ≤ Real.exp (-2 * r * (1 / 2 - q) ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, Real.exp_zero]
    exact measureReal_le_one
  set Z : Fin r → Ω → ℝ := fun i ω => if V ω i ≠ b then 1 else 0 with hZ
  have hZind : iIndepFun Z μ :=
    hind.comp (fun _ x => if x ≠ b then (1 : ℝ) else 0) fun _ => measurable_of_countable _
  have hZmeas : ∀ i, AEMeasurable (Z i) μ := fun i =>
    ((measurable_of_countable (fun x : Bool => if x ≠ b then (1 : ℝ) else 0)).comp
      (hmeas i)).aemeasurable
  have hZrange : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by
      simp only [hZ]
      split_ifs <;> simp
  have hmean : ∀ i, μ[Z i] ≤ q := by
    intro i
    have hset : MeasurableSet {ω | V ω i ≠ b} :=
      (hmeas i) (measurableSet_singleton b).compl
    have heq : Z i = Set.indicator {ω | V ω i ≠ b} 1 := by
      ext ω
      simp [hZ, Set.indicator_apply]
    rw [heq, integral_indicator_one hset]
    exact herr i
  have ht : 0 ≤ 1 / 2 - q := by linarith
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hZind hZmeas
    hZrange ht
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : {ω | majority (V ω) ≠ b} ⊆
      {ω | 1 / 2 - q ≤ (1 / r : ℝ) * ∑ i, Z i ω - (1 / r : ℝ) * ∑ i, μ[Z i]} := by
    intro ω hω
    have h1 : (r : ℝ) / 2 ≤ ∑ i, Z i ω := half_le_wrong_of_majority_ne (V ω) hω
    have h2 : ∑ i, μ[Z i] ≤ r * q := by
      calc ∑ i, μ[Z i] ≤ ∑ _i : Fin r, q := sum_le_sum fun i _ => hmean i
        _ = r * q := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (1 / 2 : ℝ) ≤ (1 / r : ℝ) * ∑ i, Z i ω := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr']
      linarith
    have h4 : (1 / r : ℝ) * ∑ i, μ[Z i] ≤ q := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hr']
      linarith
    simp only [Set.mem_ofPred_eq]
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (h.trans_eq ?_)
  congr 1
  ring

/-! ### The theorems -/

/-- **Bisection finds the first wrong step of a solution of $H$ steps with
$\lceil \log_2(H + 1) \rceil$ checks, and no strategy with fewer checks finds it for every
solution.** A solution has $H$ steps, of which the first $v$ are right and, if $v < H$, the step
$v + 1$ is wrong; the number $v \in \{0, \dots, H\}$ is unknown. A check asks, for a number $k$,
whether the first $k$ steps are all right, and its exact answer is yes when $k \le v$ and no
otherwise; the question $k = 0$ always has the answer yes. A strategy with $m$ checks chooses each
question from the answers to the previous checks, and its guess from the $m$ answers. Bisection
keeps an interval $[\ell, h]$, starting from $[0, H]$: it asks
$k = \lfloor (\ell + h + 1)/2 \rfloor$, goes to $[k, h]$ after the answer yes and to
$[\ell, k - 1]$ after the answer no, and guesses $\ell$. It asks $k = 0$ only when the interval is
the single point $0$. Then, for every $H$:

1. with exact answers, bisection with $\lceil \log_2(H + 1) \rceil$ checks guesses $v$, for every
   $v \in \{0, \dots, H\}$;
2. every strategy with $m$ checks whose guess with exact answers is $v$ for every
   $v \in \{0, \dots, H\}$ has $H + 1 \le 2^m$, so $m \ge \lceil \log_2(H + 1) \rceil$.

So, in the worst case over $v$, $\lceil \log_2(H + 1) \rceil$ checks are enough, and no strategy
with fewer checks is right for every $v$.

Source: derived here. Background: D. E. Knuth, *The Art of Computer Programming*, volume 3, *Sorting
and Searching*, Addison-Wesley (1973) (not read; unverified). -/
theorem first_wrong_step_calls (H : ℕ) :
    (∀ v, v ≤ H →
      (bisection H).guess (answers (bisection H) (truth v) (Nat.clog 2 (H + 1))) = v) ∧
    ∀ (S : Strategy) (m : ℕ), (∀ v, v ≤ H → S.guess (answers S (truth v) m) = v) →
      H + 1 ≤ 2 ^ m ∧ Nat.clog 2 (H + 1) ≤ m := by
  refine ⟨fun v hv => bisection_correct hv, fun S m h => ?_⟩
  have h1 := card_le_of_correct S h
  exact ⟨h1, (Nat.clog_le_iff_le_pow (by norm_num)).mpr h1⟩

open Cslib.Complexity.BPPAmplification in
/-- **With a verifier that errs, bisection fails with probability at most
$\lceil \log_2(H + 1) \rceil$ times the error probability of one check.** A solution has $H$ steps,
of which the first $v$ are right and, if $v < H$, the step $v + 1$ is wrong; the number
$v \in \{0, \dots, H\}$ is unknown. A check asks, for a number $k$, whether the first $k$ steps are
all right, and its exact answer is yes when $k \le v$ and no otherwise; the question $k = 0$ always
has the answer yes. A strategy with $m$ checks chooses each question from the answers to the
previous checks, and its guess from the $m$ answers. Bisection keeps an interval $[\ell, h]$,
starting from $[0, H]$: it asks $k = \lfloor (\ell + h + 1)/2 \rfloor$, goes to $[k, h]$ after the
answer yes and to $[\ell, k - 1]$ after the answer no, and guesses $\ell$. It asks $k = 0$ only
when the interval is the single point $0$. Let $v \le H$, let $m = \lceil \log_2(H + 1) \rceil$,
and let bisection with $m$ checks be run with random answers on a probability space: the check
number $j$ with the question $k$ gets a random answer. Then:

1. if, for every check $j$ and every question $k \le H$, the answer is wrong with probability at
   most $\delta$, then the guess is not $v$ with probability at most $m \delta$; nothing is assumed
   on the dependence between the answers of different checks;
2. if, for every check $j$ and every question $k \le H$, the answer is the majority of $r$ votes
   (yes when more than $r/2$ votes say yes), which are measurable, independent, and each wrong with
   probability at most $q < 1/2$, then the guess is not $v$ with probability at most
   $m e^{-2r(1/2 - q)^2}$.

Source: derived here. Background: D. E. Knuth, *The Art of Computer Programming*, volume 3, *Sorting
and Searching*, Addison-Wesley (1973) (not read; unverified). -/
theorem noisy_first_wrong_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H v : ℕ} (hv : v ≤ H) :
    (∀ (O : Ω → ℕ → ℕ → Bool) (δ : ℝ),
      (∀ j, ∀ k ≤ H, μ.real {ω | O ω j k ≠ decide (k ≤ v)} ≤ δ) →
      μ.real {ω | (bisection H).guess (answers (bisection H) (O ω) (Nat.clog 2 (H + 1))) ≠ v} ≤
        Nat.clog 2 (H + 1) * δ) ∧
    (∀ {r : ℕ} (R : Ω → ℕ → ℕ → Fin r → Bool) {q : ℝ}, q < 1 / 2 →
      (∀ j, ∀ k ≤ H, ∀ i, Measurable fun ω => R ω j k i) →
      (∀ j, ∀ k ≤ H, iIndepFun (fun i ω => R ω j k i) μ) →
      (∀ j, ∀ k ≤ H, ∀ i, μ.real {ω | R ω j k i ≠ decide (k ≤ v)} ≤ q) →
      μ.real {ω | (bisection H).guess (answers (bisection H)
          (fun j k => majority (R ω j k)) (Nat.clog 2 (H + 1))) ≠ v} ≤
        Nat.clog 2 (H + 1) * Real.exp (-2 * r * (1 / 2 - q) ^ 2)) := by
  refine ⟨fun O δ hO => noisy_bisection hv O hO, ?_⟩
  intro r R q hq hmeas hind herr
  exact noisy_bisection hv (fun ω j k => majority (R ω j k)) fun j k hk =>
    majority_wrong_le (fun ω => R ω j k) _ hq (hmeas j k hk) (hind j k hk) (herr j k hk)

end Cslib.MachineLearning.VerifiableRewards.FirstWrongStep
