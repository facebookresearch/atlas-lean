/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail

/-!
# Voters who see the earlier votes

Raters label an answer one after the other, and each one sees the labels already given. How
often is the common opinion wrong, however many raters there are, when every rater copies the
earlier labels once they lean clearly one way?

**Setting.** The true label is one of two values, written true and false. Voter $i$ has a private
signal $x_i$, equal to the true label with probability $p$, independently of the other signals.
The lead of a list of labels starts at $0$ and moves by $+1$ for true and $-1$ for false as long
as it lies between $-1$ and $1$; once it is $2$ or $-2$ it stays. A voter votes true if the
lead of the earlier votes is at least $2$, false if it is at most $-2$, and the own signal
otherwise. Weights are sums over sequences of signals of products of $p$ and $1 - p$; for
$0 \le p \le 1$ they are probabilities. Below $q = 1 - p$, $z = 2pq$ and
$h = p^2/(p^2 + q^2)$, and $M_n$ is the probability that the majority of $n$ independent
signals is right.

* `leadStep`: the lead after one more label.
* `leadOf`: the lead of a list of labels.
* `voteOf`: the vote of a voter given the earlier votes and the own signal.
* `votesOf`: the votes of a sequence of voters given their signals.
* `signalWeight`: the weight of a sequence of signals given the true label.
* `jointWeight`: the joint weight of the true label, the earlier votes and the own signal when
  both labels have probability $1/2$.
* `votesOf_copy`: the lead of the votes is the lead of the signals, and once it is $2$ or $-2$
  every later voter copies, whatever the later signals.
* `sum_signalWeight_lead`: for every real $p$, after $2k$ voters the lead is $2$, $-2$ or $0$
  with weights $p^2(1 - z^k)/(p^2 + q^2)$, $q^2(1 - z^k)/(p^2 + q^2)$ and $z^k$.
* `sum_signalWeight_vote`: for every real $p$, voters $2k + 1$ and $2k + 2$ are right with weight
  $h - z^k(h - p)$; for $1/2 < p < 1$ this is less than $h$ and $h < 1$, and for $|z| < 1$ it
  tends to $h$.
* `jointWeight_voteOf`: for $1/2 \le p \le 1$ the vote of a voter is a most probable label given the
  earlier votes and the own signal; at a lead of $1$ against the own signal the two labels have
  equal weights, for every real $p$.
* `binomTail_majority_herd`: three polynomial identities for every real $p$, the bound
  $1 + 4pq - 20p^2q^2 \ge 3/4$ for $pq \ge 0$, and for $1/2 < p < 1$ the comparisons
  $M_3 < h < M_7$, with $h < M_5$ exactly when $p > (3 + \sqrt 3)/6$.
* `majority_votesOf`: for an odd number of voters the majority of the votes is the last vote, so
  for every real $p$ the majority of $2k + 1$ votes is right with weight $h - z^k(h - p)$, and for
  $1/2 < p < 1$ less often than the majority of seven independent votes.

**Reading.** For signals right with probability $1/2 < p < 1$, the majority of seven independent
votes is right more often than any voter of such a sequence, and more often than the majority of the
first $n$ votes of such a sequence for every odd $n$: seven labels collected without showing the
earlier ones give a better majority than the first $n$ labels of such a sequence, for every odd $n$.
The rule of the voters is a best decision for a voter who knows $p$, knows that the two labels have
probability $1/2$ each, and knows that the earlier voters followed the rule. Not claimed: other ways
to break the tie at a lead of $1$ against the own signal (if this tie is broken by copying, every
voter copies the first one, and every vote is right with probability $p$ (not formalized)), signals
of unequal quality, voters who see only some of the votes, and votes with a confidence.

## References

* A. V. Banerjee, *A simple model of herd behavior*, Quarterly Journal of Economics 107 (1992),
  797–817 (not read; unverified).
* S. Bikhchandani, D. Hirshleifer and I. Welch, *A theory of fads, fashion, custom, and cultural
  change as informational cascades*, Journal of Political Economy 100 (1992), 992–1026 (not
  read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.VotersWhoSeeEarlierVotes

open Finset Filter Topology
open ProbabilityTheory (binomTail)

/-- **The lead after one more label.** For an integer $d$ and a label $x$, true or false, the
lead after $x$ is $d$ if $d \le -2$ or $d \ge 2$, and otherwise $d + 1$ if $x$ is true and
$d - 1$ if $x$ is false.

Source: introduced here. -/
def leadStep (d : ℤ) (x : Bool) : ℤ :=
  if d ≤ -2 ∨ 2 ≤ d then d else if x then d + 1 else d - 1

/-- **The lead of a list of labels.** For a list $x_1, \dots, x_n$ of labels, true or false, the
lead starts at $0$ and is updated by $x_1, \dots, x_n$ in turn: it moves by $+1$ for true and
$-1$ for false while it lies between $-1$ and $1$, and it stays once it is $2$ or $-2$.

Source: introduced here. -/
def leadOf (l : List Bool) : ℤ :=
  l.foldl leadStep 0

/-- **The vote of a voter who sees the earlier votes.** Given the list $v$ of earlier votes,
true or false, and the own signal $x$, the vote is true if the lead of $v$ is at least $2$,
false if it is at most $-2$, and $x$ otherwise. The lead of $v$ starts at $0$ and moves by $+1$
for true and $-1$ for false while it lies between $-1$ and $1$; it stays once it is $2$ or
$-2$.

Source: introduced here. -/
def voteOf (v : List Bool) (x : Bool) : Bool :=
  if 2 ≤ leadOf v then true else if leadOf v ≤ -2 then false else x

/-- **The votes of voters who see the earlier votes.** For signals $x_1, \dots, x_n$, true or
false, the votes $v_1, \dots, v_n$ are cast in turn: $v_i$ is true if the lead of
$v_1, \dots, v_{i-1}$ is at least $2$, false if it is at most $-2$, and $x_i$ otherwise. The
lead of a list starts at $0$ and moves by $+1$ for true and $-1$ for false while it lies between
$-1$ and $1$; it stays once it is $2$ or $-2$.

Source: introduced here. -/
def votesOf (l : List Bool) : List Bool :=
  l.foldl (fun v x => v ++ [voteOf v x]) []

/-- **The weight of signals given the true label.** For a real number $p$, a label $\theta$ and
signals $s_1, \dots, s_n$, all true or false, the weight is $\prod_{i = 1}^n w_i$ with $w_i = p$
if $s_i = \theta$ and $w_i = 1 - p$ otherwise. For $0 \le p \le 1$ it is the probability of
these signals when each one equals $\theta$ with probability $p$, independently.

Source: introduced here. -/
noncomputable def signalWeight (p : ℝ) (θ : Bool) {n : ℕ} (s : Fin n → Bool) : ℝ :=
  ∏ i, if s i = θ then p else 1 - p

/-- **The joint weight of the true label, the earlier votes and the own signal.** Let $p$ be a
real number, $\theta$ a label, $v = (v_1, \dots, v_t)$ a list of earlier votes and $x$ an own
signal, all true or false. The joint weight is
$$\frac12 \Bigl(\sum_{s} \prod_{i = 1}^t w(s_i)\Bigr) w(x),$$
with $w(y) = p$ if $y = \theta$ and $w(y) = 1 - p$ otherwise, the sum running over the signals
$s = (s_1, \dots, s_t)$ for which voters who see the earlier votes cast the votes $v$: vote $i$
is true if the lead of the votes before it is at least $2$, false if it is at most $-2$, and
$s_i$ otherwise, the lead of a list starting at $0$ and moving by $+1$ for true and $-1$ for
false while it lies between $-1$ and $1$, and staying once it is $2$ or $-2$. For
$0 \le p \le 1$ it is the probability that the true label is $\theta$, the first $t$ votes are
$v$ and the next signal is $x$, when the true label is true or false with probability $1/2$ each
and the signals are independent and equal to it with probability $p$.

Source: introduced here. -/
noncomputable def jointWeight (p : ℝ) (θ : Bool) (v : List Bool) (x : Bool) : ℝ :=
  (∑ s : Fin v.length → Bool with votesOf (List.ofFn s) = v, signalWeight p θ s) *
    (if x = θ then p else 1 - p) / 2

-- The lead after one more entry.
private theorem lead_append (l : List Bool) (x : Bool) :
    leadOf (l ++ [x]) = leadStep (leadOf l) x := by
  simp [leadOf, List.foldl_append]

-- The votes after one more voter.
private theorem votes_append (l : List Bool) (x : Bool) :
    votesOf (l ++ [x]) = votesOf l ++ [voteOf (votesOf l) x] := by
  simp [votesOf, List.foldl_append]

-- The lead read off the votes is the lead of the signals.
private theorem lead_votes (l : List Bool) : leadOf (votesOf l) = leadOf l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [votes_append, lead_append, lead_append, ih, voteOf, ih]
    unfold leadStep
    split_ifs <;> simp_all

-- A lead of `2` or `-2` stays.
private theorem lead_append_of_frozen (l l' : List Bool) (h : leadOf l = 2 ∨ leadOf l = -2) :
    leadOf (l ++ l') = leadOf l := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' x ih =>
    rw [← List.append_assoc, lead_append, ih]
    unfold leadStep
    split_ifs <;> omega

/-- **Voters who see the earlier votes copy them once the lead is $2$ or $-2$.** Let voters with
signals $x_1, \dots, x_n$ and then $y_1, \dots, y_m$, all true or false, vote in turn: a voter votes
true if the lead of the earlier votes is at least $2$, false if it is at most $-2$, and the own
signal otherwise, the lead of a list of labels starting at $0$ and moving by $+1$ for true and $-1$
for false while it lies between $-1$ and $1$, and staying once it is $2$ or $-2$. Then

1. the lead of the votes of the first $n$ voters equals the lead of $x_1, \dots, x_n$;
2. if the lead of $x_1, \dots, x_n$ is $2$, the $m$ later voters all vote true, whatever
   $y_1, \dots, y_m$;
3. if the lead of $x_1, \dots, x_n$ is $-2$, the $m$ later voters all vote false.

Source: derived here. -/
theorem votesOf_copy (l l' : List Bool) :
    leadOf (votesOf l) = leadOf l ∧
    (leadOf l = 2 → votesOf (l ++ l') = votesOf l ++ List.replicate l'.length true) ∧
    (leadOf l = -2 → votesOf (l ++ l') = votesOf l ++ List.replicate l'.length false) := by
  refine ⟨lead_votes l, fun h => ?_, fun h => ?_⟩
  all_goals
    induction l' using List.reverseRecOn with
    | nil => simp
    | append_singleton l' x ih =>
      rw [← List.append_assoc, votes_append, voteOf, lead_votes,
        lead_append_of_frozen l l' (by omega), h, ih, List.length_append, List.length_singleton,
        List.replicate_succ', List.append_assoc]
      simp

-- Signals of one more voter, as a list.
private theorem ofFn_snoc {n : ℕ} (s : Fin n → Bool) (x : Bool) :
    List.ofFn (Fin.snoc (α := fun _ => Bool) s x) = List.ofFn s ++ [x] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

-- The weight of the signals of one more voter.
private theorem signalWeight_snoc (p : ℝ) (θ : Bool) {n : ℕ} (s : Fin n → Bool) (x : Bool) :
    signalWeight p θ (Fin.snoc (α := fun _ => Bool) s x) =
      signalWeight p θ s * (if x = θ then p else 1 - p) := by
  simp [signalWeight, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

-- A sum over the signals of one more voter.
private theorem sum_snoc {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ s, F s = ∑ s : Fin n → Bool,
      (F (Fin.snoc (α := fun _ => Bool) s true) + F (Fin.snoc (α := fun _ => Bool) s false)) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

-- The mean of a function of the lead after one more signal, right with weight `p`.
private def stepMean (p : ℝ) (G : ℤ → ℝ) (d : ℤ) : ℝ :=
  p * G (leadStep d true) + (1 - p) * G (leadStep d false)

-- One more voter.
private theorem sum_lead_succ (p : ℝ) (n : ℕ) (G : ℤ → ℝ) :
    ∑ s : Fin (n + 1) → Bool, signalWeight p true s * G (leadOf (List.ofFn s)) =
      ∑ s : Fin n → Bool, signalWeight p true s * stepMean p G (leadOf (List.ofFn s)) := by
  rw [sum_snoc]
  refine sum_congr rfl fun s _ => ?_
  simp only [ofFn_snoc, lead_append, signalWeight_snoc, stepMean]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

-- The lead after `2k` voters, for every function of it.
private theorem sum_lead_even (p : ℝ) (k : ℕ) (G : ℤ → ℝ) :
    ∑ s : Fin (2 * k) → Bool, signalWeight p true s * G (leadOf (List.ofFn s)) =
      p ^ 2 * (1 - (2 * p * (1 - p)) ^ k) / (p ^ 2 + (1 - p) ^ 2) * G 2 +
        (1 - p) ^ 2 * (1 - (2 * p * (1 - p)) ^ k) / (p ^ 2 + (1 - p) ^ 2) * G (-2) +
          (2 * p * (1 - p)) ^ k * G 0 := by
  have hD : p ^ 2 + (1 - p) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (p - 1 / 2)]
  induction k generalizing G with
  | zero => simp [signalWeight, leadOf]
  | succ k ih =>
    change ∑ s : Fin (2 * k + 1 + 1) → Bool, signalWeight p true s * G (leadOf (List.ofFn s)) = _
    rw [sum_lead_succ, sum_lead_succ, ih]
    simp only [stepMean, leadStep]
    norm_num
    field_simp
    ring

/-- **For every real $p$, after $2k$ voters who see the earlier votes the lead is $2$, $-2$ or $0$
with weights $p^2(1 - z^k)/(p^2 + q^2)$, $q^2(1 - z^k)/(p^2 + q^2)$ and $z^k$, where $q = 1 - p$ and
$z = 2pq$.** Let $p$ be a real number, $q = 1 - p$, $z = 2pq$ and $k \ge 0$. Give each sequence
$x_1, \dots, x_{2k}$ of signals, true or false, the weight $\prod_i w_i$ with $w_i = p$ if $x_i$ is
true and $w_i = q$ otherwise; for $0 \le p \le 1$ this is the probability of the sequence when each
signal is true with probability $p$, independently. Take the lead of a list of labels starting at
$0$ and moving by $+1$ for true and $-1$ for false while it lies between $-1$ and $1$, and staying
once it is $2$ or $-2$. Then the total weight of the sequences whose lead is

1. $2$ is $p^2(1 - z^k)/(p^2 + q^2)$;
2. $-2$ is $q^2(1 - z^k)/(p^2 + q^2)$;
3. $0$ is $z^k$.

Source: derived here. -/
theorem sum_signalWeight_lead (p : ℝ) (k : ℕ) :
    ∑ s : Fin (2 * k) → Bool with leadOf (List.ofFn s) = 2, signalWeight p true s =
      p ^ 2 * (1 - (2 * p * (1 - p)) ^ k) / (p ^ 2 + (1 - p) ^ 2) ∧
    ∑ s : Fin (2 * k) → Bool with leadOf (List.ofFn s) = -2, signalWeight p true s =
      (1 - p) ^ 2 * (1 - (2 * p * (1 - p)) ^ k) / (p ^ 2 + (1 - p) ^ 2) ∧
    ∑ s : Fin (2 * k) → Bool with leadOf (List.ofFn s) = 0, signalWeight p true s =
      (2 * p * (1 - p)) ^ k := by
  have key : ∀ c : ℤ, ∑ s : Fin (2 * k) → Bool with leadOf (List.ofFn s) = c,
      signalWeight p true s = ∑ s : Fin (2 * k) → Bool, signalWeight p true s *
        (fun d : ℤ => if d = c then (1 : ℝ) else 0) (leadOf (List.ofFn s)) := by
    intro c
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
  refine ⟨(key 2).trans ((sum_lead_even p k (fun d : ℤ => if d = 2 then (1 : ℝ) else 0)).trans
      (by norm_num)),
    (key (-2)).trans ((sum_lead_even p k (fun d : ℤ => if d = -2 then (1 : ℝ) else 0)).trans
      (by norm_num)),
    (key 0).trans ((sum_lead_even p k (fun d : ℤ => if d = 0 then (1 : ℝ) else 0)).trans
      (by norm_num))⟩

-- The weight of a right vote of voter `j + 1`, as a mean over the first `j` signals.
private theorem sum_vote_eq (p : ℝ) (j : ℕ) :
    ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
        signalWeight p true s =
      ∑ s : Fin j → Bool, signalWeight p true s *
        (fun d : ℤ => if 2 ≤ d then (1 : ℝ) else if d ≤ -2 then 0 else p)
          (leadOf (List.ofFn s)) := by
  rw [sum_filter, sum_snoc]
  refine sum_congr rfl fun s _ => ?_
  simp only [ofFn_snoc, votes_append, List.getLast?_concat, signalWeight_snoc, voteOf, lead_votes,
    Option.some.injEq]
  split_ifs <;> simp_all
  ring

-- The weight of a right vote of voter `j + 1`.
private theorem sum_vote (p : ℝ) (j : ℕ) :
    ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
        signalWeight p true s = p ^ 2 / (p ^ 2 + (1 - p) ^ 2) -
          (2 * p * (1 - p)) ^ (j / 2) * (p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - p) := by
  have hD : p ^ 2 + (1 - p) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (p - 1 / 2)]
  rw [sum_vote_eq]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [sum_lead_even p k (fun d : ℤ => if 2 ≤ d then (1 : ℝ) else if d ≤ -2 then 0 else p),
      show 2 * k / 2 = k by omega]
    norm_num
    field_simp
    ring
  · rw [sum_lead_succ p (2 * k) (fun d : ℤ => if 2 ≤ d then (1 : ℝ) else if d ≤ -2 then 0 else p),
      sum_lead_even p k, show (2 * k + 1) / 2 = k by omega]
    simp only [stepMean, leadStep]
    norm_num
    field_simp
    ring

/-- **For every real $p$, voters $2k + 1$ and $2k + 2$ who see the earlier votes are right with
weight $h - z^k(h - p)$, where $q = 1 - p$, $z = 2pq$ and $h = p^2/(p^2 + q^2)$; for $1/2 < p < 1$
this is less than $h$, $h < 1$, and for $|z| < 1$ it tends to $h$.** Let $p$ be a real number,
$q = 1 - p$, $z = 2pq$ and $h = p^2/(p^2 + q^2)$. Voters vote in turn: voter $i$ votes true if the
lead of the earlier votes is at least $2$, false if it is at most $-2$, and the own signal $x_i$
otherwise, the lead of a list of labels starting at $0$ and moving by $+1$ for true and $-1$ for
false while it lies between $-1$ and $1$, and staying once it is $2$ or $-2$. Give each sequence
$x_1, \dots, x_{j+1}$ of signals the weight $\prod_i w_i$ with $w_i = p$ if $x_i$ is true and
$w_i = q$ otherwise; for $0 \le p \le 1$ this is the probability of the sequence when each signal is
right (true) with probability $p$, independently. Let $R_{j+1}$ be the total weight of the sequences
for which voter $j + 1$ votes true. Then

1. $R_{j+1} = h - z^{\lfloor j/2 \rfloor}(h - p)$ for every $j \ge 0$; in particular voters
   $2k + 1$ and $2k + 2$ are right with weight $h - z^k(h - p)$;
2. if $1/2 < p < 1$, then $R_{j+1} < h$ for every $j \ge 0$, and $h < 1$;
3. if $|z| < 1$, in particular if $0 \le p \le 1$, then $R_{j+1} \to h$ as $j \to \infty$.

Source: derived here. -/
theorem sum_signalWeight_vote (p : ℝ) :
    (∀ j : ℕ, ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
        signalWeight p true s = p ^ 2 / (p ^ 2 + (1 - p) ^ 2) -
          (2 * p * (1 - p)) ^ (j / 2) * (p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - p)) ∧
    (1 / 2 < p → p < 1 →
      (∀ j : ℕ, ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
        signalWeight p true s < p ^ 2 / (p ^ 2 + (1 - p) ^ 2)) ∧
      p ^ 2 / (p ^ 2 + (1 - p) ^ 2) < 1) ∧
    (|2 * p * (1 - p)| < 1 →
      Tendsto (fun j : ℕ => ∑ s : Fin (j + 1) → Bool with
          (votesOf (List.ofFn s)).getLast? = some true, signalWeight p true s)
        atTop (𝓝 (p ^ 2 / (p ^ 2 + (1 - p) ^ 2)))) := by
  refine ⟨sum_vote p, fun hp hp1 => ⟨fun j => ?_, ?_⟩, fun hz => ?_⟩
  · have hq : 0 < 1 - p := by linarith
    have hD : 0 < p ^ 2 + (1 - p) ^ 2 := by positivity
    have hhp : 0 < p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - p := by
      rw [div_sub' hD.ne', lt_div_iff₀ hD]
      nlinarith [mul_pos hq (show 0 < p - (1 - p) by linarith), mul_pos (by linarith : (0 : ℝ) < p)
        (mul_pos hq (show 0 < p - (1 - p) by linarith))]
    rw [sum_vote]
    have : 0 < (2 * p * (1 - p)) ^ (j / 2) := pow_pos (by nlinarith) _
    nlinarith [mul_pos this hhp]
  · have hq : 0 < 1 - p := by linarith
    rw [div_lt_one (by positivity)]
    nlinarith [pow_pos hq 2]
  · simp only [sum_vote]
    have h0 : Tendsto (fun j : ℕ => (2 * p * (1 - p)) ^ (j / 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hz).comp
        (Nat.tendsto_div_const_atTop (by norm_num))
    have := tendsto_const_nhds (x := p ^ 2 / (p ^ 2 + (1 - p) ^ 2)).sub
      (h0.mul_const (p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - p))
    simpa using this

-- A lead of at least `2` in size does not move.
private theorem leadStep_of_frozen {d : ℤ} (x : Bool) (h : d ≤ -2 ∨ 2 ≤ d) : leadStep d x = d := by
  unfold leadStep
  simp [h]

-- A lead of size at most `1` moves by one.
private theorem leadStep_of_not_frozen {d : ℤ} (x : Bool) (h : ¬(d ≤ -2 ∨ 2 ≤ d)) :
    leadStep d x = if x then d + 1 else d - 1 := by
  unfold leadStep
  simp [h]

-- Two lists that end with one entry each.
private theorem append_singleton_eq_iff (l₁ l₂ : List Bool) (a b : Bool) :
    l₁ ++ [a] = l₂ ++ [b] ↔ l₁ = l₂ ∧ a = b := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, List.singleton_inj.1 h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- The weights of the signals that give the votes `v`: the same constant and exponents for both
-- labels, with exponents differing by the lead of `v`.
private theorem sum_votes_eq (p : ℝ) (n : ℕ) (v : List Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r w : ℕ, (r : ℤ) - w = leadOf v ∧ ∀ θ : Bool,
      ∑ s : Fin n → Bool with votesOf (List.ofFn s) = v, signalWeight p θ s =
        C * (if true = θ then p else 1 - p) ^ r * (if false = θ then p else 1 - p) ^ w := by
  induction n generalizing v with
  | zero =>
    refine ⟨if v = [] then 1 else 0, by positivity, (leadOf v).toNat, (-leadOf v).toNat,
      Int.toNat_sub_toNat_neg _, fun θ => ?_⟩
    by_cases hv : v = []
    · subst hv
      simp [signalWeight, votesOf, leadOf]
    · have h0 : votesOf ([] : List Bool) = [] := rfl
      simp [hv, h0, Ne.symm hv]
  | succ n ih =>
    rcases List.eq_nil_or_concat v with hv | ⟨v', y, rfl⟩
    · subst hv
      refine ⟨0, le_rfl, 0, 0, by simp [leadOf], fun θ => ?_⟩
      rw [sum_filter, sum_snoc]
      simp only [ofFn_snoc, votes_append]
      simp
    · obtain ⟨C, hC, r, w, hrw, hF⟩ := ih v'
      have hsplit : ∀ θ : Bool, ∑ s : Fin (n + 1) → Bool with
          votesOf (List.ofFn s) = v'.concat y, signalWeight p θ s =
          (∑ s : Fin n → Bool with votesOf (List.ofFn s) = v', signalWeight p θ s) *
            ((if voteOf v' true = y then (if true = θ then p else 1 - p) else 0) +
              (if voteOf v' false = y then (if false = θ then p else 1 - p) else 0)) := by
        intro θ
        rw [sum_filter, sum_snoc, sum_filter, sum_mul]
        refine sum_congr rfl fun s _ => ?_
        simp only [ofFn_snoc, votes_append, List.concat_eq_append, append_singleton_eq_iff,
          signalWeight_snoc]
        by_cases hs : votesOf (List.ofFn s) = v'
        · simp only [hs, true_and]
          split_ifs <;> ring
        · simp [hs]
      simp only [hsplit, hF]
      have hlead : leadOf (v'.concat y) = leadStep (leadOf v') y := by
        rw [List.concat_eq_append, lead_append]
      by_cases h2 : 2 ≤ leadOf v'
      · refine ⟨C * (if true = y then 1 else 0), by positivity, r, w, ?_, fun θ => ?_⟩
        · rw [hlead, hrw, leadStep_of_frozen _ (by omega)]
        · simp only [voteOf, h2, ↓reduceIte]
          cases θ <;> cases y <;> simp
      by_cases h3 : leadOf v' ≤ -2
      · refine ⟨C * (if false = y then 1 else 0), by positivity, r, w, ?_, fun θ => ?_⟩
        · rw [hlead, hrw, leadStep_of_frozen _ (by omega)]
        · simp only [voteOf, h2, h3, ↓reduceIte]
          cases θ <;> cases y <;> simp
      · cases y
        · refine ⟨C, hC, r, w + 1, ?_, fun θ => ?_⟩
          · rw [hlead, leadStep_of_not_frozen _ (by omega)]
            push_cast
            omega
          · simp only [voteOf, h2, h3, ↓reduceIte]
            cases θ <;> simp <;> ring
        · refine ⟨C, hC, r + 1, w, ?_, fun θ => ?_⟩
          · rw [hlead, leadStep_of_not_frozen _ (by omega)]
            simp only [↓reduceIte]
            push_cast
            omega
          · simp only [voteOf, h2, h3, ↓reduceIte]
            cases θ <;> simp <;> ring

-- Powers of `q ≤ p`.
private theorem pow_mul_pow_le {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) {a b : ℕ} (hab : b ≤ a) :
    q ^ a * p ^ b ≤ p ^ a * q ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : q ^ (b + d) * p ^ b = (p * q) ^ b * q ^ d := by ring
  have h2 : p ^ (b + d) * q ^ b = (p * q) ^ b * p ^ d := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqp d)
    (pow_nonneg (mul_nonneg (hq.trans hqp) hq) _)

/-- **For $1/2 \le p \le 1$ the vote of a voter who sees the earlier votes is a most probable label
given the earlier votes and the own signal.** The true label $\theta$ is true or false with
probability $1/2$ each, and the signals are independent and equal to $\theta$ with probability $p$.
Voters vote in turn: a voter votes true if the lead of the earlier votes is at least $2$, false if
it is at most $-2$, and the own signal otherwise, the lead of a list of labels starting at $0$ and
moving by $+1$ for true and $-1$ for false while it lies between $-1$ and $1$, and staying once it
is $2$ or $-2$. For earlier votes $v = (v_1, \dots, v_t)$ and an own signal $x$, let
$$W(\theta) = \frac12 \Bigl(\sum_s \prod_{i = 1}^t w_\theta(s_i)\Bigr) w_\theta(x),$$
with $w_\theta(y) = p$ if $y = \theta$ and $1 - p$ otherwise, the sum running over the signals
$s_1, \dots, s_t$ that give the votes $v$; for $0 \le p \le 1$ it is the probability that the
true label is $\theta$, the earlier votes are $v$ and the own signal is $x$. Let $r$ be the vote
of the voter and $\bar r$ the other label. Then

1. if $1/2 \le p \le 1$, then $W(\bar r) \le W(r)$: a voter who knows $p$, knows that the two
   labels have probability $1/2$ each and knows that the earlier voters voted in this way
   cannot choose a more probable label;
2. for every real $p$, if the lead of $v$ is $1$ and $x$ is false, or the lead of $v$ is $-1$
   and $x$ is true, then $W(\mathrm{true}) = W(\mathrm{false})$: for
   $0 \le p \le 1$ the two labels are equally probable, and the vote follows the own signal.

Source: derived here. -/
theorem jointWeight_voteOf (p : ℝ) (v : List Bool) (x : Bool) :
    (1 / 2 ≤ p → p ≤ 1 → jointWeight p (!voteOf v x) v x ≤ jointWeight p (voteOf v x) v x) ∧
    ((leadOf v = 1 ∧ x = false) ∨ (leadOf v = -1 ∧ x = true) →
      jointWeight p true v x = jointWeight p false v x) := by
  obtain ⟨C, hC, r, w, hrw, hF⟩ := sum_votes_eq p v.length v
  have hW : ∀ θ, jointWeight p θ v x =
      C * (if true = θ then p else 1 - p) ^ r * (if false = θ then p else 1 - p) ^ w *
        (if x = θ then p else 1 - p) / 2 := fun θ => by rw [jointWeight, hF]
  -- the weights of the two labels as powers of `p` and `1 - p`
  have hT : jointWeight p true v x =
      C * p ^ (r + if x then 1 else 0) * (1 - p) ^ (w + if x then 0 else 1) / 2 := by
    rw [hW]; cases x <;> simp <;> ring
  have hFa : jointWeight p false v x =
      C * (1 - p) ^ (r + if x then 1 else 0) * p ^ (w + if x then 0 else 1) / 2 := by
    rw [hW]; cases x <;> simp <;> ring
  refine ⟨fun hp hp1 => ?_, fun h => ?_⟩
  · have hq : 0 ≤ 1 - p := by linarith
    have hqp : 1 - p ≤ p := by linarith
    by_cases hr : voteOf v x = true
    · rw [hr, Bool.not_true, hT, hFa]
      have hab : w + (if x then 0 else 1) ≤ r + (if x then 1 else 0) := by
        unfold voteOf at hr
        split_ifs at hr <;> cases x <;> simp_all <;> omega
      have := pow_mul_pow_le hq hqp hab
      have hC2 : 0 ≤ C / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hC2]
    · rw [Bool.eq_false_iff.2 hr, Bool.not_false, hT, hFa]
      have hab : r + (if x then 1 else 0) ≤ w + (if x then 0 else 1) := by
        unfold voteOf at hr
        split_ifs at hr <;> cases x <;> simp_all <;> omega
      have := pow_mul_pow_le hq hqp hab
      have hC2 : 0 ≤ C / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hC2]
  · have hab : r + (if x then 1 else 0) = w + (if x then 0 else 1) := by
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp <;> omega
    rw [hT, hFa, hab]
    ring

/-- **For $1/2 < p < 1$, $q = 1 - p$ and $h = p^2/(p^2 + q^2)$, the majority of seven independent
votes is right with probability more than $h$, the majority of three with probability less than $h$,
and the majority of five with probability more than $h$ exactly when $p > (3 + \sqrt 3)/6$.** Let
$p$ be a real number, $q = 1 - p$, $h = p^2/(p^2 + q^2)$ and
$M_n = \sum_{j > n/2} \binom{n}{j} p^j q^{n - j}$; for $0 \le p \le 1$, $M_n$ is the probability
that the majority of $n$ independent signals, each right with probability $p$, is right. For every
real $p$:

1. $h - M_3 = 2p^2q^2(2p - 1)/(p^2 + q^2)$;
2. $M_5 (p^2 + q^2) - p^2 = p^2q^2(2p - 1)(1 - 6pq)$;
3. $M_7 (p^2 + q^2) - p^2 = p^2q^2(2p - 1)(1 + 4pq - 20p^2q^2)$;
4. if $pq \ge 0$, then $1 + 4pq - 20p^2q^2 \ge 3/4$;
5. if $1/2 < p < 1$, then $M_3 < h < M_7$, $h < M_5$ exactly when $6pq < 1$, and $6pq < 1$
   exactly when $p > (3 + \sqrt 3)/6$.

Source: derived here. -/
theorem binomTail_majority_herd (p : ℝ) :
    p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - binomTail 3 2 p =
      2 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) / (p ^ 2 + (1 - p) ^ 2) ∧
    binomTail 5 3 p * (p ^ 2 + (1 - p) ^ 2) - p ^ 2 =
      p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) * (1 - 6 * p * (1 - p)) ∧
    binomTail 7 4 p * (p ^ 2 + (1 - p) ^ 2) - p ^ 2 =
      p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) * (1 + 4 * p * (1 - p) - 20 * p ^ 2 * (1 - p) ^ 2) ∧
    (0 ≤ p * (1 - p) → 3 / 4 ≤ 1 + 4 * p * (1 - p) - 20 * p ^ 2 * (1 - p) ^ 2) ∧
    (1 / 2 < p → p < 1 →
      binomTail 3 2 p < p ^ 2 / (p ^ 2 + (1 - p) ^ 2) ∧
      p ^ 2 / (p ^ 2 + (1 - p) ^ 2) < binomTail 7 4 p ∧
      (p ^ 2 / (p ^ 2 + (1 - p) ^ 2) < binomTail 5 3 p ↔ 6 * p * (1 - p) < 1) ∧
      (6 * p * (1 - p) < 1 ↔ (3 + √3) / 6 < p)) := by
  have hD : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h3 : binomTail 3 2 p = 3 * p ^ 2 * (1 - p) + p ^ 3 := by
    simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  have h5 : binomTail 5 3 p = 10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5 := by
    simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  have h7 : binomTail 7 4 p = 35 * p ^ 4 * (1 - p) ^ 3 + 21 * p ^ 5 * (1 - p) ^ 2 +
      7 * p ^ 6 * (1 - p) + p ^ 7 := by
    simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  have e3 : p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - binomTail 3 2 p =
      2 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) / (p ^ 2 + (1 - p) ^ 2) := by
    rw [h3]
    field_simp
    ring
  have e5 : binomTail 5 3 p * (p ^ 2 + (1 - p) ^ 2) - p ^ 2 =
      p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) * (1 - 6 * p * (1 - p)) := by
    rw [h5]
    ring
  have e7 : binomTail 7 4 p * (p ^ 2 + (1 - p) ^ 2) - p ^ 2 =
      p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) * (1 + 4 * p * (1 - p) - 20 * p ^ 2 * (1 - p) ^ 2) := by
    rw [h7]
    ring
  have f7 : 0 ≤ p * (1 - p) → 3 / 4 ≤ 1 + 4 * p * (1 - p) - 20 * p ^ 2 * (1 - p) ^ 2 := by
    intro hx
    have hx4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * (p * (1 - p)))
      (by linarith : (0 : ℝ) ≤ 1 / 4 + 5 * (p * (1 - p)))]
  refine ⟨e3, e5, e7, f7, fun hp hp1 => ?_⟩
  have hq : 0 < 1 - p := by linarith
  have hc : 0 < p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) :=
    mul_pos (mul_pos (by positivity) (by positivity)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 < 2 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) / (p ^ 2 + (1 - p) ^ 2) := by
      apply div_pos _ hD
      nlinarith
    linarith
  · rw [div_lt_iff₀ hD]
    have := f7 (mul_nonneg (by linarith) hq.le)
    nlinarith [mul_pos hc (by linarith : (0 : ℝ) < 1 + 4 * p * (1 - p) - 20 * p ^ 2 * (1 - p) ^ 2)]
  · rw [div_lt_iff₀ hD]
    constructor
    · intro h
      by_contra hn
      have : 0 ≤ 6 * p * (1 - p) - 1 := by linarith [not_lt.1 hn]
      nlinarith [mul_nonneg hc.le this]
    · intro h
      nlinarith [mul_pos hc (by linarith : (0 : ℝ) < 1 - 6 * p * (1 - p))]
  · have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < √3 := by positivity
    have hb : 0 < p - (3 - √3) / 6 := by linarith
    have hfac : 1 - 6 * p * (1 - p) = 6 * (p - (3 + √3) / 6) * (p - (3 - √3) / 6) := by
      nlinarith [hs]
    constructor
    · intro h
      by_contra hn
      have : p - (3 + √3) / 6 ≤ 0 := by linarith [not_lt.1 hn]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg this hb.le]
    · intro h
      nlinarith [mul_pos (sub_pos.2 h) hb]

-- The lead, the margin of the votes and the parity of the number of voters.
private theorem margin_invariant (l : List Bool) :
    (-2 ≤ leadOf l ∧ leadOf l ≤ 2) ∧
    (-1 ≤ leadOf l → leadOf l ≤ 1 →
      2 * ((votesOf l).count true : ℤ) - l.length = leadOf l ∧ Even (leadOf l + l.length)) ∧
    (leadOf l = 2 → 2 ≤ 2 * ((votesOf l).count true : ℤ) - l.length) ∧
    (leadOf l = -2 → 2 * ((votesOf l).count true : ℤ) - l.length ≤ -2) := by
  have hfb : (false == true) = false := rfl
  induction l using List.reverseRecOn with
  | nil => simp [leadOf, votesOf]
  | append_singleton l x ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ih
    rw [votes_append, lead_append, List.count_append, List.length_append, List.length_singleton]
    simp only [voteOf, lead_votes, List.count_singleton]
    by_cases hA : 2 ≤ leadOf l
    · have hl : leadOf l = 2 := by omega
      rw [leadStep_of_frozen _ (by omega)]
      simp only [hA, ↓reduceIte]
      have := h4 hl
      push_cast
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    by_cases hB : leadOf l ≤ -2
    · have hl : leadOf l = -2 := by omega
      rw [leadStep_of_frozen _ (by omega)]
      simp only [hA, hB, ↓reduceIte]
      have := h5 hl
      push_cast
      simp only [hfb, Bool.false_eq_true, ↓reduceIte]
      omega
    · obtain ⟨hD, hE⟩ := h3 (by omega) (by omega)
      rw [leadStep_of_not_frozen _ (by omega)]
      simp only [hA, hB, ↓reduceIte]
      obtain ⟨m, hm⟩ := hE
      cases x
      · simp only [hfb, Bool.false_eq_true, ↓reduceIte]
        push_cast
        refine ⟨⟨by omega, by omega⟩, fun _ _ => ⟨by omega, ⟨m, by omega⟩⟩, fun _ => by omega,
          fun _ => by omega⟩
      · simp only [beq_self_eq_true, ↓reduceIte]
        push_cast
        refine ⟨⟨by omega, by omega⟩, fun _ _ => ⟨by omega, ⟨m + 1, by omega⟩⟩, fun _ => by omega,
          fun _ => by omega⟩

-- For an odd number of voters the majority of the votes is the last vote.
private theorem majority_iff_last (l : List Bool) (hl : Odd l.length) :
    l.length < 2 * (votesOf l).count true ↔ (votesOf l).getLast? = some true := by
  have hfb : (false == true) = false := rfl
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
  · simp at hl
  rw [List.concat_eq_append] at hl ⊢
  rw [List.length_append, List.length_singleton] at hl
  have hev : Even l'.length := by
    rcases hl with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := margin_invariant l'
  rw [votes_append, List.getLast?_concat, List.count_append, List.length_append,
    List.length_singleton, Option.some.injEq]
  simp only [voteOf, lead_votes, List.count_singleton]
  by_cases hA : 2 ≤ leadOf l'
  · have := h4 (by omega)
    simp only [hA, ↓reduceIte, beq_self_eq_true]
    simp only [iff_true]
    omega
  by_cases hB : leadOf l' ≤ -2
  · have := h5 (by omega)
    simp only [hA, hB, ↓reduceIte, hfb, Bool.false_eq_true, iff_false]
    omega
  · obtain ⟨hD, hE⟩ := h3 (by omega) (by omega)
    have h0 : leadOf l' = 0 := by
      obtain ⟨m, hm⟩ := hE
      obtain ⟨k, hk⟩ := hev
      omega
    simp only [hA, hB, ↓reduceIte]
    cases x <;> simp <;> omega

/-- **For an odd number of voters who see the earlier votes the majority of the votes is the last
vote, so for $1/2 < p < 1$ it is right less often than the majority of seven independent votes.**
Voters vote in turn: a voter votes true if the lead of the earlier votes is at least $2$, false if
it is at most $-2$, and the own signal otherwise, the lead of a list of labels starting at $0$ and
moving by $+1$ for true and $-1$ for false while it lies between $-1$ and $1$, and staying once it
is $2$ or $-2$. Let $p$ be a real number, $q = 1 - p$, $z = 2pq$ and $h = p^2/(p^2 + q^2)$, and give
each sequence of signals $x_1, \dots, x_n$ the weight $\prod_i w_i$ with $w_i = p$ if $x_i$ is true
and $w_i = q$ otherwise; for $0 \le p \le 1$ this is the probability of the sequence when each
signal is right (true) with probability $p$, independently. Then

1. for signals $x_1, \dots, x_n$ with $n$ odd, more than half of the $n$ votes are true exactly
   when the last vote is true;
2. for every $k \ge 0$, the total weight of the sequences $x_1, \dots, x_{2k+1}$ for which more
   than half of the $2k + 1$ votes are true is $h - z^k(h - p)$;
3. if $1/2 < p < 1$, this weight is less than $M_7 = \sum_{j = 4}^{7} \binom{7}{j} p^j q^{7 - j}$
   for every $k \ge 0$.

Source: derived here. -/
theorem majority_votesOf (p : ℝ) :
    (∀ l : List Bool, Odd l.length →
      (l.length < 2 * (votesOf l).count true ↔ (votesOf l).getLast? = some true)) ∧
    (∀ k : ℕ, ∑ s : Fin (2 * k + 1) → Bool with
        2 * k + 1 < 2 * (votesOf (List.ofFn s)).count true, signalWeight p true s =
      p ^ 2 / (p ^ 2 + (1 - p) ^ 2) -
        (2 * p * (1 - p)) ^ k * (p ^ 2 / (p ^ 2 + (1 - p) ^ 2) - p)) ∧
    (1 / 2 < p → p < 1 → ∀ k : ℕ, ∑ s : Fin (2 * k + 1) → Bool with
        2 * k + 1 < 2 * (votesOf (List.ofFn s)).count true, signalWeight p true s <
      binomTail 7 4 p) := by
  have hsum : ∀ k : ℕ, ∑ s : Fin (2 * k + 1) → Bool with
      2 * k + 1 < 2 * (votesOf (List.ofFn s)).count true, signalWeight p true s =
      ∑ s : Fin (2 * k + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
        signalWeight p true s := by
    intro k
    refine sum_congr (filter_congr fun s _ => ?_) fun _ _ => rfl
    have := majority_iff_last (List.ofFn s) (by rw [List.length_ofFn]; exact odd_two_mul_add_one k)
    rwa [List.length_ofFn] at this
  refine ⟨majority_iff_last, fun k => ?_, fun hp hp1 k => ?_⟩
  · rw [hsum, (sum_signalWeight_vote p).1, show 2 * k / 2 = k by omega]
  · rw [hsum]
    exact ((sum_signalWeight_vote p).2.1 hp hp1).1 (2 * k) |>.trans
      ((binomTail_majority_herd p).2.2.2.2 hp hp1).2.1

end MathlibExt.GameTheory.SocialChoice.VotersWhoSeeEarlierVotes
