/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Directed Eulerian walks hit in polynomial time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35; §2.5, Problem 2.10(3), pp. 44–45. The exercise asks for a
polynomial hitting-time bound in vertex count and maximum degree. The finite bounds and their
constants are proved here, with the directed walk model and median convention explicit.
-/

public section

namespace MathlibExt.Probability.EulerianHitting

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (m : V → V → ℕ)

private abbrev deg (i : V) := ∑ j, m i j
private abbrev edges := ∑ i, deg m i

/-- **Weak support of directed multiplicities.**
Vertices are adjacent in this simple graph when distinct and connected by at least one dart
in either direction. Its connectivity is the hypothesis; the walk itself uses only forward
darts. Loops are omitted here, not from the outdegrees.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(3), pp. 44–45, requires connectivity and balanced degrees. The supporting
simple graph represents weak connectivity here. -/
@[expose] def weakSupport (m : V → V → ℕ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (0 < m i j ∨ 0 < m j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private noncomputable abbrev prob (i j : V) := (m i j : ℝ) / deg m i

private lemma row (hd : ∀ i, 0 < deg m i) (i : V) : ∑ j, prob m i j = 1 := by
  rw [← sum_div]; push_cast [deg]; exact div_self (by exact_mod_cast (hd i).ne')

/-- **Weight of a finite trajectory from a fixed vertex.**
The argument lists the $t$ successive arrival vertices, excluding the known start. At each step
multiply by the number of forward darts to the chosen arrival divided by the current outdegree.
Positive outdegrees give a probability law even when outdegrees differ across vertices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, uses a uniform outgoing-edge walk. This finite product represents
its vertex trajectories, with parallel darts aggregated. -/
@[expose] noncomputable def pathMass (i : V) : (t : ℕ) → (Fin t → V) → ℝ
  | 0, _ => 1
  | t + 1, w => ((m i (w 0) : ℝ) / ((∑ j, m i j : ℕ) : ℝ)) * pathMass (w 0) t (fun k ↦ w k.succ)

private lemma splitSum {n : ℕ} (f : (Fin (n + 1) → V) → ℝ) :
    ∑ w, f w = ∑ j, ∑ r : Fin n → V, f (Fin.cons j r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp, Fintype.sum_prod_type]; rfl

/-- **Trajectory weights are normalized.**
For natural directed edge multiplicities on a finite vertex set with all outdegrees positive,
the mass of every trajectory is nonnegative and the sum over a fixed finite horizon is one.
Neither connectivity nor degree balance is needed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35. This finite normalization justifies interpreting the explicit sum
of visit-event weights as the walk probability. -/
theorem path_law (hd : ∀ i, 0 < ∑ j, m i j) (t : ℕ) (i : V) :
    (∀ w, 0 ≤ pathMass m i t w) ∧ ∑ w, pathMass m i t w = 1 := by
  induction t generalizing i with
  | zero => simp [pathMass]
  | succ t ih =>
    refine ⟨fun w ↦ mul_nonneg (by positivity) ((ih _).1 _), ?_⟩
    rw [splitSum]; simp only [pathMass, Fin.cons_zero, Fin.cons_succ, ← mul_sum, (ih _).2,
      mul_one]; exact row m hd i

variable [DecidableEq V] (z : V)

private noncomputable def tail : ℕ → V → ℝ
  | 0, i => if i = z then 0 else 1
  | t + 1, i => if i = z then 0 else ∑ j, prob m i j * tail t j

private lemma tail_event (t : ℕ) (i : V) : tail m z t i = ∑ w : Fin t → V,
    if i ≠ z ∧ ∀ k, w k ≠ z then pathMass m i t w else 0 := by
  induction t generalizing i with
  | zero => by_cases hi : i = z <;> simp [tail, pathMass, hi]
  | succ t ih =>
    rw [splitSum]; by_cases hi : i = z
    · simp [tail, hi]
    simp only [tail, hi, ite_false, ne_eq, not_false_eq_true, true_and,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, pathMass]
    apply sum_congr rfl; intro j _; rw [ih]; simp_rw [mul_sum]
    apply sum_congr rfl; intro w _; split_ifs <;> simp_all [prob, deg]

private lemma tail_nn (t : ℕ) (i : V) : 0 ≤ tail m z t i := by
  induction t generalizing i with
  | zero => simp [tail]; split <;> norm_num
  | succ t ih =>
    simp only [tail]; split
    · exact le_rfl
    · exact sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (ih j)

private lemma tail_mono (hd : ∀ i, 0 < deg m i) (i : V) : Antitone (fun t ↦ tail m z t i) := by
  apply antitone_nat_of_succ_le; intro t
  induction t generalizing i with
  | zero =>
    by_cases hi : i = z <;> simp only [tail, hi, ite_true, ite_false, le_refl]
    rw [← row m hd i]; apply sum_le_sum; intro j _
    split
    · rw [mul_zero]; positivity
    · rw [row m hd i, mul_one]
  | succ t ih =>
    by_cases hi : i = z <;> simp only [tail, hi, ite_true, ite_false, le_refl]
    apply sum_le_sum; intro j _; exact mul_le_mul_of_nonneg_left (ih j) (by positivity)

private noncomputable abbrev cost (t : ℕ) (i : V) := ∑ k ∈ range t, tail m z k i

private lemma drift (hd : ∀ i, 0 < deg m i) (t : ℕ) (i : V) :
    ∑ j, (m i j : ℝ) * (cost m z t i - cost m z t j) ≤ deg m i := by
  have h0 : ∀ k, tail m z k z = 0 := fun k ↦ by cases k <;> simp [tail]
  by_cases hi : i = z
  · subst i; apply le_trans _ (Nat.cast_nonneg _); apply sum_nonpos; intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    simp only [cost, h0, sum_const_zero, zero_sub, neg_nonpos]
    exact sum_nonneg fun k _ ↦ tail_nn m z k j
  have hd' : (deg m i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
  have next (k : ℕ) : ∑ j, (m i j : ℝ) * tail m z k j = deg m i * tail m z (k + 1) i := by
    simp only [tail, hi, ite_false, mul_sum, prob]; apply sum_congr rfl; intro j _; field_simp
  have ht := sum_range_sub' (fun k ↦ tail m z k i) t
  have hle : (∑ k ∈ range t, (tail m z k i - tail m z (k + 1) i)) ≤ 1 := by
    rw [ht]; simp only [tail, hi, ite_false]; linarith [tail_nn m z t i]
  have hx : (∑ j, (m i j : ℝ) * (cost m z t i - cost m z t j)) =
      (deg m i : ℝ) * ∑ k ∈ range t, (tail m z k i - tail m z (k + 1) i) := by
    have ht2 : (∑ j, (m i j : ℝ) * cost m z t j) =
        (deg m i : ℝ) * ∑ k ∈ range t, tail m z (k + 1) i := by
      simp only [cost, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun k _ ↦ next k
    simp only [mul_sub, sum_sub_distrib, ht2, ← sum_mul, ← Nat.cast_sum, cost]
  rw [hx]; simpa using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (deg m i))

-- Crossing residuals are nonnegative; balance lets us replace the column sum by the row sum.
omit [DecidableEq V] in
private lemma flux (bal : ∀ i, ∑ j, m j i = deg m i) (f : V → ℝ)
    (dr : ∀ i, ∑ j, (m i j : ℝ) * (f i - f j) ≤ deg m i) (c : ℝ) (b : V → ℝ)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hn : ∀ i j, 0 ≤ (b j - b i) * (f j - c)) (u v : V) :
    (m u v : ℝ) * ((b v - b u) * (f v - c)) ≤ edges m := by
  let E i j := (m i j : ℝ) * ((b j - b i) * (f j - c))
  have non i j : 0 ≤ E i j := mul_nonneg (Nat.cast_nonneg _) (hn i j)
  have le : E u v ≤ ∑ i, ∑ j, E i j := (single_le_sum (fun j _ ↦ non u j) (mem_univ v)).trans
    (single_le_sum (fun i _ ↦ sum_nonneg (fun j _ ↦ non i j)) (mem_univ u))
  have hcol (g : V → ℝ) : (∑ i, ∑ j, (m i j : ℝ) * g j) = ∑ i, (deg m i : ℝ) * g i := by
    rw [sum_comm]; simp only [← sum_mul, ← Nat.cast_sum, bal]
  have hr i : (∑ j, (m i j : ℝ) * (f i - c)) = (deg m i : ℝ) * (f i - c) := by
    rw [← sum_mul, ← Nat.cast_sum]
  have eq : (∑ i, ∑ j, E i j) = ∑ i, b i * (∑ j, (m i j : ℝ) * (f i - f j)) := by
    have step i j : E i j = (m i j : ℝ) * (b j * (f j - c)) - b i * ((m i j : ℝ) * (f j - c)) := by
      dsimp [E]; ring
    simp only [step, sum_sub_distrib, ← mul_sum, hcol]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [mul_left_comm, ← hr, ← mul_sub]; congr 1
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
  refine le.trans (eq.le.trans ?_); rw [edges, Nat.cast_sum]; apply sum_le_sum; intro i _
  exact (mul_le_mul_of_nonneg_left (dr i) (hb i).1).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (hb i).2)

omit [DecidableEq V] in
private lemma edge_gap (bal : ∀ i, ∑ j, m j i = deg m i) (f : V → ℝ)
    (dr : ∀ i, ∑ j, (m i j : ℝ) * (f i - f j) ≤ deg m i) (u v : V) (arc : 0 < m u v) :
    |f u - f v| ≤ edges m := by
  have one : (1 : ℝ) ≤ m u v := by exact_mod_cast arc
  rcases lt_trichotomy (f u) (f v) with h | eq | h
  · let b (i : V) : ℝ := if f u < f i then 1 else 0
    have hh := flux m bal f dr (f u) b (fun i ↦ by dsimp [b]; split <;> norm_num)
      (fun i j ↦ by dsimp [b]; split_ifs <;> simp_all; linarith) u v
    simp [b, h, abs_of_neg (sub_neg.mpr h)] at hh ⊢
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr h.le)]
  · rw [eq, sub_self, abs_zero]; positivity
  · let b (i : V) : ℝ := if f u ≤ f i then 1 else 0
    have hh := flux m bal f dr (f u) b (fun i ↦ by dsimp [b]; split <;> norm_num)
      (fun i j ↦ by dsimp [b]; split_ifs <;> simp_all; linarith) u v
    simp [b, not_le.mpr h, abs_of_pos (sub_pos.mpr h)] at hh ⊢
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr h.le)]

/-- **Clipped first-hit tail sums on an Eulerian multigraph.**
Let the finite nonempty graph of directed natural multiplicities be weakly connected, have
positive outdegrees and equal indegree and outdegree at each vertex. For a start $i$, target
$z$ and every horizon $T$, the sum of the probabilities of having missed $z$ through time $k$
for $0\le k<T$ is at most $(N-1)M$, where $M$ is the total number of directed darts. The
bound is uniform over $T$; the target at time zero counts as a visit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(3), pp. 44–45, asks for a polynomial hitting time. The finite tail-sum
inequality and its constant are obtained here from cut flux. -/
theorem truncated_bound (hd : ∀ i, 0 < ∑ j, m i j) (bal : ∀ i, ∑ j, m j i = ∑ j, m i j)
    (conn : (weakSupport m).Connected) (i : V) (T : ℕ) :
    (∑ k ∈ range T, ∑ w : Fin k → V, if i ≠ z ∧ ∀ r, w r ≠ z then pathMass m i k w else 0) ≤
      (((Fintype.card V - 1) * ∑ x, ∑ y, m x y : ℕ) : ℝ) := by
  let f := cost m z T
  have step {u v} (adj : (weakSupport m).Adj u v) : |f u - f v| ≤ edges m := by
    rcases adj.2 with h | h
    · exact edge_gap m bal f (drift m z hd T) u v h
    · rw [abs_sub_comm]; exact edge_gap m bal f (drift m z hd T) v u h
  have walk {u v} (p : (weakSupport m).Walk u v) : f u - f v ≤ p.length * (edges m : ℝ) := by
    induction p with
    | nil => simp
    | cons a p ih =>
      have ha := (le_abs_self _).trans (step a)
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨p⟩ := conn.preconnected i z
  have hp := walk p.toPath.val
  have hl : p.toPath.val.length ≤ Fintype.card V - 1 := by
    have := p.toPath.property.length_lt; omega
  have hz : f z = 0 := by apply sum_eq_zero; intro k _; cases k <;> simp [tail]
  simp_rw [← tail_event]; change f i ≤ _
  rw [hz, sub_zero] at hp; rw [Nat.cast_mul]
  exact hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _))

/-- **Probability of visiting a specified target by a finite time.**
For directed multiplicities on a finite state space with decidable equality, sum the weights
of trajectories from $i$ that visit $z$ initially or on one of their $t$ arrivals. For positive
outdegrees this is a probability; being at $z$ at the final time is not required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35. This finite event sum supplies the actual visit probability used
for the median rather than the probability of an endpoint. -/
@[expose] noncomputable def hitMass (i : V) (t : ℕ) : ℝ :=
  ∑ w : Fin t → V, if i = z ∨ ∃ k, w k = z then pathMass m i t w else 0

private lemma complement (hd : ∀ i, 0 < deg m i) (i : V) (t : ℕ) :
    hitMass m z i t + tail m z t i = 1 := by
  rw [hitMass, tail_event, ← sum_add_distrib, ← (path_law m hd t i).2]
  apply sum_congr rfl; intro w _; split_ifs <;> simp_all

/-- **Visit probabilities by first-step conditioning.**
For the directed walk with positive outdegrees, the initial visit probability is one exactly
at the target. At the target it stays one at every horizon; elsewhere the next probability
is the average of the current probabilities weighted by outgoing dart multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, defines a visit event. The finite recurrence for that event is
verified here against its trajectory weights. -/
theorem visit_rec (hd : ∀ i, 0 < ∑ j, m i j) (i : V) (t : ℕ) :
    hitMass m z i 0 = (if i = z then 1 else 0) ∧ hitMass m z i (t + 1) =
      if i = z then 1 else ∑ j, ((m i j : ℝ) / ((∑ k, m i k : ℕ) : ℝ)) * hitMass m z j t := by
  have a := complement m z hd i 0; have b := complement m z hd i (t + 1)
  by_cases hi : i = z <;> simp only [tail, hi, ite_true, ite_false] at a b ⊢
  · exact ⟨by linarith, by linarith⟩
  have hr := row m hd i
  have hc : ∀ j, hitMass m z j t = 1 - tail m z t j := fun j ↦ by linarith [complement m z hd j t]
  simp_rw [hc, mul_sub, mul_one, sum_sub_distrib]; exact ⟨by linarith, by linarith⟩

/-- **The mean first-entry time is bounded in tail-sum form.**
For a finite weakly connected directed multigraph with positive balanced degrees, from every
start $i$ the miss probabilities for target $z$ are summable and their sum is at most
$(N-1)M$, where $M$ counts all darts. This is the tail-sum form of the mean, not the median.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, distinguishes the median and expectation conventions. Problem
2.10(3), pp. 44–45, asks for a polynomial bound; this summable first-entry tail and its explicit
bound are proved here. -/
theorem mean_bound (hd : ∀ i, 0 < ∑ j, m i j) (bal : ∀ i, ∑ j, m j i = ∑ j, m i j)
    (conn : (weakSupport m).Connected) (i : V) :
    Summable (fun t ↦ 1 - hitMass m z i t) ∧
      ∑' t, (1 - hitMass m z i t) ≤ (((Fintype.card V - 1) * ∑ x, ∑ y, m x y : ℕ) : ℝ) := by
  have eq (t : ℕ) : 1 - hitMass m z i t = tail m z t i := by linarith [complement m z hd i t]
  simp_rw [eq]
  have bound T := truncated_bound m z hd bal conn i T
  simp_rw [← tail_event] at bound
  exact ⟨summable_of_sum_range_le (fun t ↦ tail_nn m z t i) bound,
    Real.tsum_le_of_sum_range_le (fun t ↦ tail_nn m z t i) bound⟩

/-- **Uniform median hitting-time bound.**
Let $N$ be the number of vertices and $M$ the number of directed darts of a finite weakly
connected multigraph, allowing loops and parallel darts. Assume positive outdegrees and equal
indegree and outdegree at each vertex; different vertices may have different degrees. For
every ordered start-target pair and every integer $t\ge 2(N-1)M$, the target is visited by
time $t$ with probability at least one half. Starting at the target counts as an immediate hit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(3), pp. 44–45, asks for polynomial time in size and maximum degree, using the
median definition on p. 35. The edge-count bound and the finite-horizon argument are supplied
here; no stationary limiting distribution is assumed. -/
theorem median_bound (hd : ∀ i, 0 < ∑ j, m i j) (bal : ∀ i, ∑ j, m j i = ∑ j, m i j)
    (conn : (weakSupport m).Connected) (i : V) (t : ℕ)
    (ht : 2 * ((Fintype.card V - 1) * ∑ x, ∑ y, m x y) ≤ t) : 1 / 2 ≤ hitMass m z i t := by
  let B := (Fintype.card V - 1) * edges m
  have bound := truncated_bound m z hd bal conn i (t + 1)
  simp_rw [← tail_event] at bound
  have lower := sum_le_sum (s := range (t + 1)) fun k hk ↦
    tail_mono m z hd i (show k ≤ t by have := mem_range.mp hk; omega)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at lower
  have hle : ((t : ℝ) + 1) * tail m z t i ≤ (B : ℝ) := lower.trans bound
  have htime : (2 : ℝ) * B ≤ t := by exact_mod_cast ht
  by_contra! bad
  have := complement m z hd i t
  have hh : 1 / 2 < tail m z t i := by linarith
  have hlt := mul_lt_mul_of_pos_left hh (by positivity : 0 < (t : ℝ) + 1)
  linarith

/-- **Polynomial bound in maximum outdegree.**
For the same finite connected Eulerian walk with positive degrees bounded by $d$, every
ordered pair has visit probability at least $1 / 2$ by $2(N-1)Nd$ steps. No regularity or
reverse-edge assumption is imposed, and when $N=1$ the stated horizon is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(3), pp. 44–45, asks for a polynomial in $N,d$. This specialization uses total
outdegree at most $Nd$ and gives an explicit polynomial. -/
theorem polynomial_median (d : ℕ) (hd : ∀ i, 0 < ∑ j, m i j) (ub : ∀ i, ∑ j, m i j ≤ d)
    (bal : ∀ i, ∑ j, m j i = ∑ j, m i j) (conn : (weakSupport m).Connected) (i : V) :
    1 / 2 ≤ hitMass m z i (2 * ((Fintype.card V - 1) * (Fintype.card V * d))) := by
  apply median_bound m z hd bal conn i
  apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
  simpa using sum_le_sum (s := univ) fun i _ ↦ ub i

end MathlibExt.Probability.EulerianHitting
