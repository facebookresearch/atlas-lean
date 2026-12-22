/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Perfect sampling by composing independent maps from the past

Sources: James G. Propp and David B. Wilson, [*Exact sampling with coupled Markov chains and
applications to statistical mechanics*](https://www.stat.berkeley.edu/~aldous/206-RWG/RWGpapers/propp_wilson.pdf),
Random Structures & Algorithms 9 (1996), 223–252, §2.1, pp. 4–6 of the authors' 16 July
manuscript, the algorithm and Theorems 1–2 (not read; unverified), for the method
of composing random maps from the past until the composite is constant (coupling from the past).
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 35–37 and Lemma 2.51, p. 37, for fixed-time row evolution and an L² mixing bound on
regular graphs. The cylinder identities, the exact stopped law and the explicit block-cost bound
are derived here.
-/

public section

namespace MathlibExt.Probability.BackwardSample

open Matrix Finset Filter

variable {D X : Type*} [Fintype D] (p : D → ℝ) (f : D → X → X)

/-- **Backward word expectation.** Take a finite seed alphabet with arbitrary real weights
$p$, a map $f_a$ of the state space for each seed, and a real test $F$ of maps. At horizon $0$
the value is $F(\mathrm{id})$; at horizon $n+1$ it is $\sum_a p_a$ times the horizon-$n$ value
of the test $g\mapsto F(f_a\circ g)$. So the first exposed (newest) map acts last on the state,
and older seeds are appended on the right of the composite; `words` expands the cylinders. When
the weights are nonnegative with total one, this is the expectation of $F$ of the composite of
$n$ independent seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 gives finite row evolution. This independent random-map representation and its order
convention are specified here. -/
@[expose] noncomputable def avg : ℕ → ((X → X) → ℝ) → ℝ
  | 0, F => F id
  | n + 1, F => ∑ a, p a * avg n (fun g ↦ F (f a ∘ g))

/-- **Finite cylinder expansion.** For finitely many seeds, the horizon-$n$ expectation is
the sum over all ordered seed words of their product weights times the test of their map.
The first coordinate of the word is the most recent. No normalization is needed for the sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives walk context; the cylinder formula here is for specified maps, including
different seeds implementing the same map. -/
theorem words (n : ℕ) (F : (X → X) → ℝ) : avg p f n F = ∑ w : Fin n → D,
    (∏ i, p (w i)) * F ((List.ofFn w).foldr (fun a g ↦ f a ∘ g) id) := by
  induction n generalizing F with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ D)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _; rw [ih, mul_sum]; apply sum_congr rfl; intro w _
    simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]

private lemma addTime (m n : ℕ) (F : (X → X) → ℝ) : avg p f (m + n) F =
    avg p f m (fun g ↦ avg p f n (fun h ↦ F (g ∘ h))) := by
  induction m generalizing F with
  | zero => simp [avg]
  | succ m ih => rw [Nat.succ_add, avg, avg]; simp_rw [ih]; rfl

private lemma linear (n : ℕ) (F G : (X → X) → ℝ) :
    avg p f n (fun g ↦ F g + G g) = avg p f n F + avg p f n G := by
  simp [words, mul_add, sum_add_distrib]
private lemma scale (n : ℕ) (c : ℝ) (F : (X → X) → ℝ) :
    avg p f n (fun g ↦ c * F g) = c * avg p f n F := by
  simp only [words, mul_sum]; apply sum_congr rfl; intro w _; ring
private lemma const (h1 : ∑ a, p a = 1) (n : ℕ) (c : ℝ) : avg p f n (fun _ ↦ c) = c := by
  induction n with | zero => rfl | succ n ih => simp [avg, ih, ← sum_mul, h1]
private lemma mono (hp : ∀ a, 0 ≤ p a) (n : ℕ) {F G : (X → X) → ℝ} (h : ∀ g, F g ≤ G g) :
    avg p f n F ≤ avg p f n G := by
  simp only [words]
  exact sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun i _ ↦ hp _)

variable [Fintype X] [DecidableEq X]
private abbrev IsConst (g : X → X) := ∃ y, ∀ x, g x = y
private abbrev bad (g : X → X) : ℝ := if IsConst g then 0 else 1
private abbrev atom (y : X) (g : X → X) : ℝ := if ∀ x, g x = y then 1 else 0
private noncomputable abbrev C (n : ℕ) (y : X) := avg p f n (atom y)

/-- **Unresolved mass.** On finite states with decidable equality and finitely many map seeds
with real weights, this is the horizon-$n$ backward word expectation of the test that is $0$
on a map with a common output state (some $y$ with $g(x)=y$ for every $x$) and $1$ otherwise.
On the empty state space no such $y$ exists, so the test is $1$ there. When the weights are
nonnegative with total one, it is the probability that the composite of the first $n$ exposed
maps has no common output state. For a one-state space even the identity has one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 supplies finite-walk context. Coalescence of all possible starting states under
a common backward word is the event used here. -/
@[expose] noncomputable def unresolved (n : ℕ) :=
  avg p f n (fun g ↦ if ∃ y, ∀ x, g x = y then 0 else 1)

/-- **First-coalescence output cylinders.** With finitely many seeds with real weights and
finite states with decidable equality, the value at horizon zero is $1$ if every state equals
$y$ and $0$ otherwise. At horizon $n+1$ it is the weighted sum over the words whose newer
length-$n$ composite is nonconstant but becomes constant with value $y$ after adjoining the
next older seed. Earlier successful words do not reappear in this mass. These are raw weighted
sums; they are probabilities when the weights are nonnegative with total one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives the walk setting. The stopping cylinders for this backward sampler are
defined here, not prescribed by the source. -/
@[expose] noncomputable def first (y : X) : ℕ → ℝ
  | 0 => if ∀ x : X, x = y then 1 else 0
  | n + 1 => avg p f n (fun g ↦ ∑ a, if ¬(∃ z, ∀ x, g x = z) ∧ (∀ x, g (f a x) = y) then p a else 0)

/-- **Output mass at the stopping time.** For finitely many map seeds with real weights and
finite states with decidable equality, the value at $y$ is the sum, as a `tsum` (zero when the
series is not summable), of the first-coalescence cylinder masses with common output $y$ over
all lengths. When the weights are nonnegative with total one and some positive-length block
has unresolved mass below one, `perfect` shows that the series is summable and that these
values form a probability row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 gives finite-walk context. The exact stopped-output distribution and its
identification with stationarity are derived here. -/
noncomputable def output (y : X) := ∑' n, first p f y n

private lemma submult (hp : ∀ a, 0 ≤ p a) (m n : ℕ) : unresolved p f (m + n) ≤
    unresolved p f m * unresolved p f n := by
  change avg p f (m + n) bad ≤ _; rw [addTime]; rw [mul_comm]
  apply le_trans _ (scale p f m (unresolved p f n) bad).le
  apply mono p f hp; intro g
  by_cases e : IsConst g
  · rw [show bad g = 0 from ite_eq_left e, mul_zero]
    obtain ⟨z, hz⟩ := e
    have eq (h : X → X) : bad (g ∘ h) = 0 := ite_eq_left ⟨z, fun x ↦ hz _⟩
    simp_rw [eq]; simp [words]
  · rw [show bad g = 1 from ite_eq_right e, mul_one]; apply mono p f hp; intro h
    by_cases c : IsConst h
    · obtain ⟨z, hz⟩ := c; have cc : IsConst (g ∘ h) := ⟨g z, fun x ↦ congrArg g (hz x)⟩
      simp [bad, cc, show IsConst h from ⟨z, hz⟩]
    · simp [bad, c]; split_ifs <;> norm_num

private lemma bounds (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (n : ℕ) :
    unresolved p f n ∈ Set.Icc 0 1 := by
  constructor
  · rw [← const p f h1 n 0]; apply mono p f hp; intro g; split_ifs <;> norm_num
  · rw [← const p f h1 n 1]; apply mono p f hp; intro g; split_ifs <;> norm_num

/-- **One successful word certifies the block condition.** For finite states with decidable
equality and normalized nonnegative probabilities on finitely many seeds, a specified word
of positive product weight whose composite is constant makes the unresolved block mass
strictly less than one. This tests the supplied maps, not just the induced transition matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 gives row-walk context. Here the block condition is certified directly from a
positive coalescing cylinder. -/
theorem successful_word (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {m : ℕ} (w : Fin m → D)
    (hw : 0 < ∏ i, p (w i)) (hc : ∃ y, ∀ x, (List.ofFn w).foldr (fun a g ↦ f a ∘ g) id x = y) :
    unresolved p f m < 1 := by
  let good (g : X → X) : ℝ := if IsConst g then 1 else 0
  have pos : 0 < avg p f m good := by
    rw [words]; apply sum_pos' (fun v _ ↦ mul_nonneg (prod_nonneg fun i _ ↦ hp _) (by
      unfold good; split_ifs <;> norm_num))
    exact ⟨w, mem_univ _, by simpa only [good, ite_eq_left hc, mul_one] using hw⟩
  have eq := linear p f m good bad
  have e (g : X → X) : good g + bad g = 1 := by dsimp [good, bad]; split_ifs <;> norm_num
  simp_rw [e] at eq; rw [const p f h1] at eq; change avg p f m bad < 1; linarith

/-- **Geometric block tail and expected stopping cost.** For a normalized nonnegative law on
finite map seeds and finite states with decidable equality, suppose a block of $m>0$ maps has
unresolved probability $r<1$. At $km$ maps the probability of needing more is at most $r^k$.
The sum of the tails, the mean number of exposed maps, is at most $m/(1-r)$. No claim about
runtime for testing constancy is involved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Lemma 2.51 p. 37 concerns fixed-time regular-graph mixing; this geometric bound uses
independent coalescent blocks rather than a spectral assumption. -/
theorem cost (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {m : ℕ} (hm : 0 < m)
    (hr : unresolved p f m < 1) :
    (∀ k, unresolved p f (k * m) ≤ (unresolved p f m) ^ k) ∧ Summable (unresolved p f) ∧
      (∑' n, unresolved p f n) ≤ m / (1 - unresolved p f m) := by
  let q := unresolved p f; let r := q m
  have nn k := (bounds p f hp h1 k).1
  have blocks k : q (k * m) ≤ r ^ k := by
    induction k with | zero => simpa using (bounds p f hp h1 0).2 | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (submult p f hp _ _).trans (mul_le_mul_of_nonneg_right ih (nn _))
  have partSum (k : ℕ) : (∑ n ∈ range (k * m), q n) ≤ m * ∑ j ∈ range k, r ^ j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, sum_range_succ, mul_add]; apply add_le_add ih
      apply (sum_le_sum (g := fun _ ↦ r ^ k) (fun j _ ↦ ?_)).trans_eq (by simp)
      apply (submult p f hp _ _).trans
      exact (mul_le_of_le_one_right (nn _) (bounds p f hp h1 j).2).trans (blocks k)
  have bnd n : (∑ i ∈ range n, q i) ≤ m / (1 - r) := by
    have sub := range_mono (Nat.le_mul_of_pos_right n hm)
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ nn i)).trans
    apply (partSum n).trans; rw [div_eq_mul_inv]; gcongr
    rw [← tsum_geometric_of_lt_one (nn m) hr]
    exact (summable_geometric_of_lt_one (nn m) hr).sum_le_tsum _ (fun _ _ ↦ pow_nonneg (nn m) _)
  exact ⟨blocks, summable_of_sum_range_le nn bnd, Real.tsum_le_of_sum_range_le nn bnd⟩

variable [Nonempty X]

private lemma cylinder (h1 : ∑ a, p a = 1) (y : X) (n : ℕ) :
    ∑ k ∈ range (n + 1), first p f y k = C p f n y := by
  induction n with
  | zero => simp [first, C, avg, atom]
  | succ n ih =>
    rw [sum_range_succ, ih]; change avg p f n (atom y) + avg p f n _ = avg p f (n + 1) _
    rw [← linear, addTime]; apply congrArg (avg p f n); funext g
    simp only [avg, Function.comp_id, atom, mul_ite, mul_one, mul_zero, Function.comp_apply]
    by_cases e : IsConst g
    · obtain ⟨z, hz⟩ := e
      simp +contextual [hz, sum_ite_irrel, h1]
    · simp [IsConst] at e; simp [e]

omit [Nonempty X] in
private lemma first_nn (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (y : X) (n : ℕ) :
    0 ≤ first p f y n := by
  cases n with
  | zero => unfold first; split_ifs <;> norm_num
  | succ n => rw [← const p f h1 n 0]; apply mono p f hp; intro g
              apply sum_nonneg; intro a _; split_ifs <;> first | exact hp _ | exact le_rfl

private lemma cumulative (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (y : X) :
    Summable (first p f y) ∧ Tendsto (fun n ↦ C p f n y) atTop (nhds (output p f y)) := by
  have sm : Summable (first p f y) := by
    apply summable_of_sum_range_le (first_nn p f hp h1 y) (c := 1); intro n
    cases n with
    | zero => simp
    | succ n => rw [cylinder p f h1, ← const p f h1 n 1]; apply mono p f hp
                intro g; unfold atom; split_ifs <;> norm_num
  refine ⟨sm, ?_⟩
  exact (sm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    (fun n ↦ cylinder p f h1 y n)

/-- **Transition kernel induced by the seed weights.** On finite states with decidable
equality, the entry at $(x,y)$ is the sum of the weights $p_a$ over the seeds $a$ with
$f_a(x)=y$; the weights are arbitrary reals. When they are nonnegative with total one, each
row is a probability vector: from $x$ draw seed $a$ with probability $p_a$ and jump to
$f_a(x)$. Several seeds may lead to the same state, and self transitions are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 specifies row transitions; this seed representation is constructed here for the
backward sampler. -/
@[expose] noncomputable def kernel : Matrix X X ℝ := fun x y ↦ ∑ a, if f a x = y then p a else 0

private abbrev obs (x y : X) (g : X → X) : ℝ := if g x = y then 1 else 0
omit [Nonempty X] in
private lemma step (F : X → ℝ) (x : X) : (kernel p f *ᵥ F) x = ∑ a, p a * F (f a x) := by
  simp only [mulVec, dotProduct, kernel, sum_mul, ite_mul, zero_mul]; rw [sum_comm]; simp

omit [Nonempty X] in
private lemma fixedLaw (x y : X) (n : ℕ) : avg p f n (obs x y) = (kernel p f ^ n) x y := by
  have eq (k : ℕ) (F : X → ℝ) : avg p f k (fun g ↦ F (g x)) = (kernel p f ^ k *ᵥ F) x := by
    induction k generalizing x F with
    | zero => simp [avg]
    | succ k ih =>
      rw [avg, pow_succ, ← mulVec_mulVec]
      have e a := ih x (F ∘ f a)
      change (∑ a, p a * avg p f k (fun g ↦ (F ∘ f a) (g x))) = _
      simp_rw [e]; simp only [mulVec, dotProduct, mul_sum, Function.comp_apply]; rw [sum_comm]
      apply sum_congr rfl; intro z _
      rw [← mul_sum]; change _ = (kernel p f ^ k) x z * (kernel p f *ᵥ F) z
      rw [step, mul_sum]; apply sum_congr rfl; intro a _; ring
  have e := eq n (fun z ↦ if z = y then 1 else 0)
  simpa only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    using e

/-- **Exact stopped mass and finite approximation error.** With a nonempty finite state
space and normalized nonnegative seed probabilities, summing the first-coalescence cylinders
through $n$ gives exactly the mass of words already constant at $y$. Independently of $x$,
this partial sum lies below $P^n(x,y)$ and differs from it by at most the unresolved mass.
No conditioning on success by $n$ is made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 discusses matrix powers. This stopping-cylinder identity and comparison use the
order of the revealed maps, not a mixing theorem. -/
theorem cylinders (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (x y : X) (n : ℕ) :
    let s := ∑ k ∈ range (n + 1), first p f y k
    s = avg p f n (fun g ↦ if ∀ z, g z = y then 1 else 0) ∧ s ≤ (kernel p f ^ n) x y ∧
      (kernel p f ^ n) x y ≤ s + unresolved p f n := by
  intro s; rw [show s = _ from cylinder p f h1 y n]; refine ⟨rfl, ?_, ?_⟩
  · rw [← fixedLaw]; apply mono p f hp; intro g; dsimp [atom, obs]; split_ifs <;> grind
  · rw [← fixedLaw]; change _ ≤ avg p f n (atom y) + avg p f n bad; rw [← linear]
    apply mono p f hp; intro g; by_cases e : IsConst g
    · obtain ⟨z, hz⟩ := e; simp [obs, atom, bad, IsConst, hz]
    · simp [obs, atom, bad, ite_eq_right e]; split_ifs <;> norm_num

/-- **Perfect sampling at the backward stopping time.** On a nonempty finite state space
with decidable equality, take independent maps from a finite normalized nonnegative seed
law. Suppose some positive-length block has strictly positive coalescence probability. The
unconditional distribution summed over first-success cylinders is a stationary probability
row. From every start the actual kernel powers converge to this same output law.

Sources: James G. Propp and David B. Wilson, [*Exact sampling with coupled Markov chains and
applications to statistical mechanics*](https://www.stat.berkeley.edu/~aldous/206-RWG/RWGpapers/propp_wilson.pdf),
Random Structures & Algorithms 9 (1996), 223–252, §2.1, pp. 4–6 of the authors' 16 July
manuscript, the algorithm and Theorems 1–2 (not read; unverified), for the method
of stopping a backward composition of random maps once it is constant (coupling from the past).
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Lemma 2.51 p. 37, for the fixed-time distance from uniform on regular digraphs. The
cylinder identities and the exact stopped law are proved here; the explicit block-cost bound is
`cost`. -/
theorem perfect (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {m : ℕ} (hm : 0 < m)
    (hr : unresolved p f m < 1) :
    (∀ y, Summable (first p f y) ∧ 0 ≤ output p f y) ∧ (∑ y, output p f y) = 1 ∧
    output p f ᵥ* kernel p f = output p f ∧ ∀ x y, Tendsto (fun n : ℕ ↦ (kernel p f ^ n) x y)
      atTop (nhds (output p f y)) := by
  let P := kernel p f
  have ds : P ∈ rowStochastic ℝ X := mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦
    sum_nonneg (fun a _ ↦ by split_ifs <;> first | exact hp _ | exact le_rfl), fun i ↦ by
      dsimp [P, kernel]; rw [sum_comm]; simp [h1]⟩
  have endLaw (x y : X) : Tendsto (fun n : ℕ ↦ (P ^ n) x y) atTop (nhds (output p f y)) := by
    have lim := (cumulative p f hp h1 y).2
    have tail := (cost p f hp h1 hm hr).2.1.tendsto_atTop_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim (by simpa using lim.add tail)
      (fun n ↦ by simpa only [cylinder p f h1] using (cylinders p f hp h1 x y n).2.1)
      (fun n ↦ by simpa only [cylinder p f h1] using (cylinders p f hp h1 x y n).2.2)
  let x : X := Classical.arbitrary _
  refine ⟨fun y ↦ ⟨(cumulative p f hp h1 y).1, tsum_nonneg (first_nn p f hp h1 y)⟩, ?_, ?_, endLaw⟩
  · have h := tendsto_finsetSum univ (fun y _ ↦ endLaw x y)
    have e n : ∑ y, (P ^ n) x y = 1 :=
      sum_row_of_mem_rowStochastic ((rowStochastic ℝ _).pow_mem ds n) x
    simp_rw [e] at h; exact tendsto_nhds_unique h tendsto_const_nhds
  · funext y; have h := tendsto_finsetSum univ (fun z _ ↦ (endLaw x z).mul_const (P z y))
    have h' := (endLaw x y).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h (h'.congr (fun n ↦ by simp [pow_succ, Matrix.mul_apply]))

/-- **Uniqueness of the stationary output law.** For a nonempty finite state space with
decidable equality, normalized nonnegative weights on finitely many map seeds, and a
positive-length block that can coalesce with positive probability, every stationary
probability row equals the sum of first-success output masses. Nonnegativity of the row
is not needed in the proof: stationarity and unit total mass suffice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 gives row evolution. This uniqueness conclusion comes from backward coalescence,
not a symmetry or uniform-stationarity assumption. -/
theorem unique (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {m : ℕ} (hm : 0 < m)
    (hr : unresolved p f m < 1) (π : X → ℝ) (hn : ∑ x, π x = 1)
    (hs : π ᵥ* kernel p f = π) : π = output p f := by
  let P := kernel p f; have eff (n : ℕ) : π ᵥ* P ^ n = π := by
    induction n with | zero => simp | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hs]
  funext y; have lim := (perfect p f hp h1 hm hr).2.2.2
  have h := tendsto_finsetSum univ (fun x _ ↦ (lim x y).const_mul (π x))
  have e n : (∑ x, π x * (kernel p f ^ n) x y) = π y := congrFun (eff n) y
  simp_rw [e] at h; rw [← sum_mul, hn, one_mul] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

end MathlibExt.Probability.BackwardSample
