/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.CommuteTime
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.Probability.MarkovChain.AdditiveDrift
import Mathlib.Tactic

/-!
# First-visit expectations and unit-current potentials

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and Theorem 2.49, p. 35; §2.5, Problem 2.9(4), pp. 43–44. The book defines
a half-probability hitting threshold, bounds it on undirected graphs and asks about a variational
eigenvalue formula. The weighted reversible commute identity is derived here, not attributed to
that threshold bound. The electrical identities, with loops counted once, are those of R. Lyons and
Y. Peres, *Probability on Trees and Networks*, §2.7, Proposition 2.20 and Corollary 2.21 (not
read; unverified).

When `walk c` is stochastic, the clipped means `truncated` are the partial sums of
`Matrix.hittingSurvival` for the walk and the target `{b}` (`truncated_eq_sum_hittingSurvival`),
and `hit` agrees with the finite `Matrix.expectedHittingTime` on networks
(`expectedHittingTime_walk`).

Related results: `EndpointMapMultigraph.hitting_time_identity` and
`EndpointMapMultigraph.commute_time_identity` assume a connected multigraph with positive
conductances and take as hitting times any solution of the first-step equations
(`IsHittingTimeSolution`). Only the latter assumes looplessness. Here loops are allowed as
holds, and the potentials are identified
with the clipped path expectations of the actual walk.
-/

public section

namespace MathlibExt.Probability.ReversibleCommute

open Matrix Finset EndpointMapMultigraph Filter

variable {V : Type*} [Fintype V] [DecidableEq V] (c : Matrix V V ℝ)
private abbrev deg (i : V) := ∑ k, c i k
private abbrev vol := ∑ i, deg c i
private noncomputable abbrev mass (e : V × V) := c e.1 e.2 / 2
private noncomputable abbrev L := laplacian Prod.fst Prod.snd (mass c)
private abbrev delta (j : V) : V → ℝ := Pi.single j 1

/-- **Conductance hypotheses.** On finite states with decidable equality, use symmetric
nonnegative real conductances, positive row totals and connectivity by positive entries.
A diagonal entry contributes once to its row total and volume; an undirected nonloop edge
contributes at both endpoints. Parallel conductances can be added in each matrix entry.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 treats graph walks with edge multiplicities. The real weighted network and its
holding convention are used here. -/
@[expose] def Network : Prop := c.IsSymm ∧ (∀ i j, 0 ≤ c i j) ∧ (∀ i, 0 < ∑ j, c i j) ∧
  ∀ i j, Relation.ReflTransGen (fun x y ↦ 0 < c x y) i j

/-- **Normalized network walk.** On finite states, the transition from $i$ to $j$ is the
real conductance $c_{ij}$ divided by the total incident conductance at $i$, including holds.
When that total is zero, the row of `walk` is zero (division by zero gives zero), so it is not
stochastic. Nonnegative entries and positive row totals suffice for a stochastic walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 normalizes outgoing multiplicities. For nonnegative conductances with positive
row totals, symmetry makes the walk reversible with degree weights. -/
@[expose] noncomputable def walk : Matrix V V ℝ := fun i j ↦ c i j / ∑ k, c i k

omit [DecidableEq V] in
private lemma row (hc : Network c) (i : V) : ∑ j, walk c i j = 1 := by
  simp only [walk, ← sum_div, div_self (hc.2.2.1 i).ne']
omit [DecidableEq V] in
private lemma nn (hc : Network c) (i j : V) : 0 ≤ walk c i j :=
  div_nonneg (hc.2.1 _ _) (hc.2.2.1 _).le

omit [DecidableEq V] in
/-- **Detailed balance of the network walk.** On a finite state space, for a symmetric real
conductance matrix whose row totals are all nonzero, each row total times the normalized
entry $P_{ij}$ equals the reverse flux: $d_i\,P_{ij} = d_j\,P_{ji}$. With nonnegative
conductances, $P_{ij}$ is a step probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 gives the row convention. The invariant row weights need not be uniform; no vertex
equality test is used in the identity. -/
theorem balance (hs : c.IsSymm) (hd : ∀ i, ∑ k, c i k ≠ 0) (i j : V) :
    (∑ k, c i k) * walk c i j = (∑ k, c j k) * walk c j i := by
  simp only [walk]; field_simp [hd i, hd j]; exact (hs.apply j i)

omit [DecidableEq V] in
variable {c} in
/-- **Detailed balance for a network.** Under `Network c`, $d_i\,P_{ij} = d_j\,P_{ji}$ for all
states $i, j$, where $d$ is the row total and $P$ the network walk.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §2.4.2 p. 36 gives
the row convention. -/
theorem Network.balance (hc : Network c) (i j : V) :
    (∑ k, c i k) * walk c i j = (∑ k, c j k) * walk c j i :=
  ReversibleCommute.balance c hc.1 (fun i ↦ (hc.2.2.1 i).ne') i j

/-- **Weight and duration of a stopped observation.** On a finite state set with decidable
equality, start at $i$, target $b$, and record $n$ arrivals. The first component is the
product of the walk entries (transition probabilities when the walk is stochastic), even
after a visit; the second is the first visit time clipped at $n$. Starting at $b$ costs zero,
even for a nonempty word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 2.48 p. 35 uses visits by a fixed horizon. This pair records a pathwise clipped first
visit rather than the book's median threshold. -/
@[expose] noncomputable def observe (b i : V) : (n : ℕ) → (Fin n → V) → ℝ × ℕ
  | 0, _ => (1, 0)
  | n + 1, w => let z := observe b (w 0) n (fun k ↦ w k.succ)
              (walk c i (w 0) * z.1, if i = b then 0 else z.2 + 1)

/-- **Weighted clipped first visit.** For finite vertices with decidable equality, sum
$T_b∧n$ over arrival words of length $n$ from $i$, weighted by their walk products. This is
an expectation when the walk is stochastic, as it is under the network hypotheses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives the finite-walk setting. For a stochastic walk the clipped expectations
and their limit are used here for the mean, not a probability threshold. -/
@[expose] noncomputable def truncated (b i : V) (n : ℕ) : ℝ :=
  ∑ w : Fin n → V, (observe c b i n w).1 * (observe c b i n w).2

/-- **Mean first hitting time.** On finite states with decidable equality, `hit c i b` is the
real supremum $\sup_n$ `truncated c b i n` of the weighted sums. For a stochastic walk these
are clipped path expectations. If unbounded, their real supremum is zero, not the infinite
mean: for $c$ the identity matrix (a walk
that always holds) and $i \ne b$, the clipped means are $n$, the extended mean is infinite and
`hit c i b = 0`. On connected networks the clipped means converge to `hit c i b` (`first_visit`),
which equals the finite `Matrix.expectedHittingTime` (`expectedHittingTime_walk`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 2.48 p. 35 discusses expected time as an alternative to the median convention. Here
the target itself has zero first hitting time. -/
noncomputable def hit (i b : V) := ⨆ n, truncated c b i n

omit [DecidableEq V] in
private lemma words {n : ℕ} (F : (Fin (n + 1) → V) → ℝ) :
    ∑ w, F w = ∑ j, ∑ u : Fin n → V, F (Fin.cons j u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp, Fintype.sum_prod_type]; rfl

/-- **Conditional trajectory law.** On finite states with decidable equality, if the walk of
a real matrix $c$ has nonnegative entries and rows summing to one, then all word weights are
nonnegative and sum to one at every start and horizon, for every target.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 describes row probabilities; these finite path weights are normalized here for
weighted reversible chains. -/
theorem law (hn : ∀ i j, 0 ≤ walk c i j) (hr : ∀ i, ∑ j, walk c i j = 1) (b i : V) (n : ℕ) :
    (∀ w, 0 ≤ (observe c b i n w).1) ∧ ∑ w, (observe c b i n w).1 = 1 := by
  induction n generalizing i with
  | zero => simp [observe]
  | succ n ih =>
    refine ⟨fun w ↦ mul_nonneg (hn _ _) ((ih _).1 _), ?_⟩
    rw [words]
    simp only [observe, Fin.cons_zero, Fin.cons_succ, ← mul_sum, (ih _).2, mul_one, hr]

variable {c} in
/-- **Conditional trajectory law for a network.** Under `Network c`, all word weights are
nonnegative and sum to one at every start, target and horizon.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §2.4.2 p. 36
describes row probabilities. -/
theorem Network.law (hc : Network c) (b i : V) (n : ℕ) :
    (∀ w, 0 ≤ (observe c b i n w).1) ∧ ∑ w, (observe c b i n w).1 = 1 :=
  ReversibleCommute.law c (nn c hc) (row c hc) b i n

private lemma recStep' (hn : ∀ i j, 0 ≤ walk c i j) (hr : ∀ i, ∑ j, walk c i j = 1) (b i : V)
    (n : ℕ) : truncated c b i (n + 1) =
    if i = b then 0 else 1 + ∑ j, walk c i j * truncated c b j n := by
  unfold truncated; rw [words]; by_cases e : i = b
  · simp [observe, e]
  simp only [observe, Fin.cons_zero, Fin.cons_succ, ite_eq_right e, Nat.cast_succ, mul_assoc,
    mul_add, mul_one, sum_add_distrib, ← mul_sum, (law c hn hr _ _ _).2, hr]; ring

private lemma recStep (hc : Network c) (b i : V) (n : ℕ) : truncated c b i (n + 1) =
    if i = b then 0 else 1 + ∑ j, walk c i j * truncated c b j n :=
  recStep' c (nn c hc) (row c hc) b i n

/-- **Clipped means are partial survival sums.** On finite states with decidable equality, if
the walk of a real matrix $c$ has nonnegative entries and rows summing to one, then for every
target $b$, start $i$ and horizon $n$, `truncated c b i n` equals
$\sum_{t<n}$ `Matrix.hittingSurvival (walk c) {b} t i`.

Source: derived here, from the first-step recursions of both sides. -/
theorem truncated_eq_sum_hittingSurvival (hn : ∀ i j, 0 ≤ walk c i j)
    (hr : ∀ i, ∑ j, walk c i j = 1) (b i : V) (n : ℕ) :
    truncated c b i n = ∑ t ∈ range n, hittingSurvival (walk c) {b} t i := by
  induction n generalizing i with
  | zero => simp [truncated, observe]
  | succ n ih =>
    rw [recStep' c hn hr]; split_ifs with e
    · subst e
      exact (sum_eq_zero fun t _ ↦ hittingSurvival_of_mem (Set.mem_singleton i) t).symm
    · rw [sum_range_succ_hittingSurvival (by simpa using e)]; simp only [ih]

private lemma applyL (hc : Network c) (f : V → ℝ) (x : V) :
    (L c *ᵥ f) x = deg c x * (f x - (walk c *ᵥ f) x) := by
  have pair (j : V) : c j x = c x j := hc.1.apply x j
  have wd : weightedDegree Prod.fst Prod.snd (mass c) x = deg c x := by
    simp only [weightedDegree, Fintype.sum_prod_type, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib]
    rw [sum_comm (f := fun u v ↦ if u = x then mass c (u, v) else 0)]
    simp [mass, deg, pair, ← sum_div]
  have ns : neighbourSum Prod.fst Prod.snd (mass c) f x = ∑ j, c x j * f j := by
    simp only [neighbourSum, Fintype.sum_prod_type, sum_add_distrib]
    rw [sum_comm (f := fun u v ↦ if u = x then mass c (u, v) * f v else 0)]
    simp [mass, pair, div_mul_eq_mul_div, ← sum_div]
  rw [laplacian_mulVec_apply, wd, ns]
  simp only [mulVec, dotProduct, walk, div_mul_eq_mul_div, ← sum_div]
  dsimp [deg]; field_simp [(hc.2.2.1 x).ne']

private lemma sumL (f : V → ℝ) : ∑ i, (L c *ᵥ f) i = 0 := by
  rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose, laplacian_transpose,
    laplacian_mulVec_one, zero_dotProduct]

private noncomputable abbrev pin (b : V) := L c + diagonal (delta b)
private lemma unitPin (hc : Network c) (b : V) : IsUnit (pin c b).det := by
  apply ((pin c b).isUnit_iff_isUnit_det).mp; apply mulVec_injective_iff_isUnit.mp
  suffices ∀ f : V → ℝ, pin c b *ᵥ f = 0 → f = 0 by
    intro f g e; apply sub_eq_zero.mp; apply this; rw [mulVec_sub, e, sub_self]
  intro f hf; have eq i := congrFun hf i
  simp only [pin, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply] at eq
  have sum : ∑ i, ((L c *ᵥ f) i + delta b i * f i) = 0 := by simp [eq]
  simp only [sum_add_distrib, sumL, zero_add, delta, Pi.single_apply, ite_mul, one_mul,
    zero_mul] at sum
  have fb : f b = 0 := by simpa using sum
  have lf : L c *ᵥ f = 0 := by
    funext i; by_cases e : i = b <;> simpa [delta, e, fb, Pi.single_apply] using eq i
  have en := dotProduct_mulVec_laplacian Prod.fst Prod.snd (mass c) f
  rw [lf, dotProduct_zero] at en
  have nnw (e : V × V) := div_nonneg (hc.2.1 e.1 e.2) (by norm_num : (0 : ℝ) ≤ 2)
  have point := (sum_eq_zero_iff_of_nonneg (fun e _ ↦ mul_nonneg (nnw e) (sq_nonneg _))).mp en.symm
  have along {i j : V} (h : 0 < c i j) : f i = f j := by
    have z := point (i, j) (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (half_pos h).ne'))
  funext i; apply Eq.trans _ fb
  exact (hc.2.2.2 i b).trans_induction_on (fun _ ↦ rfl) (fun h ↦ along h) (fun _ _ ↦ Eq.trans)

private abbrev rhs (b i : V) := deg c i - vol c * delta b i
private noncomputable abbrev potential (b : V) := (pin c b)⁻¹ *ᵥ rhs c b
private lemma poisson (hc : Network c) (b : V) :
    potential c b b = 0 ∧ L c *ᵥ potential c b = rhs c b := by
  have e : pin c b *ᵥ potential c b = rhs c b := by
    rw [potential, mulVec_mulVec, mul_nonsing_inv _ (unitPin c hc b), one_mulVec]
  have each i := congrFun e i
  simp only [pin, add_mulVec, Pi.add_apply, mulVec_diagonal] at each
  have s := sum_congr (s₁ := univ) rfl (fun i _ ↦ each i)
  have z : potential c b b = 0 := by
    simp only [sum_add_distrib, sumL, zero_add] at s
    simpa [rhs, sum_sub_distrib, delta, Pi.single_apply, ite_mul, mul_ite, vol] using s
  refine ⟨z, funext fun i ↦ ?_⟩
  by_cases h : i = b <;> simpa [delta, h, z, Pi.single_apply] using each i

private lemma off (hc : Network c) (b i : V) (h : i ≠ b) :
    potential c b i = 1 + (walk c *ᵥ potential c b) i := by
  have e := congrFun (poisson c hc b).2 i; rw [applyL c hc] at e
  simp only [rhs, delta, Pi.single_apply, h, ite_false, mul_zero, sub_zero] at e
  have := mul_left_cancel₀ (hc.2.2.1 i).ne' (e.trans (mul_one _).symm); linarith

private lemma solution (hc : Network c) (b : V) (f : V → ℝ) (fb : f b = 0)
    (fs : ∀ i, i ≠ b → f i = 1 + (walk c *ᵥ f) i) : f = potential c b := by
  have inj := mulVec_injective_iff_isUnit.mpr ((pin c b).isUnit_iff_isUnit_det.mpr (unitPin c hc b))
  apply inj; rw [potential, mulVec_mulVec, mul_nonsing_inv _ (unitPin c hc b), one_mulVec]
  have u (i : V) (hi : i ≠ b) : (L c *ᵥ f) i = rhs c b i := by
    rw [applyL c hc, fs i hi]; simp [rhs, delta, hi]
  have total : ∑ i, ((L c *ᵥ f) i - rhs c b i) = 0 := by
    simp [sum_sub_distrib, sumL, rhs, delta, Pi.single_apply, mul_ite, vol]
  rw [sum_eq_single b (fun i _ hi ↦ sub_eq_zero.mpr (u i hi)) (by simp)] at total
  funext i; simp only [pin, add_mulVec, Pi.add_apply, mulVec_diagonal, delta, Pi.single_apply]
  by_cases hi : i = b
  · subst i; simpa [fb] using sub_eq_zero.mp total
  · simpa [hi] using u i hi

/-- **Convergence of actual first-hit expectations and the Dirichlet equations.** For a
finite state space with decidable equality, a target $b$ and symmetric nonnegative real
conductances with positive row totals and connected positive support, every starting state's
clipped path expectations converge to a finite mean. It is zero at $b$ and is one plus the
one-step average off $b$. The start and target themselves ensure the space is nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 2.48 and Theorem 2.49 p. 35 bound a half-probability threshold. Finiteness and the
mean equations for weighted walks are proved here. -/
theorem first_visit (hc : Network c) (b : V) :
    (∀ i, Tendsto (truncated c b i) atTop (nhds (hit c i b))) ∧ hit c b b = 0 ∧
    ∀ i, i ≠ b → hit c i b = 1 + (walk c *ᵥ fun k ↦ hit c k b) i := by
  let _ : Nonempty V := ⟨b⟩
  let h := potential c b
  have hz := (poisson c hc b).1
  have pos i : 0 ≤ h i := by
    obtain ⟨m, hm⟩ := Finite.exists_min h; by_cases e : m = b
    · subst m; exact hz ▸ hm i
    have le : h m ≤ (walk c *ᵥ h) m := calc
      h m = ∑ k, walk c m k * h m := by rw [← sum_mul, row c hc, one_mul]
      _ ≤ _ := sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hm k) (nn c hc _ _)
    have eq : h m = 1 + (walk c *ᵥ h) m := off c hc b m e; linarith
  have upper n i : truncated c b i n ≤ h i := by
    induction n generalizing i with
    | zero => simpa [truncated, observe] using pos i
    | succ n ih =>
      rw [recStep c hc]; split_ifs with e
      · exact pos i
      rw [show h i = _ from off c hc b i e]; apply add_le_add_right
      exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k) (nn c hc _ _)
  have mono n i : truncated c b i n ≤ truncated c b i (n + 1) := by
    induction n generalizing i with
    | zero =>
      rw [recStep c hc]; simp only [truncated, observe, Nat.cast_zero, mul_zero, sum_const_zero]
      split_ifs <;> norm_num
    | succ n ih =>
      rw [recStep c hc b i (n + 1), recStep c hc b i n]; split_ifs
      · exact le_rfl
      apply add_le_add_right
      exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k) (nn c hc _ _)
  have lim i : Tendsto (truncated c b i) atTop (nhds (hit c i b)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n ↦ mono n i))
      ⟨h i, fun _ ⟨n, e⟩ ↦ e ▸ upper n i⟩
  refine ⟨lim, ?_, fun i hi ↦ ?_⟩
  · have eq n : truncated c b b n = 0 := by cases n <;> simp [truncated, observe]
    exact tendsto_nhds_unique (lim b) (tendsto_const_nhds.congr fun n ↦ (eq n).symm)
  · have t := tendsto_finsetSum univ (fun k _ ↦ (lim k).const_mul (walk c i k))
    apply tendsto_nhds_unique ((lim i).comp (tendsto_add_atTop_nat 1))
    exact (tendsto_const_nhds.add t).congr fun n ↦ (by simp [recStep c hc, hi])

/-- **Hitting times through the survival-sum API.** On a finite connected network of symmetric
nonnegative real conductances with positive row totals and decidable state equality, for every
target $b$ and start $i$, `Matrix.expectedHittingTime (walk c) {b} i` is finite and equals
`ENNReal.ofReal (hit c i b)`.

Source: derived here, from `truncated_eq_sum_hittingSurvival` and `first_visit`. -/
theorem expectedHittingTime_walk (hc : Network c) (b i : V) :
    expectedHittingTime (walk c) {b} i ≠ ⊤ ∧
      expectedHittingTime (walk c) {b} i = ENNReal.ofReal (hit c i b) := by
  let f t := hittingSurvival (walk c) {b} t i
  have f0 t : 0 ≤ f t := hittingSurvival_nonneg (nn c hc) t i
  have eq n : truncated c b i n = ∑ t ∈ range n, f t :=
    truncated_eq_sum_hittingSurvival c (nn c hc) (row c hc) b i n
  have lim := (first_visit c hc b).1 i
  obtain ⟨M, hM⟩ := lim.bddAbove_range
  have sm : Summable f :=
    summable_of_sum_range_le f0 fun n ↦ (eq n) ▸ hM ⟨n, rfl⟩
  have ts : ∑' t, f t = hit c i b :=
    tendsto_nhds_unique sm.hasSum.tendsto_sum_nat (lim.congr eq)
  have e : expectedHittingTime (walk c) {b} i = ENNReal.ofReal (hit c i b) := by
    rw [← ts, ENNReal.ofReal_tsum_of_nonneg f0 sm]; rfl
  exact ⟨e ▸ ENNReal.ofReal_ne_top, e⟩

/-- **Unique Poisson potential for actual hitting times.** In a connected finite network
with nonnegative symmetric real conductances, positive weighted degrees and decidable state
equality, a potential grounded at $b$ satisfying the unit-time first-step equations is the
actual mean. Its Laplacian is $d-\mathrm{vol}\,δ_b$, even at the target. The endpoint network
uses ordered pairs with weights $c_{ij}/2$, so its energy counts each physical edge once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.9(4) pp. 43–44 asks about spectral gap and energy for regular graphs, not this weighted
Poisson equation or its probabilistic identification. -/
theorem hitting_potential (hc : Network c) (b : V) :
    laplacian Prod.fst Prod.snd (fun e : V × V ↦ c e.1 e.2 / 2) *ᵥ (fun i ↦ hit c i b) =
      (fun i ↦ (∑ k, c i k) - (∑ x, ∑ k, c x k) * (Pi.single b 1 : V → ℝ) i) ∧
    ∀ f : V → ℝ, f b = 0 → (∀ i, i ≠ b → f i = 1 + (walk c *ᵥ f) i) → f = fun i ↦ hit c i b := by
  obtain ⟨_, z, r⟩ := first_visit c hc b
  have eq := solution c hc b (fun i ↦ hit c i b) z r
  exact ⟨eq.symm ▸ (poisson c hc b).2, fun f fb fs ↦ (solution c hc b f fb fs).trans eq.symm⟩

/-- **One-way mean from a unit-current voltage.** On finite states with decidable equality,
symmetric nonnegative conductances, positive row totals and connected positive support, let
$v$ vanish at $b$ and have Laplacian $δ_a - δ_b$ for the endpoint network with weights
$c_{ij}/2$. Then `hit c a b` $= \sum_x d_x v_x$, where $d_x$ is the row total of $c$ at $x$.
For distinct $a, b$, $v$ is the voltage of a unit current from $a$ to $b$ grounded at $b$; for
$a = b$ the net injection is zero, so $v = 0$ and both sides are zero.

Sources: R. Lyons and Y. Peres, *Probability on Trees and Networks*, §2.7,
Proposition 2.20 (not read; unverified), for the electrical identity; Salil P. Vadhan,
*Pseudorandomness*, published December 2012 version, Problem 2.9(4) pp. 43–44, for the walk
context. -/
theorem voltage (hc : Network c) (a b : V) (v : V → ℝ) (hb : v b = 0)
    (hv : laplacian Prod.fst Prod.snd (fun e : V × V ↦ c e.1 e.2 / 2) *ᵥ v =
      Pi.single a 1 - Pi.single b 1) : hit c a b = ∑ x, (∑ k, c x k) * v x := by
  let h i := hit c i b
  have hl : L c *ᵥ h = rhs c b := (hitting_potential c hc b).1
  have eq : h ⬝ᵥ (L c *ᵥ v) = v ⬝ᵥ (L c *ᵥ h) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, laplacian_transpose, dotProduct_comm]
  rw [hv, hl, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one,
    show h b = 0 from (first_visit c hc b).2.1, sub_zero] at eq
  apply eq.trans
  simp [rhs, delta, dotProduct, mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, hb, mul_comm]

/-- **Commute time equals network volume times effective resistance.** On finite vertices
with decidable equality, take symmetric nonnegative real conductances with positive row
totals and connected positive support. For any $a, b$,
`hit c a b + hit c b a` $= \mathrm{vol}\,R_{ab}$, where $\mathrm{vol} = \sum_{x,y} c_{xy}$ and
$R_{ab}$ is `effectiveResistance` of the endpoint network with weights $c_{ij}/2$ on ordered
pairs. For distinct $a, b$, $R_{ab}$ is the reciprocal of the minimum energy of a potential
equal to $0$ at $a$ and $1$ at $b$. For $a = b$ no such potential exists and $R_{aa} = 0$ by
convention; both sides are zero. A diagonal entry $c_{ii}$ is counted once in the volume and
not at all in the energy.

Sources: R. Lyons and Y. Peres, *Probability on Trees and Networks*, §2.7,
Proposition 2.20 and Corollary 2.21 (not read; unverified), for the electrical identity;
Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §2.4.2 Theorem 2.49 p. 35
and §2.5 Problem 2.9(4) pp. 43–44, for the walk context. -/
theorem commute (hc : Network c) (a b : V) :
    hit c a b + hit c b a = (∑ x, ∑ y, c x y) *
      effectiveResistance Prod.fst Prod.snd (fun e : V × V ↦ c e.1 e.2 / 2) a b := by
  by_cases hab : a = b
  · subst b
    have empty : {q | ∃ u : V → ℝ, u a = 0 ∧ u a = 1 ∧ q = u ⬝ᵥ (L c *ᵥ u)} = ∅ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u h0 h1; exact (zero_ne_one (h0.symm.trans h1)).elim
    simp [effectiveResistance, effectiveConductance, empty, (first_visit c hc a).2.1]
  let g (i : V) := hit c i b; let h (i : V) := hit c i a
  let v := (vol c)⁻¹ • (g - h)
  have pos : 0 < vol c := sum_pos' (fun i _ ↦ (hc.2.2.1 i).le) ⟨a, mem_univ _, hc.2.2.1 _⟩
  have curr : L c *ᵥ v = delta a - delta b := by
    rw [show v = (vol c)⁻¹ • (g - h) from rfl, mulVec_smul, mulVec_sub,
      show L c *ᵥ g = _ from (hitting_potential c hc b).1,
      show L c *ᵥ h = _ from (hitting_potential c hc a).1]
    funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, delta]; change
      (vol c)⁻¹ * ((deg c i - vol c * _) - (deg c i - vol c * _)) = _
    field_simp [pos.ne']; ring
  have res := (effectiveResistance_eq_sub_of_laplacian_mulVec Prod.fst Prod.snd
    (w := mass c) (fun e ↦ div_nonneg (hc.2.1 _ _) (by norm_num)) hab curr).1
  change _ = vol c * effectiveResistance _ _ (mass c) a b; rw [res]
  simp only [v, g, h, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,(first_visit c hc a).2.1,
    (first_visit c hc b).2.1, sub_zero, zero_sub]; field_simp; ring

end MathlibExt.Probability.ReversibleCommute
