/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainSymmetrization
public import MathlibExt.Probability.MarkovChain.AbsorptionPath
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import MathlibExt.Probability.ProbabilityMassFunction.SeparationDistance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite Siegmund dual and its absorption profile

Cumulative transition probabilities on a finite line determine a dual kernel by taking
successive differences in the initial state. Its rows can lose mass. For a stochastically
monotone kernel the cemetery completion is stochastic. For the stochastically monotone
reversal of a chain with a strictly positive stationary law, weighting by the stationary
cumulative distribution makes an absorbing chain on the original line. It gives an exact
separation profile for the original chain started from the stationary law conditioned on
a nonempty lower interval, not just an upper bound.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*,
2002, 2014 recompilation,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205)
for the birth–death dual-tail identity. D. A. Levin and Y. Peres, with contributions by
E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §§6.4 and 6.7, for separation
and optimal strong stationary times. The finite difference and normalization proofs here
are discrete time. No joint realization of a stopping time on the forward path is used.
-/

noncomputable section
open Matrix Finset ProbabilityTheory MetaMathlibExt
open scoped Matrix ENNReal
namespace MathlibExt.Probability.Siegmund

variable {n : ℕ}
local notation "V" => Fin (n + 1)
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

/-- **Lower-interval transition probability.** For a real matrix $Q$ on the ordered states
$0,\ldots,N$, sum row $i$ over the states at most $j$. When $Q$ is stochastic, this sum is the
probability of a transition from $i$ into $[0,j]$.

Source: the left side of the dual-tail identity in Aldous and Fill,
[§5.4, p. 205](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
@[expose] public def cdf (Q : M) (i j : V) : ℝ := ∑ k, if k ≤ j then Q i k else 0

/-- **Siegmund difference kernel.** Row $j$, column $k$ is $F(k,j)-F(k+1,j)$,
where $F$ is the cumulative row of $Q$ and the row beyond the top is zero. Before
completion or normalization this need not be a stochastic matrix.

Source: finite discrete-time construction derived here from Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
@[expose] public def dual (Q : M) : M := Matrix.of fun j k ↦
  cdf Q k j - Fin.lastCases 0 (fun a : Fin n ↦ cdf Q a.succ j) k

private def tail (f : V → ℝ) (i : V) := ∑ k, if i ≤ k then f k else 0
private lemma tail_last (f : V → ℝ) : tail f (Fin.last n) = f (Fin.last n) := by
  simp [tail, Fin.last_le_iff]
private lemma tail_step (f : V → ℝ) (i : Fin n) :
    tail f i.castSucc = f i.castSucc + tail f i.succ := by
  have split (k : V) : (if i.castSucc ≤ k then f k else 0) =
      (if k = i.castSucc then f k else 0) + (if i.succ ≤ k then f k else 0) := by
    rcases lt_trichotomy k i.castSucc with lt | eq | gt
    · simp [lt.not_ge, lt.ne, (lt.trans i.castSucc_lt_succ).not_ge]
    · simp [eq, i.castSucc_lt_succ.not_ge]
    · simp [gt.le, gt.ne', Fin.castSucc_lt_iff_succ_le.mp gt]
  simp [tail, split, sum_add_distrib]
private lemma tail_anti {f : V → ℝ} (h : ∀ k, 0 ≤ f k) : Antitone (tail f) := by
  intro a b ab; apply sum_le_sum; intro k _; by_cases hb : b ≤ k
  · simp [hb, ab.trans hb]
  · by_cases ha : a ≤ k <;> simp [ha, hb, h]

/-- **Dual row tails are the forward cumulative probabilities.** For any real matrix $Q$, summing
row $j$ of `dual Q` over $k\ge i$ recovers the cumulative sum $F(i,j)$ of row $i$ of $Q$ up to
$j$. In particular, the sum of row $j$ of the dual is $F(0,j)$, not necessarily one. No positivity
hypothesis is needed for this identity.

Source: one-step form of Aldous and Fill's
[§5.4 duality](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205),
proved here by finite telescoping. -/
public theorem dual_tail (Q : M) (j i : V) :
    (∑ k, if i ≤ k then dual Q j k else 0) = cdf Q i j := by
  change tail (dual Q j) i = _
  induction i using Fin.reverseInduction with
  | last => simp [tail_last, dual]
  | cast i ih => rw [tail_step, ih]; simp [dual]

private lemma dual_sum (Q : M) (j : V) : ∑ k, dual Q j k = cdf Q 0 j := by
  simpa using dual_tail Q j 0
private lemma cdf_top {Q : M} (hQ : Q ∈ rowStochastic ℝ V) (i : V) :
    cdf Q i (Fin.last n) = 1 := by simpa [cdf, Fin.le_last] using sum_row_of_mem_rowStochastic hQ i
private lemma cdf_le {Q : M} (hQ : Q ∈ rowStochastic ℝ V) (i j : V) : cdf Q i j ≤ 1 := by
  rw [← sum_row_of_mem_rowStochastic hQ i]; apply sum_le_sum; intro k _
  split_ifs; exacts [le_rfl, nonneg_of_mem_rowStochastic hQ]

/-- **Monotonicity is equivalent to nonnegative dual entries.** A stochastic matrix has
nonnegative dual entries if and only if its lower-tail probabilities are antitone
in the starting state at every threshold.

Source: finite difference criterion derived here for the order duality in Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
public theorem dual_nonneg_iff {Q : M} (hQ : Q ∈ rowStochastic ℝ V) :
    (∀ j k, 0 ≤ dual Q j k) ↔ ∀ j, Antitone (fun i ↦ cdf Q i j) := by
  constructor
  · intro h j a b ab; change cdf Q b j ≤ cdf Q a j
    rw [← dual_tail Q j b, ← dual_tail Q j a]
    exact tail_anti (h j) ab
  · intro h j k; induction k using Fin.lastCases with
    | last => simp only [dual, of_apply, Fin.lastCases_last, sub_zero]; apply sum_nonneg
              intro i _; split_ifs; exacts [nonneg_of_mem_rowStochastic hQ, le_rfl]
    | cast k => simpa [dual] using sub_nonneg.mpr (h j k.castSucc_lt_succ.le)

/-- **Dual with a cemetery state.** Send the missing mass $1-F(0,j)$ to `none`,
which is absorbing. Ordinary states are `some k`. The cemetery is not in any
ordinary upper tail, even the tail starting at the bottom of the original line.

Source: finite boundary completion derived here for Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
@[expose] public def completed (Q : M) : Matrix (Option V) (Option V) ℝ := Matrix.of fun j k ↦
  match j, k with
  | none, none => 1
  | none, some _ => 0
  | some j, none => 1 - cdf Q 0 j
  | some j, some k => dual Q j k

/-- **Stochasticity of the completed dual.** For stochastic $Q$ the completed
matrix is stochastic precisely when $Q$ is stochastically monotone.

Source: finite boundary calculation derived here from Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
public theorem completed_stochastic_iff {Q : M} (hQ : Q ∈ rowStochastic ℝ V) :
    completed Q ∈ rowStochastic ℝ (Option V) ↔ ∀ j, Antitone (fun i ↦ cdf Q i j) := by
  rw [← dual_nonneg_iff hQ, mem_rowStochastic_iff_sum]; constructor
  · intro h j k; exact h.1 (some j) (some k)
  · intro h; constructor
    · rintro (_ | j) (_ | k) <;> simp [completed, h, sub_nonneg.mpr (cdf_le hQ ..)]
    · rintro (_ | j) <;> simp [Fintype.sum_option, completed, dual_sum]

private lemma powers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {C : Matrix β β ℝ} (h : A * B = B * C) (t : ℕ) :
    A ^ t * B = B * C ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ A, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- **Siegmund duality at every time.** Starting the forward chain at $i$ and the
completed dual at $j$, the probability of being at most $j$ in the former equals
the probability of being at least $i$ and alive in the latter at time $t$. The
identity is algebraic; `completed_stochastic_iff` gives its probability hypotheses.

Source: Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205),
for the birth–death dual tail identity; finite ordered matrices treated here. -/
public theorem duality (Q : M) (t : ℕ) (i j : V) : cdf (Q ^ t) i j =
    ∑ k, if i ≤ k then (completed Q ^ t) (some j) (some k) else 0 := by
  let H : Matrix V (Option V) ℝ := Matrix.of fun a b ↦ match b with
    | none => 0
    | some b => if a ≤ b then 1 else 0
  have step : Q * H = H * (completed Q)ᵀ := by
    ext a b; cases b with
    | none => simp [Matrix.mul_apply, H, Fintype.sum_option, completed]
    | some b =>
      simpa [Matrix.mul_apply, H, Fintype.sum_option, completed, mul_ite, ite_mul, cdf]
        using (dual_tail Q b a).symm
  have e := congrFun (congrFun (powers step t) i) (some j)
  simpa [Matrix.mul_apply, H, Fintype.sum_option, ← transpose_pow, mul_ite, ite_mul, cdf] using e

/-- **Cumulative stationary weight.** The mass $H(j)=\sum_{i\le j}\pi(i)$ is positive
on every nonempty lower interval if the weights are positive. It is one at the top
when the weights sum to one.

Source: lower-interval weighting derived here in the finite Siegmund construction;
Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
@[expose] public def lowerMass (π : V → ℝ) (j : V) := ∑ i, if i ≤ j then π i else 0

private lemma mass_pos {π : V → ℝ} (hp : ∀ i, 0 < π i) (j : V) : 0 < lowerMass π j := by
  apply (hp j).trans_le; unfold lowerMass
  simpa only [le_refl, ite_true] using single_le_sum (f := fun i ↦ if i ≤ j then π i else 0)
    (fun i _ ↦ by split_ifs; exacts [(hp i).le, le_rfl]) (mem_univ j)
private lemma mass_top (π : V → ℝ) : lowerMass π (Fin.last n) = ∑ i, π i := by
  simp [lowerMass, Fin.le_last]

/-- **Lower-interval link.** Given real weights $\pi$, set $H(j)=\sum_{i\le j}\pi(i)$. Row $j$
gives $i\le j$ weight $\pi(i)/H(j)$ and all other states weight zero. For strictly positive
weights this defines a probability law on $[0,j]$ (`link_stochastic`); division by zero is taken
as zero.

Source: normalization of the order indicator derived here from the finite dual-tail
identity in Aldous and Fill, [§5.4](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205);
Diaconis and Fill, strong stationary duality. -/
@[expose] public def link (π : V → ℝ) : M :=
  Matrix.of fun j i ↦ if i ≤ j then π i / lowerMass π j else 0

/-- **The link is stochastic.** Positive weights give a probability distribution on
each lower interval by dividing by its total weight. This does not require the global
weights to sum to one.

Source: finite conditional distribution used in the normalized dual derived here. -/
public theorem link_stochastic {π : V → ℝ} (hp : ∀ i, 0 < π i) : link π ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]; constructor
  · intro i j; simp only [link, of_apply]; split_ifs
    exacts [div_nonneg (hp _).le (mass_pos hp _).le, le_rfl]
  · intro j
    have eq (i : V) : link π j i = (if i ≤ j then π i else 0) / lowerMass π j := by
      split_ifs with h <;> simp [link, h]
    simp_rw [eq, ← sum_div]; exact div_self (mass_pos hp j).ne'

/-- **Normalized dual of the reversed chain.** For $Q$ the time reversal of $P$
and $D$ its difference kernel, set $R(j,k)=D(j,k)H(k)/H(j)$. The reversal is essential:
the forward chain need not be reversible. At zero denominators Lean uses zero.

Source: stationary weighting derived here from Aldous and Fill,
[§5.4](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205);
Diaconis and Fill, strong stationary duality. -/
@[expose] public def normalized (π : V → ℝ) (P : M) : M := Matrix.of fun j k ↦
  dual (timeReversal π P) j k * lowerMass π k / lowerMass π j

/-- **Intertwining via conditional lower intervals.** $R\Lambda=\Lambda P$, and
therefore $R^t\Lambda=\Lambda P^t$ at every time $t$. The matrix identity needs
positive weights, not stochasticity; `normalized_stochastic` gives the conditions
for the probabilistic interpretation.

Source: finite-matrix derivation here from the Aldous–Fill order dual,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205);
Diaconis and Fill, strong stationary duality. -/
public theorem intertwining {π : V → ℝ} (hp : ∀ i, 0 < π i) (P : M) (t : ℕ) :
    normalized π P ^ t * link π = link π * P ^ t := by
  apply powers; ext j i
  let Q := timeReversal π P
  calc
    _ = π i / lowerMass π j * cdf Q i j := by
      rw [← dual_tail Q j i, mul_sum, Matrix.mul_apply]; apply sum_congr rfl; intro k _
      change (dual Q j k * lowerMass π k / lowerMass π j) *
        (if i ≤ k then π i / lowerMass π k else 0) = _
      split_ifs <;> first | simp | field_simp [(mass_pos hp k).ne', (mass_pos hp j).ne']
    _ = _ := by
      rw [cdf, mul_sum, Matrix.mul_apply]; apply sum_congr rfl; intro k _
      change _ = (if k ≤ j then π k / lowerMass π j else 0) * P k i
      by_cases h : k ≤ j
      · simp only [h, ite_true, Q, timeReversal, of_apply]
        field_simp [(hp i).ne', (mass_pos hp j).ne']
      · simp [h]

private lemma rev_mem {π : V → ℝ} {P : M} (hP : P ∈ rowStochastic ℝ V)
    (hp : ∀ i, 0 < π i) (unit : ∑ i, π i = 1) (stat : π ᵥ* P = π) :
    timeReversal π P ∈ rowStochastic ℝ V :=
  (timeReversal_of_vecMul_eq_self_of_pos hP ⟨hp, unit⟩ stat).1

/-- **Stochastic normalized dual with absorbing top.** For a stochastic $P$ with a
positive stationary law, monotonicity of its reversal makes $R$ row-stochastic and
the highest state absorbing. No cemetery mass remains after normalization.

Source: derived here for the finite dual from Aldous and Fill,
[§5.4](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205);
Diaconis and Fill, strong stationary duality. -/
public theorem normalized_stochastic {π : V → ℝ} {P : M} (hP : P ∈ rowStochastic ℝ V)
    (hp : ∀ i, 0 < π i) (unit : ∑ i, π i = 1) (stat : π ᵥ* P = π)
    (mono : ∀ j, Antitone (fun i ↦ cdf (timeReversal π P) i j)) :
    normalized π P ∈ rowStochastic ℝ V ∧ normalized π P (Fin.last n) (Fin.last n) = 1 := by
  have q := rev_mem hP hp unit stat; have d := (dual_nonneg_iff q).mpr mono
  have eq := intertwining hp P 1; simp only [pow_one] at eq
  constructor
  · refine ⟨(fun i j ↦ div_nonneg (mul_nonneg (d i j) (mass_pos hp j).le) (mass_pos hp i).le), ?_⟩
    have v := congrArg (fun A : M ↦ A *ᵥ 1) eq
    simpa only [← mulVec_mulVec, (link_stochastic hp).2, hP.2] using v
  · simp [normalized, dual, cdf_top q, mass_top, unit]

/-- **Spectrum of the normalized dual.** For strictly positive weights $\pi$ and any real matrix
$P$ on the finite line, its normalized dual has the same characteristic polynomial as $P$,
including algebraic multiplicities. Neither stochasticity nor reversibility is required.

Source: similarity consequence derived here from `intertwining`; no eigenvalue
assumptions are needed. -/
public theorem charpoly_eq {π : V → ℝ} (hp : ∀ i, 0 < π i) (P : M) :
    (normalized π P).charpoly = P.charpoly := by
  apply Matrix.charpoly_eq_of_mul_eq_mul (P := link π)
  · have tril : (link π).IsLowerTriangular := by
      intro i j h; change i < j at h; simp [link, h.not_ge]
    rw [Matrix.det_of_isLowerTriangular _ tril]; apply Finset.prod_ne_zero_iff.mpr; intro i _
    simp [link, (hp i).ne', (mass_pos hp i).ne']
  · simpa using intertwining hp P 1

/-- **Row of a stochastic matrix as a probability mass function.** Select a row of a
finite real stochastic matrix without renormalizing it. This passes matrix powers and
lower-interval laws to the PMF separation-distance API.

Source: finite-chain row-law convention of Levin–Peres,
[§6.4, (6.6), p. 79](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=95). -/
@[expose] public def rowLaw {S : Type*} [Fintype S] [DecidableEq S] {T : Matrix S S ℝ}
    (h : T ∈ rowStochastic ℝ S) (j : S) : PMF S :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (T j i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h.1 j i), sum_row_of_mem_rowStochastic h,
      ENNReal.ofReal_one])
private lemma row_real {T : M} (h : T ∈ rowStochastic ℝ V) (j i : V) :
    pmfReal (rowLaw h j) i = T j i := ENNReal.toReal_ofReal (h.1 j i)

/-- **Forward density as a dual upper tail.** For strictly positive weights $\pi$ and any real
matrix $P$, the $(j,i)$ entry of $\Lambda P^t$, divided by $\pi(i)$, equals the sum over $k\ge i$
of $R^t(j,k)/H(k)$. Here $R$ is the normalized dual built from the reversal of $P$, $H$ is the
cumulative weight and $\Lambda$ is the lower-interval link.

Source: finite likelihood-ratio calculation derived here from `intertwining`;
Levin–Peres, [§6.4, (6.6)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=95). -/
public theorem density_tail {π : V → ℝ} (hp : ∀ i, 0 < π i) (P : M) (t : ℕ) (j i : V) :
    (link π * P ^ t) j i / π i =
      ∑ k, if i ≤ k then (normalized π P ^ t) j k / lowerMass π k else 0 := by
  rw [← intertwining hp P t, Matrix.mul_apply, sum_div]; apply sum_congr rfl; intro k _
  by_cases h : i ≤ k
  · simp only [link, of_apply, h, ite_true]; field_simp [(hp i).ne', (mass_pos hp k).ne']
  · simp [link, h]

private lemma sep_at {a b : PMF V} (hp : ∀ i, 0 < pmfReal b i) {z : V}
    (mini : ∀ i, pmfReal a z / pmfReal b z ≤ pmfReal a i / pmfReal b i) :
    separationDistance a b = 1 - pmfReal a z / pmfReal b z := by
  unfold separationDistance; apply (Finset.max'_eq_iff ..).mpr
  constructor
  · exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, (hp z).ne'⟩, rfl⟩
  · intro v hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact sub_le_sub_left (mini i) 1

/-- **Separation from an initial lower interval.** Let $P$ be stochastic on $0,\ldots,N$ with a
strictly positive stationary distribution $\pi$, and suppose the time reversal of $P$ is
stochastically monotone. Start $P$ with $\pi$ conditioned on $[0,j]$. At every time $t$ its
separation from $\pi$ equals $1-R^t(j,N)$, where $R$ is the normalized dual of the reversal. This
includes $j=0$ and $j=N$, without an irreducibility assumption.

Source: finite Siegmund-link derivation here; Levin–Peres,
[§6.4, (6.6)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=95) and
[§6.7, Proposition 6.21, (6.20)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=101)
for separation and, in the irreducible aperiodic setting, the optimal strong-stationary-time
identity; Diaconis and Fill, strong stationary duality. -/
public theorem interval_separation {P : M} (hP : P ∈ rowStochastic ℝ V) (π : PMF V)
    (hp : ∀ i, 0 < pmfReal π i) (stat : pmfReal π ᵥ* P = pmfReal π)
    (mono : ∀ j, Antitone (fun i ↦ cdf (timeReversal (pmfReal π) P) i j)) (j : V) (t : ℕ) :
    separationDistance (rowLaw (mul_mem (link_stochastic hp) (pow_mem hP t)) j) π =
      1 - (normalized (pmfReal π) P ^ t) j (Fin.last n) := by
  let R := normalized (pmfReal π) P
  have hr := (normalized_stochastic hP hp (pmfReal_sum π) stat mono).1
  have nonneg (i : V) : 0 ≤ (R ^ t) j i / lowerMass (pmfReal π) i :=
    div_nonneg (nonneg_of_mem_rowStochastic (pow_mem hr t)) (mass_pos hp i).le
  have rat (i : V) := density_tail hp P t j i
  have least (i : V) : (R ^ t) j (Fin.last n) ≤ (link (pmfReal π) * P ^ t) j i / pmfReal π i := by
    rw [rat]; have := tail_anti nonneg (Fin.le_last i)
    simpa only [tail, Fin.last_le_iff, Fintype.sum_ite_eq', mass_top, pmfReal_sum, div_one, R]
      using this
  have top := rat (Fin.last n)
  simp only [Fin.last_le_iff, Fintype.sum_ite_eq', mass_top, pmfReal_sum, div_one] at top
  rw [sep_at (z := Fin.last n) hp, row_real, top]
  intro i; rw [row_real, row_real, top]; exact least i

private lemma link_bottom {π : V → ℝ} (hp : ∀ i, 0 < π i) (i : V) :
    link π 0 i = if i = 0 then 1 else 0 := by
  have eq (k : V) : k ≤ 0 ↔ k = 0 := ⟨fun h ↦ le_antisymm h (Fin.zero_le _), fun h ↦ h ▸ le_rfl⟩
  by_cases h : i = 0 <;> simp [link, lowerMass, eq, h, (hp 0).ne']

/-- **Bottom-start separation equals the normalized dual's absorption tail.** Let $P$ be
stochastic on $0,\ldots,N$ with a strictly positive stationary distribution $\pi$ and
stochastically monotone time reversal. Write $R$ for the normalized dual built from that reversal.
Starting $P$ at zero, its separation from $\pi$ at time $t$ is $1-R^t(0,N)$. This does not
construct a stopping rule on the forward path.

Source: finite Siegmund construction derived here; Levin–Peres,
[§§6.4 and 6.7, (6.6), (6.20)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=101);
Diaconis and Fill, strong stationary duality. -/
public theorem bottom_separation {P : M} (hP : P ∈ rowStochastic ℝ V) (π : PMF V)
    (hp : ∀ i, 0 < pmfReal π i) (stat : pmfReal π ᵥ* P = pmfReal π)
    (mono : ∀ j, Antitone (fun i ↦ cdf (timeReversal (pmfReal π) P) i j)) (t : ℕ) :
    separationDistance (rowLaw (pow_mem hP t) 0) π =
      1 - (normalized (pmfReal π) P ^ t) 0 (Fin.last n) := by
  rw [← interval_separation hP π hp stat mono 0 t]; congr 1; ext i
  have eq : (link (pmfReal π) * P ^ t) 0 i = (P ^ t) 0 i := by
    simp [Matrix.mul_apply, link_bottom hp, ite_mul]
  simp only [rowLaw, PMF.ofFintype_apply, eq]

/-- **The ordered dual is unique.** If the upper tails of another matrix agree with
the cumulative rows of $Q$ at time one, it is the finite difference kernel `dual Q`.
This concerns the ordinary states, before adding a cemetery state.

Source: derived here by differencing the duality identity of Aldous and Fill,
[§5.4, p. 205](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
public theorem dual_unique (Q B : M)
    (h : ∀ j i, (∑ k, if i ≤ k then B j k else 0) = cdf Q i j) : B = dual Q := by
  ext j i
  have eq (i : V) : tail (B j) i = tail (dual Q j) i := (h j i).trans (dual_tail Q j i).symm
  induction i using Fin.lastCases with
  | last => simpa only [tail_last] using eq (Fin.last n)
  | cast k =>
    have lo := eq k.castSucc; have hi := eq k.succ
    rw [tail_step, tail_step, hi] at lo; exact add_right_cancel lo

-- Once dead, the completed dual contributes no mass to any ordinary state.
private lemma live_power (Q : M) (t : ℕ) (j k : V) :
    (completed Q ^ t) (some j) (some k) = (dual Q ^ t) j k := by
  induction t generalizing j k with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
    simp_rw [ih]; simp only [completed, of_apply, mul_zero, zero_add]

/-- **Change of measure up to every time.** For strictly positive weights $\pi$, let $H$ be their
cumulative sum, and let $R$ be the normalized dual of $P$. For ordinary states $j,k$, the entry
$R^t(j,k)$ equals $H(k)/H(j)$ times the corresponding entry of the completed dual of the reversal
of $P$. This is a matrix identity for every real $P$.

Source: finite change of measure derived here from the Aldous–Fill order duality,
[§5.4](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
public theorem normalized_power {π : V → ℝ} (hp : ∀ i, 0 < π i) (P : M) (t : ℕ) (j k : V) :
    (normalized π P ^ t) j k =
      (completed (timeReversal π P) ^ t) (some j) (some k) * lowerMass π k / lowerMass π j := by
  rw [live_power]; induction t generalizing j k with
  | zero => by_cases h : j = k <;> simp [h, (mass_pos hp _).ne']
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, sum_mul, sum_div]
    apply sum_congr rfl; intro a _; rw [ih]; dsimp only [normalized, of_apply]
    field_simp [(mass_pos hp j).ne', (mass_pos hp a).ne']

/-- **Top absorption via a reversed lower tail.** Let $\pi$ be strictly positive weights summing
to one, $Q$ the reversal of a real matrix $P$ with these weights, and $R$ its normalized dual.
Then $R^t(j,N)$ equals the cumulative sum of row $N$ of $Q^t$ up to $j$, divided by $H(j)$. Under
the hypotheses of `normalized_stochastic`, the left-hand side is an absorption probability.

Source: finite tail and stationary-weight calculation derived here from Aldous and Fill,
[§5.4, pp. 205–206](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
public theorem top_cumulative {π : V → ℝ} (hp : ∀ i, 0 < π i) (unit : ∑ i, π i = 1)
    (P : M) (t : ℕ) (j : V) : (normalized π P ^ t) j (Fin.last n) =
    cdf (timeReversal π P ^ t) (Fin.last n) j / lowerMass π j := by
  rw [normalized_power hp, mass_top, unit, mul_one]; congr 1
  simpa only [Fin.last_le_iff, Fintype.sum_ite_eq'] using
    (duality (timeReversal π P) t (Fin.last n) j).symm

/-- **Eventual absorption under convergence of the reversed top row.** Let $\pi$ be strictly
positive weights summing to one. Suppose row $N$ of the powers of the reversed matrix converges
entrywise to $\pi$. Then, from each $j$, the top entry of the completed dual tends to $H(j)$ and
that of the normalized dual tends to one. These are limits of matrix entries; they describe
absorption when the two matrices are stochastic with absorbing top.

Source: limit consequence derived here from `duality` and `top_cumulative`;
Aldous and Fill, [§5.4](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=205). -/
public theorem limiting_top {π : V → ℝ} (hp : ∀ i, 0 < π i) (unit : ∑ i, π i = 1) (P : M)
    (lim : ∀ i, Filter.Tendsto (fun t : ℕ ↦ (timeReversal π P ^ t) (Fin.last n) i)
      Filter.atTop (nhds (π i))) (j : V) :
    Filter.Tendsto (fun t : ℕ ↦ (completed (timeReversal π P) ^ t) (some j) (some (Fin.last n)))
      Filter.atTop (nhds (lowerMass π j)) ∧
    Filter.Tendsto (fun t : ℕ ↦ (normalized π P ^ t) j (Fin.last n)) Filter.atTop (nhds 1) := by
  have c : Filter.Tendsto (fun t : ℕ ↦ cdf (timeReversal π P ^ t) (Fin.last n) j)
      Filter.atTop (nhds (lowerMass π j)) := by
    apply tendsto_finsetSum; intro i _; by_cases h : i ≤ j <;> simp [h, lim]
  constructor
  · apply c.congr; intro t
    simpa [Fin.last_le_iff] using duality (timeReversal π P) t (Fin.last n) j
  · simpa only [top_cumulative hp unit, div_self (mass_pos hp j).ne'] using
      (c.div_const (lowerMass π j))

open MeasureTheory Filter MathlibExt.Probability.FiniteMarkovChain

/-- **Separation is the probability of no top visit by time $t$.** Let $P$ be stochastic on
$0,\ldots,N$ with a strictly positive stationary law $\pi$ and stochastically monotone time
reversal. Let $Y$ realize the normalized dual of that reversal and start at zero almost surely.
Then the separation of $P^t(0,\cdot)$ from $\pi$ is $\Pr(Y_s\ne N\text{ for all }0\le s\le t)$.
This event is on the dual path, not the forward path. Eventual absorption is not assumed.

Source: derived here from `bottom_separation` and the finite-chain path law;
Levin–Peres, [§6.7, Proposition 6.21](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=101)
for the distinction from a strong stationary time of the forward chain. -/
public theorem no_visit {P : M} (hP : P ∈ rowStochastic ℝ V) (π : PMF V)
    (hp : ∀ i, 0 < pmfReal π i) (stat : pmfReal π ᵥ* P = pmfReal π)
    (mono : ∀ j, Antitone (fun i ↦ cdf (timeReversal (pmfReal π) P) i j))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → V} {K : StochasticMatrix n}
    (hK : K.toMatrix = normalized (pmfReal π) P) (hY : IsFiniteMarkovChain Y K ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) (t : ℕ) :
    separationDistance (rowLaw (pow_mem hP t) 0) π = μ.real {ω | ∀ s ≤ t, Y s ω ≠ Fin.last n} := by
  let z := Fin.last n
  have abs : K.prob z z = 1 := by
    change K.toMatrix z z = 1; rw [hK]
    exact (normalized_stochastic hP hp (pmfReal_sum π) stat mono).2
  have persist : ∀ᵐ ω ∂μ, ∀ s, Y s ω = z → Y (s + 1) ω = z :=
    ae_all_iff.mpr (hY.ae_stay_of_prob_eq_one abs)
  have eq : {ω | ∀ s ≤ t, Y s ω ≠ z} =ᵐ[μ] {ω | Y t ω = z}ᶜ := by
    filter_upwards [persist] with ω hh
    change (∀ s ≤ t, Y s ω ≠ z) ↔ Y t ω ≠ z
    constructor
    · exact fun all ↦ all t le_rfl
    · intro notHit s le atS; apply notHit; clear notHit
      induction t, le using Nat.le_induction with
      | base => exact atS
      | succ u _ ih => exact hh u ih
  have measurable : Measurable (Y t) := (hY.adapted t).mono (ℱ.le t) le_rfl
  have ms : MeasurableSet {ω | Y t ω = z} := measurable (measurableSet_singleton z)
  rw [bottom_separation hP π hp stat mono, measureReal_congr eq,
    probReal_compl_eq_one_sub ms,
    hY.measureReal_eq_matPow h0 t z, StochasticMatrix.matPow_eq_pow, hK]

/-- **The separation profile is nonincreasing.** For a reversed-monotone kernel with
positive stationary law, increasing time increases the dual probability of occupying
the absorbing top. Equivalently the exact separation profile is antitone in time.

Source: Levin–Peres,
[§6.4, (6.6) and Exercise 6.4](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=95);
recovered here through monotonicity of absorption. -/
public theorem antitone_profile {P : M} (hP : P ∈ rowStochastic ℝ V) (π : PMF V)
    (hp : ∀ i, 0 < pmfReal π i) (stat : pmfReal π ᵥ* P = pmfReal π)
    (mono : ∀ j, Antitone (fun i ↦ cdf (timeReversal (pmfReal π) P) i j)) :
    Antitone fun t : ℕ ↦ separationDistance (rowLaw (pow_mem hP t) 0) π := by
  intro a b ab; simp only [bottom_separation hP π hp stat mono]
  have h := normalized_stochastic hP hp (pmfReal_sum π) stat mono
  exact sub_le_sub_left (monotone_pow_apply_of_absorbing h.1 h.2 0 ab) 1

end MathlibExt.Probability.Siegmund
