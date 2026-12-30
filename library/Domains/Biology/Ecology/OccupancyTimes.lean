/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Basic.Real.ENatENNReal
public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe

/-!
# Occupancy times for time-dependent stage-structured models

An individual moves among $d$ life-cycle stages in discrete time: between times $n$ and $n + 1$
it moves from stage $j$ to stage $i$ with probability $B_{ij}(n)$ and dies with probability
$b_j(n) = 1 - \sum_i B_{ij}(n)$, the matrices $B(n)$ being column sub-stochastic. With an
absorbing death state $\dagger$ added, its states form an inhomogeneous absorbing Markov chain
$X_0, X_1, \dots$ started from a probability vector $v$ (Chappelle, Hastings and Rasmussen 2022).
For a set $R$ of stages, such as the breeding stages, the $R$-occupancy time
$A_R(n) = \#\{k < n : X_k \in R\}$ counts the time steps spent in $R$ before time $n$, and the
lifetime $R$-occupancy time is $\tau_R = A_R(N)$ for the lifetime $N = \min\{n : X_n = \dagger\}$.
This module computes the law of $N$, the joint law $p^R_j(a, n) = P\{A_R(n) = a, X_n = j\}$ of the
occupancy time and the stage, its moments $m^R_k(n)_j = \sum_a a^k\, p^R_j(a, n)$, and the law and
the moments of $\tau_R$.

## Main definitions

* `IsStageChain B v P X`: `X` is the inhomogeneous absorbing Markov chain with the transition
  matrices `B` and the initial distribution `v` under `P`, given by its finite-dimensional laws;
  the stages are `some j` for `j : Fin d`, and the death state is `none`.
* `occupancy R X n ω`, `lifetime X ω` and `lifetimeOccupancy R X ω`: $A_R(n)$, $N$ and $\tau_R$,
  with $N = \tau_R = \infty$ for an individual that never dies.
* `occupancyLaw R X P a n j` and `occupancyMoment R X P k n j`: $p^R_j(a, n)$ and $m^R_k(n)_j$.

## Main results

* `real_lifetime_eq`: $P\{N = n + 1\} = b(n)^T \Phi(n, 0)\, v$ with
  $\Phi(n, 0) = B(n - 1) \cdots B(0)$ (Proposition 1 of the source).
* `occupancyLaw_recursion`: the discrete McKendrick–von Foerster equation for $p^R$, with its
  initial and boundary conditions (Proposition 2).
* `occupancyMoment_recursion`: the recursions for the moments $m^R_k$ (Proposition 3).
* `hasSum_real_lifetimeOccupancy_eq`: the law of $\tau_R$ (Theorem 1, equation (4)).
* `lintegral_lifetimeOccupancy_pow`: the moments of $\tau_R$ on the event $\{N < \infty\}$, and
  $\mathbb E(\tau_R^k)$ when death is almost sure (Theorem 1, equation (5)).

## Implementation notes

* The chain is any family `X : ℕ → Ω → Option (Fin d)` on a probability space whose
  finite-dimensional laws are those of the chain. Probabilities are `P.real`, and the moments of
  $\tau_R$ are lower Lebesgue integrals, in $[0, \infty]$.
* The transition operator $\Phi(n, 0) = B(n - 1) \cdots B(0)$ is `forwardProduct B n`.
* The source's formulas (4) and (5) sum over the death times, so they count only the individuals
  that die. With $\tau_R = \infty$ for an individual that never dies, (4) holds as stated, and (5)
  holds on $\{N < \infty\}$, or for $\mathbb E(\tau_R^k)$ when death is almost sure. They fail if
  $\tau_R$ is read as the total time spent in $R$ while death has probability less than one: with
  two stages, $R$ the first one, an individual that starts in the first stage, and $B(n)$ moving
  the first stage to the second and keeping the second, nobody dies and the total time spent in
  $R$ is $1$, while (4) gives $P\{\tau_R = 1\} = 0$. The case $a = 0$ of (4), which the source
  does not state and `hasSum_real_lifetimeOccupancy_eq` adds, fails in the same way: for
  $B(n) = \mathrm{Id}$ and $R = \emptyset$ the individual never dies and never visits $R$, while
  that case gives $P\{\tau_R = 0\} = 0$. The tests check this last example.
* The term $R\, p^R(a - 1, n)$ of the source, absent for $a = 0$, is written with $a + 1$ in
  place of $a$.
* Not formalized: the time-homogeneous formulas and the Southern Fulmar application of the
  source.

## References

* G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent
  stage-structured models*, Journal of Mathematical Biology 84(3) (2022), 16,
  https://doi.org/10.1007/s00285-022-01713-7, read in its copy on PubMed Central (PMC8810466):
  Section 2, Propositions 1–3, Definition 1 and Theorem 1.
-/

@[expose] public section

open MeasureTheory Finset Matrix
open WantedExt.Biology.Ecology.WeakErgodicityWanted (forwardProduct)
open scoped ENNReal

namespace Domains.Biology.Ecology.OccupancyTimes

variable {d : ℕ}

/-! ### The model -/

/-- **Death probability of a stage.** For transition matrices $B(n)$ between the stages, the
probability $b_j(n) = 1 - \sum_i B_{ij}(n)$ that an individual in stage $j$ at time $n$ dies before
time $n + 1$. Allowing any real matrices $B(n)$ is introduced here; column sub-stochastic matrices
are the intended ones.

Source: as defined on the repository page `lifetime-distribution.md` in the folder
`occupancy-times-in-time-dependent-stage-structured-models/` of
`graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/`
`matrix-population-models/stochastic-and-random-environment-dynamics/`, which credits
[G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent stage-structured
models*][chappelle2020occupancy] (Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3
(Southern Fulmar application)) (not read; unverified). -/
def deathProb (B : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (j : Fin d) : ℝ :=
  1 - ∑ i, B n i j

-- The transition probabilities of the chain with the death state `none` added: from stage `j`
-- to stage `i` with probability `B_{ij}(n)`, from stage `j` to death with probability `b_j(n)`,
-- and from death to death with probability `1`.
def stepProb (B : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Option (Fin d) → Option (Fin d) → ℝ
  | some i, some j => B n i j
  | none, some j => deathProb B n j
  | some _, none => 0
  | none, none => 1

-- The initial law: stage `j` with probability `v_j`, and no mass on the death state.
def initProb (v : Fin d → ℝ) : Option (Fin d) → ℝ
  | some j => v j
  | none => 0

/-- **Inhomogeneous absorbing Markov chain of a stage-structured model.** Let $d$ be a number of
stages, $B(0), B(1), \dots$ real $d \times d$ matrices that are column sub-stochastic, with
nonnegative entries and columns summing to at most $1$ (in the model, $B_{ij}(n)$ is the probability
of moving from stage $j$ to stage $i$ between times $n$ and $n + 1$), and $v \in \mathbb R^d$ a
probability vector. Add to the stages a death state $\dagger$, and let $C(n)$ be the transition
matrix on the stages and $\dagger$ with $C(n)_{ij} = B_{ij}(n)$ and
$C(n)_{\dagger j} = b_j(n) = 1 - \sum_i B_{ij}(n)$ for stages $i$ and $j$, $C(n)_{i \dagger} = 0$
and $C(n)_{\dagger \dagger} = 1$. A sequence of random variables $X_0, X_1, \dots$ on a probability
space with the measure $P$, with values in the stages and $\dagger$, is the inhomogeneous absorbing
Markov chain with the transition matrices $B(n)$ and the initial distribution $v$ if every event
$\{X_n = s\}$ is measurable and, for every $n \in \mathbb N_0$ and all states $x_0, \dots, x_n$,

$$P\{X_0 = x_0, \dots, X_n = x_n\} = v(x_0) \prod_{k=0}^{n-1} C(k)_{x_{k+1} x_k},$$

where $v(\dagger) = 0$.

Source: introduced here, for the inhomogeneous absorbing Markov chain of G. Chappelle, A. Hastings
and M. Rasmussen, "Occupancy times for time-dependent stage-structured models", Journal of
Mathematical Biology 84(3) (2022), 16, https://doi.org/10.1007/s00285-022-01713-7, Section 2, which
is stated there for column sub-stochastic matrices $B(n)$ and a probability vector $v$, with the
death state $d + 1$ and the transition matrices $C(n)$. -/
structure IsStageChain {Ω : Type*} [MeasurableSpace Ω] (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (P : Measure Ω) (X : ℕ → Ω → Option (Fin d)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  nonneg : ∀ n i j, 0 ≤ B n i j
  sum_le_one : ∀ n j, ∑ i, B n i j ≤ 1
  v_nonneg : ∀ j, 0 ≤ v j
  sum_v : ∑ j, v j = 1
  measurableSet : ∀ n s, MeasurableSet {ω | X n ω = s}
  real_path : ∀ n (x : Fin (n + 1) → Option (Fin d)),
    P.real {ω | ∀ k : Fin (n + 1), X k ω = x k} =
      initProb v (x 0) * ∏ k : Fin n, stepProb B k (x k.succ) (x k.castSucc)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Occupancy time of a set of stages.** For a set $R$ of stages, the number
$A_R(n) = \#\{0 \le t < n : X_t \in R\}$ of the times before $n$ at which the chain is in $R$.

Source: as defined on the repository page `occupancy-law-recursion.md` in the folder
`occupancy-times-in-time-dependent-stage-structured-models/` of
`graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/`
`matrix-population-models/stochastic-and-random-environment-dynamics/`, which credits
[G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent stage-structured
models*][chappelle2020occupancy] (Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3
(Southern Fulmar application)) (not read; unverified). -/
def occupancy (R : Finset (Fin d)) (X : ℕ → Ω → Option (Fin d)) (n : ℕ) (ω : Ω) : ℕ :=
  (univ.filter fun k : Fin n => (X k ω).any fun j => decide (j ∈ R)).card

open Classical in
/-- **Lifetime.** The first time $N = \min\{n : X_n = \dagger\}$ at which the chain is in the
death state $\dagger$, with $N = \infty$ if the individual never dies.

Source: as defined on the repository page `lifetime-distribution.md` in the folder
`occupancy-times-in-time-dependent-stage-structured-models/` of
`graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/`
`matrix-population-models/stochastic-and-random-environment-dynamics/`, which credits
[G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent stage-structured
models*][chappelle2020occupancy] (Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3
(Southern Fulmar application)) (not read; unverified). -/
noncomputable def lifetime (X : ℕ → Ω → Option (Fin d)) (ω : Ω) : ℕ∞ :=
  if h : ∃ n, X n ω = none then (Nat.find h : ℕ∞) else ⊤

open Classical in
/-- **Lifetime occupancy time.** For a set $R$ of stages, the number $\tau_R = A_R(N)$ of the
visits to $R$ before death, with $\tau_R = \infty$ if the individual never dies.

Source: as defined on the repository page `lifetime-occupancy-distribution.md` in the folder
`occupancy-times-in-time-dependent-stage-structured-models/` of
`graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/`
`matrix-population-models/stochastic-and-random-environment-dynamics/`, which credits
[G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent stage-structured
models*][chappelle2020occupancy] (Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3
(Southern Fulmar application)) (not read; unverified). -/
noncomputable def lifetimeOccupancy (R : Finset (Fin d)) (X : ℕ → Ω → Option (Fin d)) (ω : Ω) :
    ℕ∞ :=
  if h : ∃ n, X n ω = none then (occupancy R X (Nat.find h) ω : ℕ∞) else ⊤

/-- **Joint law of occupancy time and stage.** For a set $R$ of stages, the probability
$p^R_j(a, n) = P\{A_R(n) = a, X_n = j\}$ that the chain has been in $R$ at exactly $a$ of the times
before $n$ and is in stage $j$ at time $n$.

Source: as defined on the repository page `occupancy-law-recursion.md` in the folder
`occupancy-times-in-time-dependent-stage-structured-models/` of
`graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/`
`matrix-population-models/stochastic-and-random-environment-dynamics/`, which credits
[G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent stage-structured
models*][chappelle2020occupancy] (Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3
(Southern Fulmar application)) (not read; unverified). -/
noncomputable def occupancyLaw (R : Finset (Fin d)) (X : ℕ → Ω → Option (Fin d)) (P : Measure Ω)
    (a n : ℕ) (j : Fin d) : ℝ :=
  P.real {ω | occupancy R X n ω = a ∧ X n ω = some j}

/-- **Occupancy moments by stage.** For a set $R$ of stages and $k \in \mathbb N_0$, the entry
$\bigl(m^R_k(n)\bigr)_j = \sum_{a=0}^n a^k \, P\{A_R(n) = a, X_n = j\}$ of the vector $m^R_k(n)$,
with $0^0 = 1$.

Source: as defined on the repository page `occupancy-moment-recursion.md` in the folder
`occupancy-times-in-time-dependent-stage-structured-models/` of
`graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/`
`matrix-population-models/stochastic-and-random-environment-dynamics/`, which credits
[G. Chappelle, A. Hastings and M. Rasmussen, *Occupancy times for time-dependent stage-structured
models*][chappelle2020occupancy] (Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3
(Southern Fulmar application)) (not read; unverified). -/
noncomputable def occupancyMoment (R : Finset (Fin d)) (X : ℕ → Ω → Option (Fin d))
    (P : Measure Ω) (k n : ℕ) (j : Fin d) : ℝ :=
  ∑ a ∈ range (n + 1), (a : ℝ) ^ k * occupancyLaw R X P a n j

/-! ### Paths -/

section Paths

variable {B : ℕ → Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {P : Measure Ω}
  {X : ℕ → Ω → Option (Fin d)}

-- The trajectory `(X_0, …, X_n)`.
private def traj (X : ℕ → Ω → Option (Fin d)) (n : ℕ) (ω : Ω) : Fin (n + 1) → Option (Fin d) :=
  fun k => X k ω

-- The probability of a path of length `n + 1`.
private def pathProb (B : ℕ → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) {n : ℕ}
    (x : Fin (n + 1) → Option (Fin d)) : ℝ :=
  initProb v (x 0) * ∏ k : Fin n, stepProb B k (x k.succ) (x k.castSucc)

private lemma measurableSet_traj_eq (hX : IsStageChain B v P X) (n : ℕ)
    (x : Fin (n + 1) → Option (Fin d)) : MeasurableSet {ω | traj X n ω = x} := by
  have : {ω | traj X n ω = x} = ⋂ k : Fin (n + 1), {ω | X k ω = x k} := by
    ext ω
    simp [traj, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun k => hX.measurableSet k (x k)

private lemma real_traj_eq (hX : IsStageChain B v P X) (n : ℕ)
    (x : Fin (n + 1) → Option (Fin d)) : P.real {ω | traj X n ω = x} = pathProb B v x := by
  have : {ω | traj X n ω = x} = {ω | ∀ k : Fin (n + 1), X k ω = x k} := by
    ext ω
    simp [traj, funext_iff]
  rw [this, hX.real_path, pathProb]

private lemma measurableSet_traj_mem (hX : IsStageChain B v P X) (n : ℕ)
    (S : Set (Fin (n + 1) → Option (Fin d))) : MeasurableSet {ω | traj X n ω ∈ S} := by
  have : {ω | traj X n ω ∈ S} = ⋃ x ∈ (Set.toFinite S).toFinset, {ω | traj X n ω = x} := by
    ext ω
    simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun x _ => measurableSet_traj_eq hX n x

variable [IsFiniteMeasure P]

private lemma real_traj_mem (hX : IsStageChain B v P X) (n : ℕ)
    (S : Finset (Fin (n + 1) → Option (Fin d))) :
    P.real {ω | traj X n ω ∈ S} = ∑ x ∈ S, pathProb B v x := by
  have : {ω | traj X n ω ∈ S} = ⋃ x ∈ S, {ω | traj X n ω = x} := by
    ext ω
    simp
  rw [this, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun x _ => real_traj_eq hX n x
  · intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun ω h1 h2 => hxy (h1.symm.trans h2)
  · exact fun x _ => measurableSet_traj_eq hX n x

omit [MeasurableSpace Ω] in
private lemma traj_succ (n : ℕ) (ω : Ω) :
    traj X (n + 1) ω = Fin.snoc (traj X n ω) (X (n + 1) ω) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [traj]
  · simp [traj, Fin.snoc_castSucc]

private lemma pathProb_snoc {n : ℕ} (x : Fin (n + 1) → Option (Fin d)) (s : Option (Fin d)) :
    pathProb B v (Fin.snoc x s : Fin (n + 2) → Option (Fin d)) =
      pathProb B v x * stepProb B n s (x (Fin.last n)) := by
  simp only [pathProb, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.val_last, Fin.succ_last, Fin.snoc_last]
  have h0 : (Fin.snoc x s : Fin (n + 2) → Option (Fin d)) 0 = x 0 := by
    simp
  have hs : ∀ i : Fin n, (Fin.snoc x s : Fin (n + 2) → Option (Fin d)) i.castSucc.succ =
      x i.succ := fun i => by
    rw [show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc]
  rw [h0]
  simp only [hs]
  ring

-- The one-step law of the chain: for every property `Q` of the trajectory `(X_0, …, X_n)`, the
-- probability that `Q` holds and `X_{n+1} = s` is `∑ r, C(n)_{s r} P{Q, X_n = r}`.
private lemma real_step (hX : IsStageChain B v P X) (n : ℕ)
    (Q : (Fin (n + 1) → Option (Fin d)) → Prop) (s : Option (Fin d)) :
    P.real {ω | Q (traj X n ω) ∧ X (n + 1) ω = s} =
      ∑ r, stepProb B n s r * P.real {ω | Q (traj X n ω) ∧ X n ω = r} := by
  classical
  have hL : {ω | Q (traj X n ω) ∧ X (n + 1) ω = s} =
      {ω | traj X (n + 1) ω ∈ (univ.filter Q).image fun x => Fin.snoc x s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_image, mem_filter, mem_univ, true_and, traj_succ]
    constructor
    · rintro ⟨hQ, hs⟩
      exact ⟨traj X n ω, hQ, by rw [hs]⟩
    · rintro ⟨x, hQ, hx⟩
      have h1 := congrArg Fin.init hx
      have h2 := congrFun hx (Fin.last _)
      simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
      exact ⟨h1 ▸ hQ, h2.symm⟩
  have hR : ∀ r, {ω | Q (traj X n ω) ∧ X n ω = r} =
      {ω | traj X n ω ∈ univ.filter fun x => Q x ∧ x (Fin.last n) = r} := fun r => by
    ext ω
    simp [traj]
  rw [hL, real_traj_mem hX, sum_image]
  · simp_rw [hR, real_traj_mem hX, pathProb_snoc, mul_sum]
    rw [← sum_fiberwise (univ.filter Q) (fun x => x (Fin.last n))]
    refine sum_congr rfl fun r _ => ?_
    rw [filter_filter]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2.2]
    ring
  · intro x _ y _ hxy
    have := congrArg Fin.init hxy
    simpa only [Fin.init_snoc] using this

omit [MeasurableSpace Ω] in
private lemma occupancy_zero (R : Finset (Fin d)) (ω : Ω) : occupancy R X 0 ω = 0 := by
  simp [occupancy]

omit [MeasurableSpace Ω] in
private lemma occupancy_succ (R : Finset (Fin d)) (n : ℕ) (ω : Ω) :
    occupancy R X (n + 1) ω =
      occupancy R X n ω + if (X n ω).any (fun j => decide (j ∈ R)) then 1 else 0 := by
  simp only [occupancy, card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

omit [MeasurableSpace Ω] in
private lemma occupancy_le (R : Finset (Fin d)) (n : ℕ) (ω : Ω) : occupancy R X n ω ≤ n :=
  (card_filter_le _ _).trans (by simp)

-- The occupancy time as a function of the trajectory.
private def pathOcc (R : Finset (Fin d)) {n : ℕ} (x : Fin (n + 1) → Option (Fin d)) : ℕ :=
  (univ.filter fun k : Fin n => (x k.castSucc).any fun j => decide (j ∈ R)).card

omit [MeasurableSpace Ω] in
private lemma occupancy_eq_pathOcc (R : Finset (Fin d)) (n : ℕ) (ω : Ω) :
    occupancy R X n ω = pathOcc R (traj X n ω) := rfl

-- The term `R p^R(a - 1, n) + (Id - R) p^R(a, n)` at stage `l`, with `p^R(-1, n) = 0`.
private def shifted (R : Finset (Fin d)) (p : ℕ → Fin d → ℝ) (a : ℕ) (l : Fin d) : ℝ :=
  if l ∈ R then (if a = 0 then 0 else p (a - 1) l) else p a l

omit [IsFiniteMeasure P] in
private lemma real_occ_add (R : Finset (Fin d)) (a n : ℕ) (l : Fin d) :
    P.real {ω | occupancy R X n ω + (if (X n ω).any (fun j => decide (j ∈ R)) then 1 else 0) = a ∧
        X n ω = some l} = shifted R (fun a => occupancyLaw R X P a n) a l := by
  unfold shifted occupancyLaw
  by_cases hl : l ∈ R
  · simp only [hl, ite_true]
    by_cases ha : a = 0
    · simp only [ha, ite_true]
      have : {ω | occupancy R X n ω + (if (X n ω).any (fun j => decide (j ∈ R)) then 1 else 0) =
          0 ∧ X n ω = some l} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h hX'
        simp [hX', hl] at h
      rw [this, measureReal_empty]
    · simp only [ha, ite_false]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hX'⟩
        refine ⟨?_, hX'⟩
        simp only [hX', Option.any_some, hl, decide_true, ite_true] at h
        omega
      · rintro ⟨h, hX'⟩
        refine ⟨?_, hX'⟩
        simp only [hX', Option.any_some, hl, decide_true, ite_true]
        omega
  · simp only [hl, ite_false]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hX'⟩
      refine ⟨?_, hX'⟩
      simpa [hX', hl] using h
    · rintro ⟨h, hX'⟩
      refine ⟨?_, hX'⟩
      simpa [hX', hl] using h

private lemma occupancyLaw_succ_eq (hX : IsStageChain B v P X) (R : Finset (Fin d)) (a n : ℕ)
    (j : Fin d) : occupancyLaw R X P a (n + 1) j =
      ∑ l, B n j l * shifted R (fun a => occupancyLaw R X P a n) a l := by
  set Q : (Fin (n + 1) → Option (Fin d)) → Prop := fun x => pathOcc R x +
    (if (x (Fin.last n)).any (fun j => decide (j ∈ R)) then 1 else 0) = a with hQ
  have hE : {ω | occupancy R X (n + 1) ω = a ∧ X (n + 1) ω = some j} =
      {ω | Q (traj X n ω) ∧ X (n + 1) ω = some j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, occupancy_succ, occupancy_eq_pathOcc, hQ]
    rfl
  rw [occupancyLaw, hE, real_step hX n Q (some j), Fintype.sum_option]
  simp only [stepProb, zero_mul, zero_add]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  rw [← real_occ_add R a n l]
  congr 1

omit [IsFiniteMeasure P] in
private lemma real_X_zero (hX : IsStageChain B v P X) (s : Option (Fin d)) :
    P.real {ω | X 0 ω = s} = initProb v s := by
  have h := hX.real_path 0 fun _ => s
  simp only [univ_eq_empty, prod_empty, mul_one] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h k
    rwa [show k = 0 from Fin.ext (by omega)]
  · intro h
    exact h 0

-- The probability `P{X_0, …, X_n ≠ death, X_n = j}` of being alive in stage `j` at time `n` is
-- `(Φ(n, 0) v)_j`.
private lemma real_alive (hX : IsStageChain B v P X) (n : ℕ) (j : Fin d) :
    P.real {ω | (∀ k ≤ n, X k ω ≠ none) ∧ X n ω = some j} = (forwardProduct B n *ᵥ v) j := by
  induction n generalizing j with
  | zero =>
    have : {ω | (∀ k ≤ 0, X k ω ≠ none) ∧ X 0 ω = some j} = {ω | X 0 ω = some j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, nonpos_iff_eq_zero, forall_eq, and_iff_right_iff_imp]
      intro h
      simp [h]
    rw [this, real_X_zero hX, forwardProduct, one_mulVec, initProb]
  | succ n ih =>
    set Q : (Fin (n + 1) → Option (Fin d)) → Prop := fun x => ∀ k, x k ≠ none with hQ
    have hE : {ω | (∀ k ≤ n + 1, X k ω ≠ none) ∧ X (n + 1) ω = some j} =
        {ω | Q (traj X n ω) ∧ X (n + 1) ω = some j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hQ, traj]
      constructor
      · rintro ⟨h, hj⟩
        exact ⟨fun k => h k (by omega), hj⟩
      · rintro ⟨h, hj⟩
        refine ⟨fun k hk => ?_, hj⟩
        rcases Nat.lt_or_eq_of_le hk with hk | rfl
        · exact h ⟨k, by omega⟩
        · simp [hj]
    have hR : ∀ l, {ω | Q (traj X n ω) ∧ X n ω = some l} =
        {ω | (∀ k ≤ n, X k ω ≠ none) ∧ X n ω = some l} := fun l => by
      ext ω
      simp only [Set.mem_ofPred_eq, hQ, traj]
      constructor
      · rintro ⟨h, hl⟩
        exact ⟨fun k hk => h ⟨k, by omega⟩, hl⟩
      · rintro ⟨h, hl⟩
        exact ⟨fun k => h k (by omega), hl⟩
    rw [hE, real_step hX n Q (some j), Fintype.sum_option]
    simp only [stepProb, zero_mul, zero_add, hR, ih]
    rw [forwardProduct, ← mulVec_mulVec]
    simp [mulVec, dotProduct]

-- A dead individual does not come back to life, almost surely.
private lemma real_dead_alive (hX : IsStageChain B v P X) {m n : ℕ} (hmn : m ≤ n) (j : Fin d) :
    P.real {ω | X m ω = none ∧ X n ω = some j} = 0 := by
  induction n, hmn using Nat.le_induction generalizing j with
  | base =>
    have : {ω | X m ω = none ∧ X m ω = some j} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      simp [h]
    rw [this, measureReal_empty]
  | succ n hmn ih =>
    set Q : (Fin (n + 1) → Option (Fin d)) → Prop := fun x => x ⟨m, by omega⟩ = none with hQ
    have hE : {ω | X m ω = none ∧ X (n + 1) ω = some j} =
        {ω | Q (traj X n ω) ∧ X (n + 1) ω = some j} := by
      ext ω
      simp [hQ, traj]
    have hR : ∀ l, {ω | Q (traj X n ω) ∧ X n ω = some l} = {ω | X m ω = none ∧ X n ω = some l} :=
      fun l => by
        ext ω
        simp [hQ, traj]
    rw [hE, real_step hX n Q (some j), Fintype.sum_option]
    simp [stepProb, hR, ih]

private lemma measure_dead_alive (hX : IsStageChain B v P X) (n : ℕ) (j : Fin d) :
    P {ω | (∃ k ≤ n, X k ω = none) ∧ X n ω = some j} = 0 := by
  have : {ω | (∃ k ≤ n, X k ω = none) ∧ X n ω = some j} ⊆
      ⋃ k ∈ range (n + 1), {ω | X k ω = none ∧ X n ω = some j} := by
    rintro ω ⟨⟨k, hk, hkn⟩, hj⟩
    simp only [Set.mem_iUnion, mem_range, Set.mem_ofPred_eq]
    exact ⟨k, by omega, hkn, hj⟩
  refine measure_mono_null this ?_
  refine (measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have hm : MeasurableSet {ω | X k ω = none ∧ X n ω = some j} :=
    (hX.measurableSet k none).inter (hX.measurableSet n (some j))
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp (real_dead_alive hX hk' j)

-- Being alive at time `n` in a stage means having been alive at every earlier time, almost surely.
private lemma real_alive_and (hX : IsStageChain B v P X) (n : ℕ) (j : Fin d) (E : Set Ω) :
    P.real {ω | (∀ k ≤ n, X k ω ≠ none) ∧ ω ∈ E ∧ X n ω = some j} =
      P.real {ω | ω ∈ E ∧ X n ω = some j} := by
  refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := P))
    exact absurd ⟨hω.1.2.1, hω.1.2.2⟩ hω.2
  · refine measure_mono_null (fun ω hω => ?_) (measure_dead_alive hX n j)
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and] at hω
    refine ⟨?_, hω.1.2⟩
    by_contra h
    simp only [not_exists, not_and] at h
    exact hω.2 h hω.1.1 hω.1.2

omit [MeasurableSpace Ω] in
private lemma lifetime_eq_coe_iff (n : ℕ) (ω : Ω) :
    lifetime X ω = (n : ℕ∞) ↔ X n ω = none ∧ ∀ k < n, X k ω ≠ none := by
  classical
  unfold lifetime
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
  · simp only [ENat.top_ne_natCast, false_iff, not_and]
    exact fun hn => absurd ⟨n, hn⟩ h

omit [MeasurableSpace Ω] in
private lemma lifetimeOccupancy_eq_coe_iff (R : Finset (Fin d)) (a : ℕ) (ω : Ω) :
    lifetimeOccupancy R X ω = (a : ℕ∞) ↔
      ∃ n, (X n ω = none ∧ ∀ k < n, X k ω ≠ none) ∧ occupancy R X n ω = a := by
  classical
  unfold lifetimeOccupancy
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · intro ha
      exact ⟨Nat.find h, (Nat.find_eq_iff h).mp rfl, ha⟩
    · rintro ⟨n, hn, ha⟩
      rwa [(Nat.find_eq_iff h).mpr hn]
  · simp only [ENat.top_ne_natCast, false_iff, not_exists, not_and]
    exact fun n hn => absurd ⟨n, hn.1⟩ h

-- The probability of dying at time `n + 1` with occupancy time `a`.
private lemma real_lifetime_occupancy (hX : IsStageChain B v P X) (R : Finset (Fin d)) (a n : ℕ) :
    P.real {ω | lifetime X ω = ((n + 1 : ℕ) : ℕ∞) ∧ occupancy R X (n + 1) ω = a} =
      ∑ l, deathProb B n l * shifted R (fun a => occupancyLaw R X P a n) a l := by
  set Q : (Fin (n + 1) → Option (Fin d)) → Prop := fun x => (∀ k, x k ≠ none) ∧ pathOcc R x +
    (if (x (Fin.last n)).any (fun j => decide (j ∈ R)) then 1 else 0) = a with hQ
  have hE : {ω | lifetime X ω = ((n + 1 : ℕ) : ℕ∞) ∧ occupancy R X (n + 1) ω = a} =
      {ω | Q (traj X n ω) ∧ X (n + 1) ω = none} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lifetime_eq_coe_iff, occupancy_succ, occupancy_eq_pathOcc, hQ]
    constructor
    · rintro ⟨⟨hd, ha⟩, ho⟩
      exact ⟨⟨fun k => ha k (by omega), ho⟩, hd⟩
    · rintro ⟨⟨ha, ho⟩, hd⟩
      exact ⟨⟨hd, fun k hk => ha ⟨k, by omega⟩⟩, ho⟩
  have hnone : {ω | Q (traj X n ω) ∧ X n ω = none} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hQ]
    intro h hn
    exact h.1 (Fin.last n) (by simpa [traj] using hn)
  have hR : ∀ l, {ω | Q (traj X n ω) ∧ X n ω = some l} =
      {ω | (∀ k ≤ n, X k ω ≠ none) ∧ ω ∈ {ω | occupancy R X n ω +
        (if (X n ω).any (fun j => decide (j ∈ R)) then 1 else 0) = a} ∧ X n ω = some l} :=
    fun l => by
      ext ω
      simp only [Set.mem_ofPred_eq, hQ, occupancy_eq_pathOcc]
      constructor
      · rintro ⟨⟨ha, ho⟩, hl⟩
        exact ⟨fun k hk => ha ⟨k, by omega⟩, ho, hl⟩
      · rintro ⟨ha, ho, hl⟩
        exact ⟨⟨fun k => ha k (by omega), ho⟩, hl⟩
  rw [hE, real_step hX n Q none, Fintype.sum_option, hnone, measureReal_empty, mul_zero, zero_add]
  refine sum_congr rfl fun l _ => ?_
  rw [hR, real_alive_and hX, stepProb]
  exact congrArg _ (real_occ_add R a n l)

omit [IsFiniteMeasure P] in
private lemma measurableSet_lifetime_eq (hX : IsStageChain B v P X) (n : ℕ) :
    MeasurableSet {ω | lifetime X ω = (n : ℕ∞)} := by
  have : {ω | lifetime X ω = (n : ℕ∞)} =
      {ω | X n ω = none} ∩ ⋂ k ∈ range n, {ω | X k ω = none}ᶜ := by
    ext ω
    simp [lifetime_eq_coe_iff]
  rw [this]
  exact (hX.measurableSet n none).inter
    (Finset.measurableSet_biInter _ fun k _ => (hX.measurableSet k none).compl)

omit [IsFiniteMeasure P] in
private lemma measurableSet_occupancy_eq (hX : IsStageChain B v P X) (R : Finset (Fin d))
    (n a : ℕ) : MeasurableSet {ω | occupancy R X n ω = a} :=
  measurableSet_traj_mem hX n {x | pathOcc R x = a}

private lemma hasSum_real_iUnion {F : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (F n))
    (hd : Pairwise fun m n => Disjoint (F m) (F n)) :
    HasSum (fun n => P.real (F n)) (P.real (⋃ n, F n)) := by
  have h := measure_iUnion hd hm (μ := P)
  have hne : ∀ n, P (F n) ≠ ∞ := fun n => measure_ne_top P _
  have hsum : ∑' n, P (F n) ≠ ∞ := h ▸ measure_ne_top P _
  have hs := ENNReal.summable_toReal hsum
  simp only [measureReal_def]
  rw [h, ENNReal.tsum_toReal_eq hne]
  exact hs.hasSum

-- The distribution of the lifetime occupancy time, with the term of each death time.
private lemma hasSum_real_lifetimeOccupancy (hX : IsStageChain B v P X) (R : Finset (Fin d))
    (a : ℕ) :
    HasSum (fun n => ∑ l, deathProb B n l * shifted R (fun a => occupancyLaw R X P a n) a l)
      (P.real {ω | lifetimeOccupancy R X ω = (a : ℕ∞)}) := by
  set F : ℕ → Set Ω := fun n => {ω | lifetime X ω = (n : ℕ∞) ∧ occupancy R X n ω = a} with hF
  have hE : {ω | lifetimeOccupancy R X ω = (a : ℕ∞)} = ⋃ n, F n := by
    ext ω
    simp [hF, lifetimeOccupancy_eq_coe_iff, lifetime_eq_coe_iff]
  have hm : ∀ n, MeasurableSet (F n) := fun n =>
    (measurableSet_lifetime_eq hX n).inter (measurableSet_occupancy_eq hX R n a)
  have hd : Pairwise fun m n => Disjoint (F m) (F n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω h1 h2 => hmn ?_
    have := h1.1.symm.trans h2.1
    exact_mod_cast this
  have h := hasSum_real_iUnion (P := P) hm hd
  rw [← hE] at h
  have h0 : P.real (F 0) = 0 := by
    refine measureReal_mono_null (fun ω hω => ?_) (real_X_zero hX none)
    have := (lifetime_eq_coe_iff 0 ω).mp (by exact_mod_cast hω.1)
    exact this.1
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [range_one, sum_singleton, h0, sub_zero] at h1
  convert h1 using 1
  funext n
  exact (real_lifetime_occupancy hX R a n).symm

private lemma sum_shifted_split (R : Finset (Fin d)) (f : Fin d → ℝ) (p : ℕ → Fin d → ℝ) (a : ℕ) :
    (∑ l, f l * shifted R p 0 l = ∑ l ∈ Rᶜ, f l * p 0 l) ∧
    (∑ l, f l * shifted R p (a + 1) l = ∑ l ∈ R, f l * p a l + ∑ l ∈ Rᶜ, f l * p (a + 1) l) := by
  constructor
  · rw [← sum_add_sum_compl R]
    have h1 : ∑ l ∈ R, f l * shifted R p 0 l = 0 :=
      sum_eq_zero fun l hl => by simp [shifted, hl]
    have h2 : ∑ l ∈ Rᶜ, f l * shifted R p 0 l = ∑ l ∈ Rᶜ, f l * p 0 l :=
      sum_congr rfl fun l hl => by simp [shifted, mem_compl.mp hl]
    rw [h1, h2, zero_add]
  · rw [← sum_add_sum_compl R]
    congr 1
    · exact sum_congr rfl fun l hl => by simp [shifted, hl]
    · exact sum_congr rfl fun l hl => by simp [shifted, mem_compl.mp hl]

private lemma add_one_pow_eq (x : ℝ) (k : ℕ) :
    (x + 1) ^ k = x ^ k + ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * x ^ (k - i) := by
  rw [add_comm x 1, add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  simp only [Nat.succ_eq_add_one, zero_add, Ico_add_one_right_eq_Icc, one_pow, one_mul,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

private lemma sum_pow_mul_shifted (R : Finset (Fin d)) (p : ℕ → Fin d → ℝ) (k n : ℕ) (l : Fin d)
    (hp : p (n + 1) l = 0) :
    ∑ a ∈ range (n + 2), (a : ℝ) ^ k * shifted R p a l =
      ∑ a ∈ range (n + 1), (a : ℝ) ^ k * p a l +
        if l ∈ R then
          ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * ∑ a ∈ range (n + 1), (a : ℝ) ^ (k - i) * p a l
        else 0 := by
  by_cases hl : l ∈ R
  · simp only [shifted, hl, ite_true]
    rw [sum_range_succ']
    simp only [Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one,
      ite_true, mul_zero, add_zero, add_one_pow_eq, add_mul, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  · simp only [shifted, hl, ite_false, add_zero]
    rw [sum_range_succ, hp, mul_zero, add_zero]

omit [IsFiniteMeasure P] in
private lemma occupancyLaw_eq_zero (R : Finset (Fin d)) (n : ℕ) (l : Fin d) :
    occupancyLaw R X P (n + 1) n l = 0 := by
  have : {ω | occupancy R X n ω = n + 1 ∧ X n ω = some l} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h
    have := occupancy_le R n ω (X := X)
    omega
  rw [occupancyLaw, this, measureReal_empty]

omit [MeasurableSpace Ω] in
private lemma lifetimeOccupancy_of_lifetime_eq (R : Finset (Fin d)) {n : ℕ} {ω : Ω}
    (h : lifetime X ω = (n : ℕ∞)) : lifetimeOccupancy R X ω = (occupancy R X n ω : ℕ∞) := by
  classical
  have hn := (lifetime_eq_coe_iff n ω).mp h
  have hex : ∃ n, X n ω = none := ⟨n, hn.1⟩
  unfold lifetimeOccupancy
  simp only [hex, ↓reduceDIte]
  rw [(Nat.find_eq_iff hex).mpr hn]

omit [MeasurableSpace Ω] in
private lemma lifetime_ne_top_iff (ω : Ω) : lifetime X ω ≠ ⊤ ↔ ∃ n, X n ω = none := by
  classical
  unfold lifetime
  split_ifs with h
  · simp [h]
  · simp [h]

-- The `k`-th moment of the occupancy time on the event of dying at time `n`.
omit [IsFiniteMeasure P] in
private lemma setLIntegral_lifetime_eq (hX : IsStageChain B v P X) (R : Finset (Fin d)) (k n : ℕ) :
    ∫⁻ ω in {ω | lifetime X ω = (n : ℕ∞)}, (lifetimeOccupancy R X ω : ℝ≥0∞) ^ k ∂P =
      ∑ a ∈ range (n + 1), ((a : ℝ≥0∞)) ^ k *
        P {ω | lifetime X ω = (n : ℕ∞) ∧ occupancy R X n ω = a} := by
  have hA := measurableSet_lifetime_eq hX n
  rw [setLIntegral_congr_fun hA (g := fun ω => ∑ a ∈ range (n + 1),
    {ω | occupancy R X n ω = a}.indicator (fun _ => (a : ℝ≥0∞) ^ k) ω)]
  · rw [lintegral_finsetSum _ fun a _ => (measurable_const.indicator
      (measurableSet_occupancy_eq hX R n a))]
    refine sum_congr rfl fun a _ => ?_
    rw [lintegral_indicator_const (measurableSet_occupancy_eq hX R n a),
      Measure.restrict_apply (measurableSet_occupancy_eq hX R n a)]
    congr 2
    ext ω
    simp [and_comm]
  · intro ω hω
    beta_reduce
    rw [lifetimeOccupancy_of_lifetime_eq R hω, ENat.toENNReal_coe]
    rw [sum_eq_single (occupancy R X n ω)]
    · simp
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro h
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le (occupancy_le R n ω))) h

end Paths

/-! ### Results -/

section Results

variable {B : ℕ → Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {P : Measure Ω}
  {X : ℕ → Ω → Option (Fin d)}

/-- **Lifetime distribution.** Let $X_0, X_1, \dots$ be an inhomogeneous absorbing Markov chain of a
stage-structured model under a probability measure $P$, with $d$ stages, column sub-stochastic
transition matrices $B(n)$ between the stages, initial probability vector $v$ and an absorbing death
state $\dagger$, which an individual in stage $j$ at time $n$ enters with probability
$b_j(n) = 1 - \sum_i B_{ij}(n)$. Let $N = \min\{n : X_n = \dagger\}$ be the lifetime, with
$N = \infty$ if the individual never dies, and $\Phi(n, 0) = B(n - 1) \cdots B(0)$, the identity
matrix for $n = 0$. Then for every $n \in \mathbb N_0$

$$P\{N = n + 1\} = \sum_j b_j(n)\, \bigl(\Phi(n, 0)\, v\bigr)_j = b(n)^T \Phi(n, 0)\, v.$$

Source: G. Chappelle, A. Hastings and M. Rasmussen, "Occupancy times for time-dependent
stage-structured models", Journal of Mathematical Biology 84(3) (2022), 16,
https://doi.org/10.1007/s00285-022-01713-7, Section 2, Proposition 1. -/
theorem real_lifetime_eq (hX : IsStageChain B v P X) (n : ℕ) :
    P.real {ω | lifetime X ω = ((n + 1 : ℕ) : ℕ∞)} =
      ∑ j, deathProb B n j * (forwardProduct B n *ᵥ v) j := by
  have := hX.isProbabilityMeasure
  set Q : (Fin (n + 1) → Option (Fin d)) → Prop := fun x => ∀ k, x k ≠ none with hQ
  have hE : {ω | lifetime X ω = ((n + 1 : ℕ) : ℕ∞)} =
      {ω | Q (traj X n ω) ∧ X (n + 1) ω = none} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lifetime_eq_coe_iff, hQ, traj]
    constructor
    · rintro ⟨hd, ha⟩
      exact ⟨fun k => ha k (by omega), hd⟩
    · rintro ⟨ha, hd⟩
      exact ⟨hd, fun k hk => ha ⟨k, by omega⟩⟩
  have hnone : {ω | Q (traj X n ω) ∧ X n ω = none} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hQ]
    intro h hn
    exact h (Fin.last n) (by simpa [traj] using hn)
  have hR : ∀ l, {ω | Q (traj X n ω) ∧ X n ω = some l} =
      {ω | (∀ k ≤ n, X k ω ≠ none) ∧ X n ω = some l} := fun l => by
    ext ω
    simp only [Set.mem_ofPred_eq, hQ, traj]
    constructor
    · rintro ⟨h, hl⟩
      exact ⟨fun k hk => h ⟨k, by omega⟩, hl⟩
    · rintro ⟨h, hl⟩
      exact ⟨fun k => h k (by omega), hl⟩
  rw [hE, real_step hX n Q none, Fintype.sum_option, hnone, measureReal_empty, mul_zero, zero_add]
  exact sum_congr rfl fun l _ => by rw [hR, real_alive hX, stepProb]

/-- **Occupancy recursion.** Let $X_0, X_1, \dots$ be an inhomogeneous absorbing Markov chain of a
stage-structured model under a probability measure $P$, with $d$ stages, column sub-stochastic
transition matrices $B(n)$ between the stages, initial probability vector $v$ and an absorbing death
state $\dagger$, which an individual in stage $j$ at time $n$ enters with probability
$b_j(n) = 1 - \sum_i B_{ij}(n)$. For a set $R$ of stages, let $A_R(n) = \#\{k < n : X_k \in R\}$ be
the $R$-occupancy time at time $n$, and $p^R_j(a, n) = P\{A_R(n) = a, X_n = j\}$ for every stage $j$
and all $a, n \in \mathbb N_0$. Then $p^R_j(0, 0) = v_j$ and $p^R_j(a, 0) = 0$ for $a \ge 1$, and
for all $a$, $n$ and $j$, with $k$ ranging over the stages,

$$p^R_j(0, n + 1) = \sum_{k \notin R} B_{jk}(n)\, p^R_k(0, n),$$

$$p^R_j(a + 1, n + 1) = \sum_{k \in R} B_{jk}(n)\, p^R_k(a, n) +
  \sum_{k \notin R} B_{jk}(n)\, p^R_k(a + 1, n).$$

Source: G. Chappelle, A. Hastings and M. Rasmussen, "Occupancy times for time-dependent
stage-structured models", Journal of Mathematical Biology 84(3) (2022), 16,
https://doi.org/10.1007/s00285-022-01713-7, Section 2, Definition 1 and Proposition 2 (equation (3)
with its initial and boundary conditions).

Source's version: the source states (3) for $a \ge 1$, with $p^R_k(a - 1, n)$ in the sum over $R$;
it is written here for $a + 1$. -/
theorem occupancyLaw_recursion (hX : IsStageChain B v P X) (R : Finset (Fin d)) :
    (∀ a j, occupancyLaw R X P a 0 j = if a = 0 then v j else 0) ∧
    (∀ n j, occupancyLaw R X P 0 (n + 1) j = ∑ k ∈ Rᶜ, B n j k * occupancyLaw R X P 0 n k) ∧
    (∀ a n j, occupancyLaw R X P (a + 1) (n + 1) j =
      ∑ k ∈ R, B n j k * occupancyLaw R X P a n k +
        ∑ k ∈ Rᶜ, B n j k * occupancyLaw R X P (a + 1) n k) := by
  have := hX.isProbabilityMeasure
  refine ⟨fun a j => ?_, fun n j => ?_, fun a n j => ?_⟩
  · unfold occupancyLaw
    simp only [occupancy_zero]
    split_ifs with ha
    · subst ha
      simp only [true_and]
      rw [real_X_zero hX, initProb]
    · have : {ω | 0 = a ∧ X 0 ω = some j} = ∅ := by
        ext ω
        simp [Ne.symm ha]
      rw [this, measureReal_empty]
  · rw [occupancyLaw_succ_eq hX]
    exact (sum_shifted_split R (B n j) _ 0).1
  · rw [occupancyLaw_succ_eq hX]
    exact (sum_shifted_split R (B n j) _ a).2

/-- **Occupancy moment recursion.** Let $X_0, X_1, \dots$ be an inhomogeneous absorbing Markov chain
of a stage-structured model under a probability measure $P$, with $d$ stages, column sub-stochastic
transition matrices $B(n)$ between the stages, initial probability vector $v$ and an absorbing death
state $\dagger$, which an individual in stage $j$ at time $n$ enters with probability
$b_j(n) = 1 - \sum_i B_{ij}(n)$. For a set $R$ of stages, let $A_R(n) = \#\{k < n : X_k \in R\}$ be
the $R$-occupancy time at time $n$, $p^R_j(a, n) = P\{A_R(n) = a, X_n = j\}$ for every stage $j$,
and

$$m^R_k(n)_j = \sum_{a=0}^{n} a^k\, p^R_j(a, n)$$

for $k, n \in \mathbb N_0$, with $0^0 = 1$; as $A_R(n) \le n$, this is the sum over all
$a \in \mathbb N_0$. Then $m^R_0(0)_j = v_j$, $m^R_k(0)_j = 0$ for $k \ge 1$, and for all $k$, $n$
and $j$, with $l$ ranging over the stages,

$$m^R_k(n + 1)_j = \sum_l B_{jl}(n) \Bigl(m^R_k(n)_l +
  \mathbf 1(l \in R) \sum_{i=1}^{k} \binom{k}{i}\, m^R_{k-i}(n)_l\Bigr),$$

where $\mathbf 1(l \in R)$ is $1$ for $l \in R$ and $0$ otherwise; for $k = 0$ the sum over $i$ is
empty, so that $m^R_0(n + 1) = B(n)\, m^R_0(n)$.

Source: G. Chappelle, A. Hastings and M. Rasmussen, "Occupancy times for time-dependent
stage-structured models", Journal of Mathematical Biology 84(3) (2022), 16,
https://doi.org/10.1007/s00285-022-01713-7, Section 2, Proposition 3.

Source's version: the source states the recursions for $k = 0$ and for $k \ge 1$ separately. -/
theorem occupancyMoment_recursion (hX : IsStageChain B v P X) (R : Finset (Fin d)) :
    (∀ j, occupancyMoment R X P 0 0 j = v j) ∧
    (∀ k j, occupancyMoment R X P (k + 1) 0 j = 0) ∧
    (∀ k n j, occupancyMoment R X P k (n + 1) j =
      ∑ l, B n j l * (occupancyMoment R X P k n l +
        if l ∈ R then ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * occupancyMoment R X P (k - i) n l
        else 0)) := by
  have := hX.isProbabilityMeasure
  have h0 := (occupancyLaw_recursion hX R).1
  refine ⟨fun j => ?_, fun k j => ?_, fun k n j => ?_⟩
  · simp [occupancyMoment, h0]
  · simp [occupancyMoment, h0]
  · unfold occupancyMoment
    simp_rw [occupancyLaw_succ_eq hX]
    rw [show ∑ a ∈ range (n + 1 + 1), (a : ℝ) ^ k *
        ∑ l, B n j l * shifted R (fun a => occupancyLaw R X P a n) a l =
        ∑ l, B n j l * ∑ a ∈ range (n + 2), (a : ℝ) ^ k *
          shifted R (fun a => occupancyLaw R X P a n) a l from by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring]
    exact sum_congr rfl fun l _ => by
      rw [sum_pow_mul_shifted R _ k n l (occupancyLaw_eq_zero R n l)]

/-- **Lifetime occupancy distribution.** Let $X_0, X_1, \dots$ be an inhomogeneous absorbing Markov
chain of a stage-structured model under a probability measure $P$, with $d$ stages, column
sub-stochastic transition matrices $B(n)$ between the stages, initial probability vector $v$ and an
absorbing death state $\dagger$, which an individual in stage $j$ at time $n$ enters with
probability $b_j(n) = 1 - \sum_i B_{ij}(n)$. For a set $R$ of stages, let
$A_R(n) = \#\{k < n : X_k \in R\}$ be the $R$-occupancy time at time $n$,
$p^R_j(a, n) = P\{A_R(n) = a, X_n = j\}$ for every stage $j$, and $N = \min\{n : X_n = \dagger\}$
the lifetime. Let the lifetime $R$-occupancy time be $\tau_R = A_R(N)$ if the individual dies, and
$\tau_R = \infty$ if it never dies, so that for $a \in \mathbb N_0$ the event $\{\tau_R = a\}$ is
that the individual dies after spending $a$ time steps in $R$. Then

$$P\{\tau_R = 0\} = \sum_{n=0}^{\infty} \sum_{j \notin R} b_j(n)\, p^R_j(0, n),$$

$$P\{\tau_R = a + 1\} = \sum_{n=0}^{\infty} \Bigl(\sum_{j \in R} b_j(n)\, p^R_j(a, n) +
  \sum_{j \notin R} b_j(n)\, p^R_j(a + 1, n)\Bigr)$$

for every $a \in \mathbb N_0$, the series converging, with $j$ ranging over the stages.

Source: G. Chappelle, A. Hastings and M. Rasmussen, "Occupancy times for time-dependent
stage-structured models", Journal of Mathematical Biology 84(3) (2022), 16,
https://doi.org/10.1007/s00285-022-01713-7, Section 2, Theorem 1, equation (4).

Source's version: the source states (4) for $a \ge 1$ as
$P\{\tau_R = a\} = \sum_n b(n)^T \bigl(R\, p^R(a - 1, n) + (\mathrm{Id} - R)\, p^R(a, n)\bigr)$, for
$\tau_R = A_R(N)$, and proves it by summing $P\{A_R(n) = a, N = n\}$ over the times $n$; the
convention $\tau_R = \infty$ when the individual never dies, under which the formula holds without
assuming that death is certain, and the case $a = 0$ are introduced here. -/
theorem hasSum_real_lifetimeOccupancy_eq (hX : IsStageChain B v P X) (R : Finset (Fin d)) :
    HasSum (fun n => ∑ j ∈ Rᶜ, deathProb B n j * occupancyLaw R X P 0 n j)
      (P.real {ω | lifetimeOccupancy R X ω = 0}) ∧
    ∀ a, HasSum (fun n => ∑ j ∈ R, deathProb B n j * occupancyLaw R X P a n j +
        ∑ j ∈ Rᶜ, deathProb B n j * occupancyLaw R X P (a + 1) n j)
      (P.real {ω | lifetimeOccupancy R X ω = ((a + 1 : ℕ) : ℕ∞)}) := by
  have := hX.isProbabilityMeasure
  refine ⟨?_, fun a => ?_⟩
  · have h := hasSum_real_lifetimeOccupancy hX R 0
    simp only [Nat.cast_zero] at h
    convert h using 1
    funext n
    exact (sum_shifted_split R (deathProb B n) (fun a => occupancyLaw R X P a n) 0).1.symm
  · have h := hasSum_real_lifetimeOccupancy hX R (a + 1)
    convert h using 1
    funext n
    exact (sum_shifted_split R (deathProb B n) (fun a => occupancyLaw R X P a n) a).2.symm

/-- **Lifetime occupancy moments.** Let $X_0, X_1, \dots$ be an inhomogeneous absorbing Markov chain
of a stage-structured model under a probability measure $P$, with $d$ stages, column sub-stochastic
transition matrices $B(n)$ between the stages, initial probability vector $v$ and an absorbing death
state $\dagger$, which an individual in stage $j$ at time $n$ enters with probability
$b_j(n) = 1 - \sum_i B_{ij}(n)$. For a set $R$ of stages, let $A_R(n) = \#\{k < n : X_k \in R\}$ be
the $R$-occupancy time at time $n$, $p^R_j(a, n) = P\{A_R(n) = a, X_n = j\}$ and
$m^R_k(n)_j = \sum_{a=0}^{n} a^k\, p^R_j(a, n)$ (with $0^0 = 1$) for every stage $j$,
$N = \min\{n : X_n = \dagger\}$ the lifetime, and $\tau_R$ the lifetime $R$-occupancy time,
$\tau_R = A_R(N)$ if the individual dies and $\tau_R = \infty$ if it never dies. Then for every
$k \in \mathbb N_0$, in $[0, \infty]$,

$$\int_{\{N < \infty\}} \tau_R^k \, dP = \sum_{n=0}^{\infty} \sum_j b_j(n) \Bigl(m^R_k(n)_j +
  \mathbf 1(j \in R) \sum_{i=1}^{k} \binom{k}{i}\, m^R_{k-i}(n)_j\Bigr),$$

where $\mathbf 1(j \in R)$ is $1$ for $j \in R$ and $0$ otherwise and $j$ ranges over the stages;
and if the individual dies $P$-almost surely, this series is also
$\mathbb E(\tau_R^k) = \int \tau_R^k \, dP$.

Source: G. Chappelle, A. Hastings and M. Rasmussen, "Occupancy times for time-dependent
stage-structured models", Journal of Mathematical Biology 84(3) (2022), 16,
https://doi.org/10.1007/s00285-022-01713-7, Section 2, Theorem 1, equation (5).

Source's version: the source states (5) for $k \ge 1$ as an identity for $\mathbb E(\tau_R^k)$, and
proves it from (4) by summing $a^k P\{\tau_R = a\}$ over $a$; the restriction to $N < \infty$, and
the hypothesis that death is almost sure for $\mathbb E(\tau_R^k)$, are introduced here. -/
theorem lintegral_lifetimeOccupancy_pow (hX : IsStageChain B v P X) (R : Finset (Fin d)) (k : ℕ) :
    ∫⁻ ω in {ω | lifetime X ω ≠ ⊤}, (lifetimeOccupancy R X ω : ℝ≥0∞) ^ k ∂P =
      ∑' n, ENNReal.ofReal (∑ j, deathProb B n j * (occupancyMoment R X P k n j +
        if j ∈ R then ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * occupancyMoment R X P (k - i) n j
        else 0)) ∧
    ((∀ᵐ ω ∂P, ∃ n, X n ω = none) →
      ∫⁻ ω, (lifetimeOccupancy R X ω : ℝ≥0∞) ^ k ∂P =
        ∑' n, ENNReal.ofReal (∑ j, deathProb B n j * (occupancyMoment R X P k n j +
          if j ∈ R then ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * occupancyMoment R X P (k - i) n j
          else 0))) := by
  have := hX.isProbabilityMeasure
  have hdeath : ∀ n j, 0 ≤ deathProb B n j := fun n j => sub_nonneg.mpr (hX.sum_le_one n j)
  have hmain : ∫⁻ ω in {ω | lifetime X ω ≠ ⊤}, (lifetimeOccupancy R X ω : ℝ≥0∞) ^ k ∂P =
      ∑' n, ENNReal.ofReal (∑ j, deathProb B n j * (occupancyMoment R X P k n j +
        if j ∈ R then ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * occupancyMoment R X P (k - i) n j
        else 0)) := by
    have hU : {ω | lifetime X ω ≠ ⊤} = ⋃ n : ℕ, {ω | lifetime X ω = (n : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, ENat.ne_top_iff_exists]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩
    have hd : Pairwise fun m n : ℕ => Disjoint {ω | lifetime X ω = (m : ℕ∞)}
        {ω | lifetime X ω = (n : ℕ∞)} := by
      intro m n hmn
      refine Set.disjoint_left.mpr fun ω h1 h2 => hmn ?_
      exact_mod_cast (show (m : ℕ∞) = n from h1.symm.trans h2)
    rw [hU, lintegral_iUnion (measurableSet_lifetime_eq hX) hd]
    simp_rw [setLIntegral_lifetime_eq hX R k]
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : ∑ a ∈ range (0 + 1), ((a : ℝ≥0∞)) ^ k *
        P {ω | lifetime X ω = ((0 : ℕ) : ℕ∞) ∧ occupancy R X 0 ω = a} = 0 := by
      refine sum_eq_zero fun a _ => ?_
      have : P {ω | lifetime X ω = ((0 : ℕ) : ℕ∞) ∧ occupancy R X 0 ω = a} = 0 := by
        refine measure_mono_null (t := {ω | X 0 ω = none})
          (fun ω hω => ((lifetime_eq_coe_iff 0 ω).mp hω.1).1) ?_
        exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp (real_X_zero hX none)
      rw [this, mul_zero]
    rw [h0, zero_add]
    refine tsum_congr fun n => ?_
    have hterm : ∀ a : ℕ, ((a : ℝ≥0∞)) ^ k *
        P {ω | lifetime X ω = ((n + 1 : ℕ) : ℕ∞) ∧ occupancy R X (n + 1) ω = a} =
        ENNReal.ofReal ((a : ℝ) ^ k *
          P.real {ω | lifetime X ω = ((n + 1 : ℕ) : ℕ∞) ∧ occupancy R X (n + 1) ω = a}) := by
      intro a
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg a),
        ENNReal.ofReal_natCast, ofReal_measureReal]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
    congr 1
    simp_rw [real_lifetime_occupancy hX R, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    have := sum_pow_mul_shifted R (fun a => occupancyLaw R X P a n) k n l
      (occupancyLaw_eq_zero R n l)
    rw [show ∑ a ∈ range (n + 1 + 1), (a : ℝ) ^ k *
        (deathProb B n l * shifted R (fun a => occupancyLaw R X P a n) a l) =
        deathProb B n l * ∑ a ∈ range (n + 2), (a : ℝ) ^ k *
          shifted R (fun a => occupancyLaw R X P a n) a l from by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring, this]
    rfl
  refine ⟨hmain, fun hae => ?_⟩
  rw [← hmain, Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [hae] with ω hω
  exact (lifetime_ne_top_iff ω).mpr hω

end Results

end Domains.Biology.Ecology.OccupancyTimes
