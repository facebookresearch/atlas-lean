/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import MathlibExt.GameTheory.SymmetricZeroSumGame
public import MathlibExt.LinearAlgebra.Matrix.InvertibleTournamentCriterion
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.Probability.FiniteProbability
import MathlibExt.GameTheory.OddSupportSkewOptima
import MathlibExt.LinearAlgebra.Matrix.MeanTournamentDeterminant
import Mathlib.Tactic

/-!
# For two or more answers, the winner of a random tournament mixes half of them on average

A tournament on $n \ge 1$ answers prefers, for each pair of distinct answers, one of them to the
other with probability $1$: $P(i, j) = 1$ if $i$ beats $j$, $P(i, j) = 0$ if $j$ beats $i$, and
$P(i, i) = 1/2$, so that the values are complementary preference probabilities. Every tournament has
a unique von Neumann winner, the policy $\pi$ with $\sum_i \pi(i) P(i, j) \ge 1/2$ for every answer
$j$, and it mixes an odd number of answers. Each set of answers of odd size is its support for the
same number, $2^{\binom n2 - (n-1)}$, of the $2^{\binom n2}$ labelled tournaments, and no set of
even size is. So, for $n \ge 2$, the von Neumann winner of a tournament drawn uniformly among the
$2^{\binom n2}$ labelled tournaments on $n$ answers mixes $n/2$ answers on average.

* `eq_of_odd`: a finite symmetric zero-sum game whose payoff matrix is skew-symmetric with odd
  integer entries off the diagonal has at most one solution.
* `tournamentPreference`: the preference $P_T$ of a matrix $T$ of booleans: $1$, $0$ or $1/2$ as
  above; for a tournament its values are complementary preference probabilities, $0$ or $1$ off the
  diagonal and $1/2$ on it, and for an arbitrary matrix of booleans the formula defines weights.
* `existsUnique_isVonNeumannWinner`: for $n \ge 1$, every tournament has exactly one von Neumann
  winner.
* `odd_card_support`: the von Neumann winner of a tournament charges an odd number of answers, and
  it is preferred with probability above $1/2$ to every answer that it does not charge.
* `card_support_eq`: for $n \ge 1$ and every set $S$ of answers, the number of tournaments whose
  von Neumann winner has support $S$ is $2^{\binom n2 - (n-1)}$ if $|S|$ is odd and $0$ if $|S|$ is
  even.
* `mean_card_support`: for $n \ge 2$, there are $2^{\binom n2}$ tournaments, and the mean over all
  of them, each counted once, of the number of answers charged by the von Neumann winner is $n/2$.

**Reading.** For $n = 3$, the cyclic tournament in which $0$ beats $1$, $1$ beats $2$ and $2$ beats
$0$ has the uniform winner. The full set and the singleton $\{0\}$ are each the support for two
tournaments. For $n = 5$, each odd set of answers is the support for $64$ of the $1024$ tournaments,
and the winner mixes $5/2$ answers on average.

## References

* D. C. Fisher and R. B. Reeves, *Optimal strategies for random tournament games*, Linear Algebra
  and its Applications 217 (1995), 83–85.
* G. Laffond, J.-F. Laslier and M. Le Breton, *The bipartisan set of a tournament game*, Games and
  Economic Behavior 5 (1993), 182–201.
* G. Laffond, J.-F. Laslier and M. Le Breton, *A theorem on symmetric two-player zero-sum games*,
  Journal of Economic Theory 72 (1997), 426–431.
* M. Le Breton, *On the uniqueness of equilibrium in symmetric two-player zero-sum games with
  integer payoffs*, Économie publique 17 (2005/2), 187–195.
* F. Brandl, *The distribution of optimal strategies in symmetric zero-sum games*, Games and
  Economic Behavior 104 (2017), 674–680 (arXiv:1611.06845v3).
* R. Munos et al., *Nash learning from human feedback*, ICML 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame.TournamentWinner

open Finset Convexity Matrix
open MathlibExt.GameTheory (IsSymmetricZeroSumSolution)
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (IsTournament)
open Cslib.MachineLearning.PreferenceGame.Unregularized (IsVonNeumannWinner
  isVonNeumannWinner_iff_forall_pure exists_isVonNeumannWinner)

section Uniqueness

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℤ}

omit [Fintype ι] in
-- Skew symmetry of the real matrix is skew symmetry of the integer matrix.
private lemma int_skew (hM : (M.map ((↑) : ℤ → ℝ))ᵀ = -M.map ((↑) : ℤ → ℝ)) (i j : ι) :
    M j i = -M i j := by
  have h := congrFun (congrFun hM i) j
  simp only [transpose_apply, map_apply, Matrix.neg_apply] at h
  exact_mod_cast h

omit [Fintype ι] in
-- Modulo 2, a principal submatrix of even size has determinant 1.
private lemma det_cast_zmod_two [DecidableEq ι] (hM : ∀ i j, i ≠ j → Odd (M i j))
    (hd : ∀ i, M i i = 0) (T : Finset ι) (hT : Even T.card) :
    ((Matrix.of fun a b : T => M a b).det : ZMod 2) = 1 := by
  have hmap : (Int.castRingHom (ZMod 2)).mapMatrix (Matrix.of fun a b : T => M a b) =
      1 + replicateCol Unit (fun _ : T => (1 : ZMod 2)) *
        replicateRow Unit (fun _ : T => (1 : ZMod 2)) := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Matrix.add_apply, Matrix.mul_apply]
    simp only [replicateCol_apply, replicateRow_apply, mul_one, Finset.univ_unique,
      Finset.sum_singleton, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [hd, Int.cast_zero, ↓reduceIte]
      decide
    · simp only [hab, ↓reduceIte,
        ZMod.intCast_eq_one_iff_odd.2 (hM a b fun h => hab (Subtype.ext h))]
      decide
  rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det, hmap,
    det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]
  rw [(ZMod.natCast_eq_zero_iff_even).2 hT, add_zero]

-- A weighting supported on a set of even size and killed there by the matrix is zero.
private lemma eq_zero_of_mulVec (hM : ∀ i j, i ≠ j → Odd (M i j)) (hd : ∀ i, M i i = 0)
    (T : Finset ι) (hT : Even T.card) (w : ι → ℝ) (hw : ∀ a ∉ T, w a = 0)
    (hk : ∀ b ∈ T, ∑ a, (M b a : ℝ) * w a = 0) : w = 0 := by
  classical
  set K := Matrix.of fun a b : T => M a b
  have hdet : K.det ≠ 0 := fun h => by
    have := det_cast_zmod_two hM hd T hT
    rw [h, Int.cast_zero] at this
    exact absurd this (by decide)
  have hdetR : ((Int.castRingHom ℝ).mapMatrix K).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (Int.cast_ne_zero).2 hdet
  have hv : (Int.castRingHom ℝ).mapMatrix K *ᵥ (fun a : T => w a) = 0 := by
    funext b
    have h := hk b b.2
    rw [← Finset.sum_subset (subset_univ T) fun a _ ha => by rw [hw a ha, mul_zero]] at h
    rw [← Finset.sum_coe_sort T] at h
    simpa [mulVec, dotProduct, K] using h
  by_contra hne
  have hne' : (fun a : T => w a) ≠ 0 := by
    intro h0
    apply hne
    funext a
    by_cases ha : a ∈ T
    · exact congrFun h0 ⟨a, ha⟩
    · exact hw a ha
  exact hdetR (exists_mulVec_eq_zero_iff.1 ⟨_, hne', hv⟩)

-- Two solutions: the payoff of each against the support of the other vanishes.
private lemma mulVec_eq_zero_of_pos {P : Matrix ι ι ℝ} {p q : StdSimplex ℝ ι}
    (hp : IsSymmetricZeroSumSolution P p) (hq : IsSymmetricZeroSumSolution P q) {b : ι}
    (hb : 0 < q.weights b) : (P *ᵥ p.weights) b = 0 := by
  have hskew : (q.weights : ι → ℝ) ⬝ᵥ (P *ᵥ p.weights) =
      -((p.weights : ι → ℝ) ⬝ᵥ (P *ᵥ q.weights)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hp.1, neg_mulVec, dotProduct_comm,
      dotProduct_neg]
  have h₁ : ∀ x ∈ (univ : Finset ι), 0 ≤ q.weights x * (P *ᵥ p.weights) x :=
    fun x _ => mul_nonneg (q.nonneg x) (hp.2 x)
  have h₂ : ∀ x ∈ (univ : Finset ι), 0 ≤ p.weights x * (P *ᵥ q.weights) x :=
    fun x _ => mul_nonneg (p.nonneg x) (hq.2 x)
  have hs : ∑ x, q.weights x * (P *ᵥ p.weights) x = 0 := by
    have e1 : (q.weights : ι → ℝ) ⬝ᵥ (P *ᵥ p.weights) = ∑ x, q.weights x * (P *ᵥ p.weights) x :=
      rfl
    have e2 : (p.weights : ι → ℝ) ⬝ᵥ (P *ᵥ q.weights) = ∑ x, p.weights x * (P *ᵥ q.weights) x :=
      rfl
    rw [e1, e2] at hskew
    exact le_antisymm (by linarith [Finset.sum_nonneg h₂]) (Finset.sum_nonneg h₁)
  have hb' := (Finset.sum_eq_zero_iff_of_nonneg h₁).1 hs b (mem_univ b)
  rcases mul_eq_zero.1 hb' with h | h
  · exact absurd h hb.ne'
  · exact h

/-- **A finite symmetric zero-sum game whose skew-symmetric payoff matrix has odd integer entries
off the diagonal has at most one solution.** Let $\iota$ be a finite set and $M$ an integer matrix
on $\iota$ with $M_{ij}$ odd for all $i \ne j$. Suppose that $M$ is skew-symmetric, and that $p$ and
$q$ are weightings of $\iota$ by nonnegative reals summing to $1$ with $\sum_j M_{ij} p_j \ge 0$ and
$\sum_j M_{ij} q_j \ge 0$ for every $i$: solutions of the symmetric zero-sum game of the real matrix
$M$. Then $p = q$. The skew symmetry, part of the definition of a solution, makes the diagonal of
$M$ zero.

Source: G. Laffond, J.-F. Laslier and M. Le Breton, *A theorem on symmetric two-player zero-sum
games*, Journal of Economic Theory 72 (1997), 426–431; M. Le Breton, *On the
uniqueness of equilibrium in symmetric two-player zero-sum games with integer payoffs*, Économie
publique 17 (2005/2), 187–195, Sections 2 and 3, for every such matrix. -/
theorem eq_of_odd {M : Matrix ι ι ℤ} (hM : ∀ i j, i ≠ j → Odd (M i j))
    {p q : StdSimplex ℝ ι} (hp : IsSymmetricZeroSumSolution (M.map ((↑) : ℤ → ℝ)) p)
    (hq : IsSymmetricZeroSumSolution (M.map ((↑) : ℤ → ℝ)) q) : p = q := by
  classical
  have hd : ∀ i, M i i = 0 := fun i => by have := int_skew hp.1 i i; omega
  set P := M.map ((↑) : ℤ → ℝ) with hPdef
  have hPe : ∀ w : ι → ℝ, ∀ b, (P *ᵥ w) b = ∑ a, (M b a : ℝ) * w a := fun w b => rfl
  set S := univ.filter fun a => 0 < p.weights a ∨ 0 < q.weights a with hS
  have hpS : ∀ a ∉ S, p.weights a = 0 := fun a ha => by
    simp only [hS, mem_filter, mem_univ, true_and, not_or, not_lt] at ha
    exact le_antisymm ha.1 (p.nonneg a)
  have hqS : ∀ a ∉ S, q.weights a = 0 := fun a ha => by
    simp only [hS, mem_filter, mem_univ, true_and, not_or, not_lt] at ha
    exact le_antisymm ha.2 (q.nonneg a)
  have hmS : ∀ b ∈ S, (P *ᵥ p.weights) b = 0 ∧ (P *ᵥ q.weights) b = 0 := by
    intro b hb
    simp only [hS, mem_filter, mem_univ, true_and] at hb
    rcases hb with hb | hb
    · exact ⟨mulVec_eq_zero_of_pos hp hp hb, mulVec_eq_zero_of_pos hq hp hb⟩
    · exact ⟨mulVec_eq_zero_of_pos hp hq hb, mulVec_eq_zero_of_pos hq hq hb⟩
  have hp1 := p.total_of_fintype
  have hq1 := q.total_of_fintype
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
    (f := fun a => p.weights a) (by rw [hp1]; exact one_ne_zero)
  have hcpos : 0 < p.weights c := lt_of_le_of_ne (p.nonneg c) (Ne.symm hc)
  have hcS : c ∈ S := by simp [hS, hcpos]
  rcases Nat.even_or_odd S.card with heven | hoddS
  · have h0 := eq_zero_of_mulVec hM hd S heven p.weights hpS
      fun b hb => by rw [← hPe]; exact (hmS b hb).1
    exact absurd (congrFun h0 c) hc
  · set w : ι → ℝ := fun a => p.weights c * (p.weights a - q.weights a) -
      (p.weights c - q.weights c) * p.weights a with hwdef
    have hwT : ∀ a ∉ S.erase c, w a = 0 := fun a ha => by
      by_cases hac : a = c
      · rw [hac, hwdef]
        ring
      · have haS : a ∉ S := fun h => ha (mem_erase.2 ⟨hac, h⟩)
        simp only [hwdef, hpS a haS, hqS a haS]
        ring
    have hwM : ∀ b ∈ S.erase c, ∑ a, (M b a : ℝ) * w a = 0 := fun b hb => by
      obtain ⟨hpb, hqb⟩ := hmS b (mem_of_mem_erase hb)
      rw [hPe] at hpb hqb
      have : ∑ a, (M b a : ℝ) * w a = p.weights c * (∑ a, (M b a : ℝ) * p.weights a -
          ∑ a, (M b a : ℝ) * q.weights a) - (p.weights c - q.weights c) *
            ∑ a, (M b a : ℝ) * p.weights a := by
        simp only [hwdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hpb, hqb]
      ring
    have hcard : Even (S.erase c).card := by
      rw [card_erase_of_mem hcS]
      obtain ⟨k, hk⟩ := hoddS
      exact ⟨k, by omega⟩
    have h0 := eq_zero_of_mulVec hM hd (S.erase c) hcard w hwT hwM
    have hsum : ∑ a, w a = 0 := by simp [h0]
    have hsum' : ∑ a, w a = -(p.weights c - q.weights c) := by
      simp only [hwdef, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hq1]
      ring
    have hcq : p.weights c = q.weights c := by linarith
    have hw : p.weights = q.weights := by
      ext a
      have ha := congrFun h0 a
      simp only [hwdef, hcq, sub_self, zero_mul, sub_zero, Pi.zero_apply] at ha
      have hqc : 0 < q.weights c := hcq ▸ hcpos
      rcases mul_eq_zero.1 ha with h | h
      · exact absurd h hqc.ne'
      · linarith
    cases p; cases q
    simp only at hw
    subst hw
    rfl

end Uniqueness

/-- **The preference of a matrix of booleans: $P_T(i, j) = 1$ if $i$ beats $j$, $0$ if $j$ beats
$i$, and $1/2$ for $i = j$.** For a matrix $T$ of booleans on the answers $0, \dots, n - 1$, where
$T(i, j)$ says that $i$ beats $j$, $P_T(i, i) = 1/2$, and for $i \ne j$, $P_T(i, j)$ is $1$ when
$T(i, j)$ holds and $0$ when it does not. For a tournament the values are complementary preference
probabilities, $0$ or $1$ off the diagonal and $1/2$ on it; for an arbitrary matrix of booleans the
formula defines weights.

Source: in substance, the tournament game of G. Laffond, J.-F. Laslier and M. Le Breton, *The
bipartisan set of a tournament game*, Games and Economic Behavior 5 (1993), 182–201,
written as a preference of the preference game of R. Munos et al., *Nash learning from human
feedback*, ICML 2024. -/
noncomputable def tournamentPreference {n : ℕ} (T : Fin n → Fin n → Bool) (i j : Fin n) : ℝ :=
  if i = j then 1 / 2 else if T i j then 1 else 0

variable {n : ℕ}

-- The integer matrix of a tournament, the transpose of its skew-adjacency matrix: entry `(i, j)`
-- is `1` when `j` beats `i` and `-1` when `i` beats `j`.
private def tmat (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  (TournamentInverse.skewAdjacency T)ᵀ

-- The entries of the matrix of a tournament.
private lemma tmat_apply (T : Fin n → Fin n → Bool) (i j : Fin n) :
    tmat T i j = if i = j then 0 else if T j i then 1 else -1 := by
  simp only [tmat, transpose_apply, TournamentInverse.skewAdjacency, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

-- The same matrix with real entries.
private abbrev tmatR (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  (tmat T).map ((↑) : ℤ → ℝ)

-- Off the diagonal the entries are odd.
private lemma tmat_odd (T : Fin n → Fin n → Bool) (i j : Fin n) (h : i ≠ j) :
    Odd (tmat T i j) := by
  simp only [tmat_apply, h, ↓reduceIte]
  split_ifs <;> decide

-- The matrix of a tournament is skew-symmetric.
private lemma tmatR_skew {T : Fin n → Fin n → Bool} (hT : IsTournament T) :
    (tmatR T)ᵀ = -tmatR T := by
  ext i j
  simp only [transpose_apply, map_apply, Matrix.neg_apply, tmat_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' := hT.2 i j h
    simp only [h, Ne.symm h, ↓reduceIte]
    cases hij : T i j <;> cases hji : T j i <;> simp_all

-- The preference of a weighting over an answer, through the matrix of the tournament.
private lemma sum_mul_pref (T : Fin n → Fin n → Bool) (w : Fin n → ℝ) (hw : ∑ j, w j = 1)
    (i : Fin n) :
    ∑ j, w j * tournamentPreference T j i = 1 / 2 + (tmatR T *ᵥ w) i / 2 := by
  have hpt : ∀ j, tournamentPreference T j i = 1 / 2 + (tmat T i j : ℝ) / 2 := fun j => by
    unfold tournamentPreference
    rw [tmat_apply]
    by_cases h : j = i
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]
      split_ifs <;> norm_num
  simp only [hpt, mulVec, dotProduct, map_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, Finset.sum_div]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

-- The weights of a policy as a point of the standard simplex.
private noncomputable def toSimplex (π : PMF (Fin n)) : StdSimplex ℝ (Fin n) :=
  StdSimplex.ofWeights (fun y => (π y).toReal) (fun _ => ENNReal.toReal_nonneg)
    (sum_toReal_eq_one π)

-- The weights of a policy.
private lemma toSimplex_weights (π : PMF (Fin n)) (y : Fin n) :
    (toSimplex π).weights y = (π y).toReal :=
  StdSimplex.ofWeights_weights _ _ _ y

-- The weights of a policy, as a function.
private lemma coe_toSimplex_weights (π : PMF (Fin n)) :
    ⇑(toSimplex π).weights = fun y => (π y).toReal :=
  funext (toSimplex_weights π)

-- A policy is determined by its weights.
private lemma toSimplex_injective : Function.Injective (toSimplex (n := n)) := by
  intro π σ h
  ext y
  have := congrArg (fun z : StdSimplex ℝ (Fin n) => z.weights y) h
  simp only [toSimplex_weights] at this
  exact (ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top y) (σ.apply_ne_top y)).1 this

-- A policy is a von Neumann winner exactly when its weights solve the game of the matrix.
private lemma isVonNeumannWinner_iff {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    (π : PMF (Fin n)) :
    IsVonNeumannWinner (tournamentPreference T) π ↔
      IsSymmetricZeroSumSolution (tmatR T) (toSimplex π) := by
  rw [isVonNeumannWinner_iff_forall_pure]
  unfold IsSymmetricZeroSumSolution
  simp only [tmatR_skew hT, true_and]
  have key : ∀ i, ∑ y', (π y').toReal * tournamentPreference T y' i =
      1 / 2 + (tmatR T *ᵥ (toSimplex π).weights) i / 2 := fun i => by
    rw [coe_toSimplex_weights]
    exact sum_mul_pref T (fun y => (π y).toReal) (sum_toReal_eq_one π) i
  simp only [key]
  constructor
  · intro h i
    have := h i
    change 0 ≤ (tmatR T *ᵥ (toSimplex π).weights) i
    linarith
  · intro h i
    have : 0 ≤ (tmatR T *ᵥ (toSimplex π).weights) i := h i
    linarith

/-- **For $n \ge 1$, every tournament on $n$ answers has exactly one von Neumann winner.** Let
$n \ge 1$ and let $T$ be a tournament on the answers $0, \dots, n - 1$: no answer beats itself and
of two distinct answers exactly one beats the other. Then exactly one policy $\pi$, a probability
mass function on the answers, satisfies $\sum_i \pi(i) P_T(i, j) \ge 1/2$ for every answer $j$, with
$P_T$ the preference of the tournament.

Source: in substance, G. Laffond, J.-F. Laslier and M. Le Breton, *The bipartisan set of a
tournament game*, Games and Economic Behavior 5 (1993), 182–201, for the uniqueness
of the optimal strategy of a tournament game; the existence is that of every preference game. -/
theorem existsUnique_isVonNeumannWinner [NeZero n] {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) : ∃! π : PMF (Fin n), IsVonNeumannWinner (tournamentPreference T) π := by
  have hP : ∀ y y', tournamentPreference T y y' + tournamentPreference T y' y = 1 := by
    intro y y'
    unfold tournamentPreference
    by_cases h : y = y'
    · subst h; norm_num
    · have h' := hT.2 y y' h
      simp only [h, Ne.symm h, ↓reduceIte]
      cases hij : T y y' <;> cases hji : T y' y <;> simp_all
  obtain ⟨π, hπ⟩ := exists_isVonNeumannWinner hP
  refine ⟨π, hπ, fun σ hσ => toSimplex_injective ?_⟩
  exact eq_of_odd (tmat_odd T) ((isVonNeumannWinner_iff hT σ).1 hσ)
    ((isVonNeumannWinner_iff hT π).1 hπ)

/-- **The von Neumann winner of a tournament charges an odd number of answers and is preferred with
probability above 1/2 to every answer that it does not charge.** Let $T$ be a tournament on the
answers $0, \dots, n - 1$ and $\pi$ a von Neumann winner of its preference $P_T$. Then:

1. the number of answers $i$ with $\pi(i) \ne 0$ is odd;
2.  for every answer $j$ with $\pi(j) = 0$, $\sum_i \pi(i) P_T(i, j) > 1/2$.

Source: in substance, G. Laffond, J.-F. Laslier and M. Le Breton, *The bipartisan set of a
tournament game*, Games and Economic Behavior 5 (1993), 182–201; a case of F.
Brandl, *The distribution of optimal strategies in symmetric zero-sum games*, Games and Economic
Behavior 104 (2017), 674–680 (arXiv:1611.06845v3), Lemmas 1 and 2, for the unique solution of a
symmetric zero-sum game. -/
theorem odd_card_support {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    {π : PMF (Fin n)} (hπ : IsVonNeumannWinner (tournamentPreference T) π) :
    Odd #{i | π i ≠ 0} ∧ ∀ j, π j = 0 → 1 / 2 < ∑ i, (π i).toReal * tournamentPreference T i j := by
  have hz := (isVonNeumannWinner_iff hT π).1 hπ
  have hu : ∀ q, IsSymmetricZeroSumSolution (tmatR T) q → q = toSimplex π :=
    fun q hq => eq_of_odd (tmat_odd T) hq hz
  refine ⟨?_, fun j hj => ?_⟩
  · have h := hz.odd_support_of_unique hu
    convert h using 2
    ext i
    simp only [mem_filter, mem_univ, true_and, Finsupp.mem_support_iff, toSimplex_weights, ne_eq,
      ENNReal.toReal_eq_zero_iff, π.apply_ne_top i, or_false]
  · have h := hz.strict_off_support_of_unique hu (i := j) (by simp [toSimplex_weights, hj])
    have := sum_mul_pref T (fun y => (π y).toReal) (sum_toReal_eq_one π) j
    rw [this]
    have e : (tmatR T *ᵥ (toSimplex π).weights) j = (tmatR T *ᵥ fun y => (π y).toReal) j := rfl
    rw [e] at h
    linarith


/-! ### Winners as weight vectors -/

-- A weighting of the answers that solves the game of the tournament.
private def IsWin (T : Fin n → Fin n → Bool) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i, 0 ≤ (tmatR T *ᵥ w) i

-- A winning weighting solves the game of the matrix.
private lemma isSolution_mk {T : Fin n → Fin n → Bool} (hT : IsTournament T) {w : Fin n → ℝ}
    (hw : IsWin T w) : IsSymmetricZeroSumSolution (tmatR T) (StdSimplex.ofWeights w hw.1 hw.2.1) :=
  ⟨tmatR_skew hT, fun i => by
    rw [show ⇑(StdSimplex.ofWeights w hw.1 hw.2.1).weights = w from
      funext (StdSimplex.ofWeights_weights w hw.1 hw.2.1)]
    exact hw.2.2 i⟩

-- The winning weighting of a tournament is unique.
private lemma IsWin.eq {T : Fin n → Fin n → Bool} (hT : IsTournament T) {w w' : Fin n → ℝ}
    (hw : IsWin T w) (hw' : IsWin T w') : w = w' := by
  have := eq_of_odd (tmat_odd T) (isSolution_mk hT hw) (isSolution_mk hT hw')
  have h := congrArg (fun z : StdSimplex ℝ (Fin n) => (⇑z.weights : Fin n → ℝ)) this
  simpa only [show ∀ v (h0 : ∀ i, 0 ≤ v i) (h1 : ∑ i, v i = 1),
    ⇑(StdSimplex.ofWeights v h0 h1).weights = v from
      fun v h0 h1 => funext (StdSimplex.ofWeights_weights v h0 h1)] using h

-- An answer outside the support of the winning weighting is beaten strictly.
private lemma IsWin.pos_of_eq_zero {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    {w : Fin n → ℝ} (hw : IsWin T w) {j : Fin n} (hj : w j = 0) : 0 < (tmatR T *ᵥ w) j := by
  have h := (isSolution_mk hT hw).strict_off_support_of_unique
    (fun q hq => eq_of_odd (tmat_odd T) hq (isSolution_mk hT hw)) (i := j)
    (by rw [StdSimplex.ofWeights_weights]; exact hj)
  rwa [show ⇑(StdSimplex.ofWeights w hw.1 hw.2.1).weights = w from
    funext (StdSimplex.ofWeights_weights w hw.1 hw.2.1)] at h

-- The policy with given winning weights.
private noncomputable def toPMF (w : Fin n → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    PMF (Fin n) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (w y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y, h1, ENNReal.ofReal_one])

-- The weights of `toPMF w`.
private lemma toReal_toPMF (w : Fin n → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (y : Fin n) :
    (toPMF w h0 h1 y).toReal = w y := by
  simp only [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 y)]

open scoped Classical in
-- Supports of von Neumann winners are supports of winning weightings.
private lemma exists_pmf_iff {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    (S : Finset (Fin n)) :
    (∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧ ({i | π i ≠ 0} : Finset (Fin n)) = S) ↔
      ∃ w, IsWin T w ∧ ({i | w i ≠ 0} : Finset (Fin n)) = S := by
  constructor
  · rintro ⟨π, hπ, hS⟩
    have hz := (isVonNeumannWinner_iff hT π).1 hπ
    refine ⟨fun y => (π y).toReal, ⟨fun i => ENNReal.toReal_nonneg, sum_toReal_eq_one π,
      fun i => by rw [← coe_toSimplex_weights]; exact hz.2 i⟩, ?_⟩
    rw [← hS]
    ext i
    simp [ENNReal.toReal_eq_zero_iff, π.apply_ne_top i]
  · rintro ⟨w, hw, hS⟩
    refine ⟨toPMF w hw.1 hw.2.1, (isVonNeumannWinner_iff hT _).2 ⟨tmatR_skew hT, fun i => ?_⟩, ?_⟩
    · have e : ⇑(toSimplex (toPMF w hw.1 hw.2.1)).weights = w := by
        ext y; rw [coe_toSimplex_weights]; exact toReal_toPMF w hw.1 hw.2.1 y
      change 0 ≤ (tmatR T *ᵥ ⇑(toSimplex (toPMF w hw.1 hw.2.1)).weights) i
      rw [e]; exact hw.2.2 i
    · rw [← hS]
      ext i
      have h := toReal_toPMF w hw.1 hw.2.1 i
      simp only [mem_filter, mem_univ, true_and, ne_eq]
      constructor
      · intro h0 hw0; apply h0
        simp only [toPMF, PMF.ofFintype_apply, hw0, ENNReal.ofReal_zero]
      · intro h0 hp; apply h0; rw [← h, hp, ENNReal.toReal_zero]


/-! ### Adding an answer -/

-- The tournament on `n + 1` answers with `T` on the first `n` and the new answer beaten by `i`
-- exactly when `e i`.
private def extT (T : Fin n → Fin n → Bool) (e : Fin n → Bool) : Fin (n + 1) → Fin (n + 1) → Bool :=
  Fin.lastCases (Fin.lastCases false fun j => !e j) fun i => Fin.lastCases (e i) fun j => T i j

-- The restriction to the first `n` answers.
private def resT (T : Fin (n + 1) → Fin (n + 1) → Bool) : Fin n → Fin n → Bool :=
  fun i j => T i.castSucc j.castSucc

-- The results of the first `n` answers against the last.
private def edges (T : Fin (n + 1) → Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => T i.castSucc (Fin.last n)

-- The entries of `extT T e`, by kind.
@[simp] private lemma extT_cc (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (i j : Fin n) :
    extT T e i.castSucc j.castSucc = T i j := by simp [extT]
@[simp] private lemma extT_cl (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (i : Fin n) :
    extT T e i.castSucc (Fin.last n) = e i := by simp [extT]
@[simp] private lemma extT_lc (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (j : Fin n) :
    extT T e (Fin.last n) j.castSucc = !e j := by simp [extT]
@[simp] private lemma extT_ll (T : Fin n → Fin n → Bool) (e : Fin n → Bool) :
    extT T e (Fin.last n) (Fin.last n) = false := by simp [extT]

-- Adding an answer to a tournament gives a tournament.
private lemma isTournament_extT {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    (e : Fin n → Bool) : IsTournament (extT T e) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hT.1 i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simp
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [extT_cc]
        exact hT.2 i j fun h => hij (by rw [h])

-- The restriction of a tournament is a tournament.
private lemma isTournament_resT {T : Fin (n + 1) → Fin (n + 1) → Bool} (hT : IsTournament T) :
    IsTournament (resT T) :=
  ⟨fun _ => hT.1 _, fun _ _ hij => hT.2 _ _ fun h => hij (Fin.castSucc_injective n h)⟩

-- A tournament on `n + 1` answers is its restriction with its last answer added.
private lemma extT_resT {T : Fin (n + 1) → Fin (n + 1) → Bool} (hT : IsTournament T) :
    extT (resT T) (edges T) = T := by
  funext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [hT.1]
    | cast j =>
      have h := hT.2 j.castSucc (Fin.last n) (Fin.castSucc_ne_last j)
      simp only [extT_lc, edges]
      cases h1 : T j.castSucc (Fin.last n) <;> cases h2 : T (Fin.last n) j.castSucc <;> simp_all
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [edges]
    | cast j => simp [resT]

open scoped Classical in
-- Counting the tournaments on `n + 1` answers through their restriction and their last answer.
private lemma card_tournament_succ (Q : (Fin (n + 1) → Fin (n + 1) → Bool) → Prop) :
    #{T : Fin (n + 1) → Fin (n + 1) → Bool | IsTournament T ∧ Q T} =
      ∑ T ∈ ({T : Fin n → Fin n → Bool | IsTournament T} : Finset _),
        #{e : Fin n → Bool | Q (extT T e)} := by
  rw [card_eq_sum_card_fiberwise (f := resT)
    (t := ({T : Fin n → Fin n → Bool | IsTournament T} : Finset _))]
  · refine Finset.sum_congr rfl fun T hT => ?_
    simp only [mem_filter, mem_univ, true_and] at hT
    symm
    refine card_nbij' (extT T) edges ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at he ⊢
      refine ⟨⟨isTournament_extT hT e, he⟩, ?_⟩
      funext _ _; simp [resT]
    · intro T' hT'
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hT' ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hT'
      rw [← h3, extT_resT h1]; exact h2
    · intro e _
      funext i; simp [edges]
    · intro T' hT'
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hT'
      obtain ⟨⟨h1, -⟩, h3⟩ := hT'
      rw [← h3, extT_resT h1]
  · intro T' hT'
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hT' ⊢
    exact isTournament_resT hT'.1

-- There are `2 ^ C(n, 2)` tournaments on `n` answers: for an even number of answers this is part of
-- `TournamentMean.mean_seidel_det`, and `n + 1` answers have `2 ^ n` times as many tournaments.
open scoped Classical in
private lemma card_tournament (n : ℕ) :
    #{T : Fin n → Fin n → Bool | IsTournament T} = 2 ^ n.choose 2 := by
  have heven : ∀ m : ℕ, Even m →
      #{T : Fin m → Fin m → Bool | IsTournament T} = 2 ^ m.choose 2 := by
    intro m hm
    have h := (TournamentMean.mean_seidel_det hm).1
    rw [← h, Fintype.card_subtype]
  rcases Nat.even_or_odd n with hn | hn
  · exact heven n hn
  · have h := card_tournament_succ (n := n) (fun _ => True)
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    simp only [and_true, sum_const, smul_eq_mul, heven (n + 1) hn.add_one, hc, pow_add] at h
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) (h.trans (by simp))).symm


/-! ### Winners after adding an answer -/

-- A weighting extended by zero on the new answer.
private def extW (w : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.lastCases 0 w

-- The margin of a weighting over the new answer: its weight on the answers that beat it minus its
-- weight on the others.
private def margin (w : Fin n → ℝ) (e : Fin n → Bool) : ℝ := ∑ j, (if e j then 1 else -1) * w j

-- The matrix after adding an answer, on the first `n` answers.
private lemma tmat_extT_cc (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (i j : Fin n) :
    tmat (extT T e) i.castSucc j.castSucc = tmat T i j := by
  simp [tmat_apply, Fin.castSucc_inj]

-- The matrix after adding an answer, on the row of the new answer.
private lemma tmat_extT_lc (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (j : Fin n) :
    tmat (extT T e) (Fin.last n) j.castSucc = if e j then 1 else -1 := by
  simp [tmat_apply, (Fin.castSucc_ne_last j).symm]

-- The payoffs of the extended weighting on the first `n` answers.
private lemma mulVec_extW_cast (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (w : Fin n → ℝ)
    (i : Fin n) : (tmatR (extT T e) *ᵥ extW w) i.castSucc = (tmatR T *ᵥ w) i := by
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, extW, Fin.lastCases_last,
    Fin.lastCases_castSucc, mul_zero, add_zero, map_apply, tmat_extT_cc]

-- The payoff of the extended weighting on the new answer is the margin.
private lemma mulVec_extW_last (T : Fin n → Fin n → Bool) (e : Fin n → Bool) (w : Fin n → ℝ) :
    (tmatR (extT T e) *ᵥ extW w) (Fin.last n) = margin w e := by
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, extW, Fin.lastCases_last,
    Fin.lastCases_castSucc, mul_zero, add_zero, map_apply, tmat_extT_lc, margin]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

-- A winning weighting with nonnegative margin stays winning after adding the answer.
private lemma IsWin.extend {T : Fin n → Fin n → Bool} {w : Fin n → ℝ} (hw : IsWin T w)
    {e : Fin n → Bool} (hm : 0 ≤ margin w e) : IsWin (extT T e) (extW w) := by
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => simp [extW]
    | cast i => simpa [extW] using hw.1 i
  · simp only [Fin.sum_univ_castSucc, extW, Fin.lastCases_last, Fin.lastCases_castSucc,
      add_zero, hw.2.1]
  · induction i using Fin.lastCases with
    | last => rw [mulVec_extW_last]; exact hm
    | cast i => rw [mulVec_extW_cast]; exact hw.2.2 i

-- A weighting with no weight on the last answer is the extension of its restriction.
private lemma extW_res (w' : Fin (n + 1) → ℝ) (h0 : w' (Fin.last n) = 0) :
    extW (fun i => w' i.castSucc) = w' := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [extW, h0]
  | cast i => simp [extW]

-- A winning weighting with no weight on the last answer restricts to a winning one.
private lemma IsWin.res {T : Fin n → Fin n → Bool} {e : Fin n → Bool} {w' : Fin (n + 1) → ℝ}
    (hw : IsWin (extT T e) w') (h0 : w' (Fin.last n) = 0) : IsWin T (fun i => w' i.castSucc) := by
  refine ⟨fun i => hw.1 _, ?_, fun i => ?_⟩
  · have := hw.2.1
    rwa [Fin.sum_univ_castSucc, h0, add_zero] at this
  · have := hw.2.2 i.castSucc
    rwa [← extW_res w' h0, mulVec_extW_cast] at this

-- The winning weighting never ties with a new answer.
private lemma margin_ne_zero {T : Fin n → Fin n → Bool} (hT : IsTournament T) {w : Fin n → ℝ}
    (hw : IsWin T w) (e : Fin n → Bool) : margin w e ≠ 0 := by
  intro h
  have hw' := hw.extend (e := e) h.ge
  have := hw'.pos_of_eq_zero (isTournament_extT hT e) (j := Fin.last n) (by simp [extW])
  rw [mulVec_extW_last, h] at this
  exact lt_irrefl _ this

-- Reversing all results against the new answer reverses the margin.
private lemma margin_not (w : Fin n → ℝ) (e : Fin n → Bool) :
    margin w (fun j => !e j) = -margin w e := by
  simp only [margin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : e j = true <;> simp [h]

open scoped Classical in
-- Half of the results against a new answer let the winning weighting beat it.
private lemma card_margin_pos (hn : 1 ≤ n) (w : Fin n → ℝ) (hne : ∀ e, margin w e ≠ 0) :
    #{e : Fin n → Bool | 0 < margin w e} = 2 ^ (n - 1) := by
  have h1 : #{e : Fin n → Bool | 0 < margin w e} = #{e : Fin n → Bool | margin w e < 0} := by
    refine card_nbij' (fun e j => !e j) (fun e j => !e j) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at he ⊢
      rw [margin_not]; linarith
    · intro e he
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at he ⊢
      rw [margin_not]; linarith
    · intro e _; funext j; simp
    · intro e _; funext j; simp
  have h2 : #{e : Fin n → Bool | 0 < margin w e} + #{e : Fin n → Bool | margin w e < 0} =
      2 ^ n := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ h h' => lt_asymm h h')]
    have : (({e : Fin n → Bool | 0 < margin w e} : Finset _) ∪
        ({e : Fin n → Bool | margin w e < 0} : Finset _)) = univ := by
      ext e
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      rcases lt_trichotomy (margin w e) 0 with h | h | h
      · exact Or.inr h
      · exact absurd h (hne e)
      · exact Or.inl h
    rw [this, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

open scoped Classical in
-- The supports after adding an answer that the winning weighting does not use.
private lemma win_extT_iff {T : Fin n → Fin n → Bool} (hT : IsTournament T) {w : Fin n → ℝ}
    (hw : IsWin T w) (e : Fin n → Bool) (S : Finset (Fin n)) :
    (∃ w', IsWin (extT T e) w' ∧ ({i | w' i ≠ 0} : Finset (Fin (n + 1))) = S.map Fin.castSuccEmb) ↔
      ({i | w i ≠ 0} : Finset (Fin n)) = S ∧ 0 < margin w e := by
  constructor
  · rintro ⟨w', hw', hS'⟩
    have h0 : w' (Fin.last n) = 0 := by
      by_contra h
      have : Fin.last n ∈ ({i | w' i ≠ 0} : Finset _) := by simp [h]
      rw [hS'] at this
      obtain ⟨i, -, hi⟩ := mem_map.1 this
      exact Fin.castSucc_ne_last i hi
    have hv := hw'.res h0
    have hvw : (fun i => w' i.castSucc) = w := hv.eq hT hw
    refine ⟨?_, ?_⟩
    · ext i
      have := congrArg (fun s => i.castSucc ∈ s) hS'
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.coe_castSuccEmb,
        Fin.castSucc_inj, exists_eq_right] at this
      rw [← hvw]
      simpa using this
    · have := hw'.pos_of_eq_zero (isTournament_extT hT e) h0
      rwa [← extW_res w' h0, hvw, mulVec_extW_last] at this
  · rintro ⟨hS, hm⟩
    refine ⟨extW w, hw.extend hm.le, ?_⟩
    rw [← hS]
    ext x
    induction x using Fin.lastCases with
    | last =>
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.coe_castSuccEmb]
      simp [extW, Fin.castSucc_ne_last]
    | cast i =>
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.coe_castSuccEmb,
        Fin.castSucc_inj, exists_eq_right]
      simp [extW]


/-! ### Counting the tournaments by the support of their winner -/

open scoped Classical in
-- The number of tournaments whose winning weighting has support `S`.
private noncomputable def cnt (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  #{T : Fin n → Fin n → Bool | IsTournament T ∧
    ∃ w, IsWin T w ∧ ({i | w i ≠ 0} : Finset (Fin n)) = S}

-- For `n ≥ 1` every tournament has a winning weighting.
private lemma exists_isWin (hn : 1 ≤ n) {T : Fin n → Fin n → Bool} (hT : IsTournament T) :
    ∃ w, IsWin T w := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨π, hπ, -⟩ := existsUnique_isVonNeumannWinner hT
  have hz := (isVonNeumannWinner_iff hT π).1 hπ
  exact ⟨fun y => (π y).toReal, fun i => ENNReal.toReal_nonneg, sum_toReal_eq_one π,
    fun i => by rw [← coe_toSimplex_weights]; exact hz.2 i⟩

-- Adding an answer outside the support multiplies the count by `2 ^ (n - 1)`.
open scoped Classical in
private lemma cnt_succ (hn : 1 ≤ n) (S : Finset (Fin n)) :
    cnt (n + 1) (S.map Fin.castSuccEmb) = cnt n S * 2 ^ (n - 1) := by
  unfold cnt
  rw [card_tournament_succ]
  have hfib : ∀ T ∈ ({T : Fin n → Fin n → Bool | IsTournament T} : Finset _),
      #{e : Fin n → Bool | ∃ w', IsWin (extT T e) w' ∧
        ({i | w' i ≠ 0} : Finset (Fin (n + 1))) = S.map Fin.castSuccEmb} =
      if ∃ w, IsWin T w ∧ ({i | w i ≠ 0} : Finset (Fin n)) = S then 2 ^ (n - 1) else 0 := by
    intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    obtain ⟨w, hw⟩ := exists_isWin hn hT
    simp_rw [win_extT_iff hT hw]
    by_cases hS : ({i | w i ≠ 0} : Finset (Fin n)) = S
    · rw [ite_eq_left ⟨w, hw, hS⟩]
      simp only [hS, true_and]
      exact card_margin_pos hn w (margin_ne_zero hT hw)
    · rw [ite_eq_right]
      · simp [hS]
      · rintro ⟨w', hw', hS'⟩
        exact hS (by rw [hw.eq hT hw', hS'])
  rw [sum_congr rfl hfib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul,
    filter_filter]

-- Relabeling the answers.
private def permT (σ : Equiv.Perm (Fin n)) (T : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => T (σ.symm i) (σ.symm j)

-- Relabeling a tournament gives a tournament.
private lemma isTournament_permT (σ : Equiv.Perm (Fin n)) {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) : IsTournament (permT σ T) :=
  ⟨fun _ => hT.1 _, fun _ _ hij => hT.2 _ _ fun h => hij (σ.symm.injective h)⟩

-- The matrix of a relabeled tournament.
private lemma tmat_permT (σ : Equiv.Perm (Fin n)) (T : Fin n → Fin n → Bool) (i j : Fin n) :
    tmat (permT σ T) i j = tmat T (σ.symm i) (σ.symm j) := by
  simp only [tmat_apply]
  unfold permT
  by_cases h : i = j <;> simp [h]

-- Relabeling moves the winning weighting along.
private lemma IsWin.relabel {T : Fin n → Fin n → Bool} {w : Fin n → ℝ} (hw : IsWin T w)
    (σ : Equiv.Perm (Fin n)) : IsWin (permT σ T) (fun i => w (σ.symm i)) := by
  refine ⟨fun i => hw.1 _, ?_, fun i => ?_⟩
  · rw [Equiv.sum_comp σ.symm w]; exact hw.2.1
  · have := hw.2.2 (σ.symm i)
    simp only [mulVec, dotProduct, map_apply, tmat_permT] at this ⊢
    rwa [Equiv.sum_comp σ.symm (fun k => (tmat T (σ.symm i) k : ℝ) * w k)]

-- Relabeling moves the support along.
private lemma supp_permT (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
    ({i | w (σ.symm i) ≠ 0} : Finset (Fin n)) =
      ({i | w i ≠ 0} : Finset (Fin n)).map σ.toEmbedding := by
  ext x; simp [mem_map_equiv]

-- Relabeling does not decrease the count.
private lemma cnt_le_perm (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    cnt n S ≤ cnt n (S.map σ.toEmbedding) := by
  unfold cnt
  refine card_le_card_of_injOn (permT σ) ?_ ?_
  · intro T hT
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hT ⊢
    obtain ⟨hT, w, hw, hS⟩ := hT
    exact ⟨isTournament_permT σ hT, _, hw.relabel σ, by rw [supp_permT, hS]⟩
  · intro T _ T' _ h
    funext i j
    have := congrFun (congrFun h (σ i)) (σ j)
    simpa [permT] using this

-- The count does not change under relabeling.
private lemma cnt_perm (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    cnt n (S.map σ.toEmbedding) = cnt n S := by
  refine le_antisymm ?_ (cnt_le_perm σ S)
  have := cnt_le_perm σ.symm (S.map σ.toEmbedding)
  have e : (S.map σ.toEmbedding).map σ.symm.toEmbedding = S := by ext x; simp
  rwa [e] at this

open scoped Classical in
-- The support of the winning weighting.
private noncomputable def winSupp (T : Fin n → Fin n → Bool) : Finset (Fin n) :=
  if h : ∃ w, IsWin T w then ({i | h.choose i ≠ 0} : Finset (Fin n)) else ∅

-- For a tournament, the support of a winning weighting is `winSupp`.
open scoped Classical in
private lemma win_iff_winSupp (hn : 1 ≤ n) {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    (S : Finset (Fin n)) :
    (∃ w, IsWin T w ∧ ({i | w i ≠ 0} : Finset (Fin n)) = S) ↔ winSupp T = S := by
  have h : ∃ w, IsWin T w := exists_isWin hn hT
  unfold winSupp
  rw [dite_eq_left h]
  constructor
  · rintro ⟨w, hw, hS⟩
    rw [← hS, h.choose_spec.eq hT hw]
  · intro hS
    exact ⟨_, h.choose_spec, hS⟩

-- Each tournament has exactly one support.
open scoped Classical in
private lemma sum_cnt (hn : 1 ≤ n) : ∑ S, cnt n S = 2 ^ n.choose 2 := by
  rw [← card_tournament n, card_eq_sum_card_fiberwise (f := winSupp) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun S _ => ?_
  unfold cnt
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hT, h⟩; exact ⟨hT, (win_iff_winSupp hn hT S).1 h⟩
  · rintro ⟨hT, h⟩; exact ⟨hT, (win_iff_winSupp hn hT S).2 h⟩

open scoped Classical in
-- Half of the sets of answers have odd size.
private lemma card_odd (m : ℕ) (hm : 1 ≤ m) :
    #{S : Finset (Fin m) | Odd S.card} = 2 ^ (m - 1) := by
  have h0 := Finset.sum_powerset_neg_one_pow_card_of_nonempty
    (x := (univ : Finset (Fin m))) (univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩)
  rw [powerset_univ] at h0
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset (Fin m) => Odd S.card)] at h0
  rw [sum_congr rfl (fun S hS => Odd.neg_one_pow (mem_filter.1 hS).2),
    sum_congr rfl (fun S hS => Even.neg_one_pow (Nat.not_odd_iff_even.1 (mem_filter.1 hS).2)),
    sum_const, sum_const] at h0
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin m))))
    (fun S => Odd S.card)
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have h3 : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  simp only [nsmul_eq_mul, mul_neg, mul_one] at h0
  have : (#{S : Finset (Fin m) | Odd S.card} : ℤ) = #{S : Finset (Fin m) | ¬Odd S.card} := by
    linarith
  have : #{S : Finset (Fin m) | Odd S.card} = #{S : Finset (Fin m) | ¬Odd S.card} := by
    exact_mod_cast this
  omega

-- Pascal's rule for pairs.
private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

-- For `n ≥ 1`, `n - 1 ≤ C(n, 2)`.
private lemma le_choose_two (n : ℕ) (hn : 1 ≤ n) : n - 1 ≤ n.choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

-- The count for every set of answers, by induction on the number of answers.
open scoped Classical in
private lemma cnt_eq (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) :
    cnt n S = if Odd S.card then 2 ^ (n.choose 2 - (n - 1)) else 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hsupp : ∀ T : Fin 1 → Fin 1 → Bool, ∀ w, IsWin T w →
        ({i | w i ≠ 0} : Finset (Fin 1)) = univ := by
      intro T w hw
      have h1 := hw.2.1
      rw [Fin.sum_univ_one] at h1
      ext i
      simp [Fin.fin_one_eq_zero i, h1]
    by_cases hS : S = univ
    · subst hS
      have h := sum_cnt (n := 1) le_rfl
      rw [Fintype.sum_eq_single univ] at h
      · rw [h]; simp
      · intro S hS
        unfold cnt
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro T - ⟨hT, w, hw, hS'⟩
        exact hS (by rw [← hS', hsupp T w hw])
    · have hS0 : S = ∅ := by
        rcases Finset.eq_empty_or_nonempty S with h | ⟨i, hi⟩
        · exact h
        · exact absurd (eq_univ_of_forall fun j => by rwa [Fin.fin_one_eq_zero j,
            ← Fin.fin_one_eq_zero i]) hS
      subst hS0
      simp only [card_empty, Nat.not_odd_zero, ↓reduceIte]
      unfold cnt
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro T - ⟨hT, w, hw, hS'⟩
      exact hS (by rw [← hS', hsupp T w hw])
  | succ n hn ih =>
    have proper : ∀ S : Finset (Fin (n + 1)), S ≠ univ →
        cnt (n + 1) S = if Odd S.card then 2 ^ n.choose 2 else 0 := by
      intro S hS
      obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
        by_contra h
        exact hS (eq_univ_of_forall fun v => not_not.1 fun hv => h ⟨v, hv⟩)
      set σ := Equiv.swap v (Fin.last n) with hσ
      set S₁ := S.map σ.toEmbedding with hS₁
      have hlast : Fin.last n ∉ S₁ := by
        rw [hS₁, mem_map_equiv, hσ, Equiv.symm_swap, Equiv.swap_apply_right]
        exact hv
      set S' : Finset (Fin n) := {i | i.castSucc ∈ S₁} with hS'def
      have hS' : S'.map Fin.castSuccEmb = S₁ := by
        ext x
        induction x using Fin.lastCases with
        | last =>
          simp only [mem_map, Fin.coe_castSuccEmb, hlast, iff_false, not_exists, not_and]
          intro i _ h
          exact Fin.castSucc_ne_last i h
        | cast i => simp [hS'def]
      have hcard : S'.card = S.card := by
        rw [← card_map Fin.castSuccEmb, hS', hS₁, card_map]
      rw [← cnt_perm σ S, ← hS₁, ← hS', cnt_succ hn, ih S', hcard]
      split_ifs
      · rw [← pow_add]
        congr 1
        have := le_choose_two n hn
        omega
      · simp
    by_cases hS : S = univ
    · subst hS
      have htot := sum_cnt (n := n + 1) (by omega)
      rw [← Finset.add_sum_erase univ _ (mem_univ univ),
        sum_congr rfl fun S hS => proper S (ne_of_mem_erase hS), sum_ite, sum_const_zero,
        add_zero, sum_const, smul_eq_mul, filter_erase] at htot
      have hodd := card_odd (n + 1) (by omega)
      simp only [add_tsub_cancel_right] at hodd
      rw [choose_two_succ, pow_add] at htot
      have hc : (n + 1).choose 2 - (n + 1 - 1) = n.choose 2 := by rw [choose_two_succ]; omega
      rw [card_univ, Fintype.card_fin, hc]
      by_cases ho : Odd (n + 1)
      · have hmem : univ ∈ ({S : Finset (Fin (n + 1)) | Odd S.card} : Finset _) := by
          simp [ho]
        rw [card_erase_of_mem hmem, hodd] at htot
        rw [ite_eq_left ho]
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have : (2 ^ n - 1) * 2 ^ n.choose 2 + 2 ^ n.choose 2 = 2 ^ n.choose 2 * 2 ^ n := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1, mul_comm]
        omega
      · have hmem : univ ∉ ({S : Finset (Fin (n + 1)) | Odd S.card} : Finset _) := by
          simp [ho]
        rw [erase_eq_of_notMem hmem, hodd] at htot
        rw [ite_eq_right ho]
        have := Nat.mul_comm (2 ^ n) (2 ^ n.choose 2)
        omega
    · rw [proper S hS]
      have hc : (n + 1).choose 2 - (n + 1 - 1) = n.choose 2 := by rw [choose_two_succ]; omega
      rw [hc]


/-! ### The statements on policies -/

open scoped Classical in
/-- **For $n \ge 1$, each set of answers of odd size is the support of the von Neumann winner for
exactly $2^{\binom n2 - (n-1)}$ tournaments on $n$ answers, and no set of even size is.** Let
$n \ge 1$ and let $S$ be a set of answers among $0, \dots, n - 1$. The number of tournaments $T$ on
these answers, as matrices of booleans, for which a von Neumann winner of $P_T$ charges exactly the
answers of $S$ is $2^{\binom n2 - (n-1)}$ if $S$ has an odd number of elements and $0$ otherwise.
Since $\binom n2 \ge n - 1$ for $n \ge 1$, the exponent involves no truncated subtraction.

Source: the equal probabilities of the odd supports are the tournament case of F. Brandl, *The
distribution of optimal strategies in symmetric zero-sum games*, Games and Economic Behavior 104
(2017), 674–680. They are written here as counts of labelled Boolean tournaments. The law of the
size of the support is, in substance, that of D. C. Fisher and R. B. Reeves, *Optimal strategies for
random tournament games*, Linear Algebra and its Applications 217 (1995), 83–85. -/
theorem card_support_eq (hn : 1 ≤ n) (S : Finset (Fin n)) :
    #{T : Fin n → Fin n → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧
          ({i | π i ≠ 0} : Finset (Fin n)) = S} =
      if Odd S.card then 2 ^ (n.choose 2 - (n - 1)) else 0 := by
  rw [← cnt_eq n hn S]
  unfold cnt
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hT, h⟩; exact ⟨hT, (exists_pmf_iff hT S).1 h⟩
  · rintro ⟨hT, h⟩; exact ⟨hT, (exists_pmf_iff hT S).2 h⟩

-- The count for every size of support, as the sum over the sets of that size.
open scoped Classical in
private lemma card_card_support_eq (hn : 1 ≤ n) (k : ℕ) :
    #{T : Fin n → Fin n → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧ #{i | π i ≠ 0} = k} =
      if Odd k then n.choose k * 2 ^ (n.choose 2 - (n - 1)) else 0 := by
  have hiff : ∀ T : Fin n → Fin n → Bool, IsTournament T →
      ((∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧ #{i | π i ≠ 0} = k) ↔
        (winSupp T).card = k) := by
    intro T hT
    constructor
    · rintro ⟨π, hπ, hk⟩
      have h := (exists_pmf_iff hT _).1 ⟨π, hπ, rfl⟩
      rw [win_iff_winSupp hn hT] at h
      rw [h, hk]
    · intro hk
      obtain ⟨π, hπ, hS⟩ := (exists_pmf_iff hT (winSupp T)).2
        ((win_iff_winSupp hn hT _).2 rfl)
      exact ⟨π, hπ, by rw [hS, hk]⟩
  rw [card_eq_sum_card_fiberwise (f := winSupp) (t := powersetCard k univ)]
  · have hfib : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
        #{T ∈ ({T : Fin n → Fin n → Bool | IsTournament T ∧
          ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧ #{i | π i ≠ 0} = k} : Finset _) |
            winSupp T = S} = if Odd k then 2 ^ (n.choose 2 - (n - 1)) else 0 := by
      intro S hS
      rw [mem_powersetCard] at hS
      rw [show (if Odd k then 2 ^ (n.choose 2 - (n - 1)) else 0) = cnt n S by
        rw [cnt_eq n hn S, hS.2]]
      unfold cnt
      congr 1
      ext T
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hT, -⟩, h⟩; exact ⟨hT, (win_iff_winSupp hn hT S).2 h⟩
      · rintro ⟨hT, h⟩
        have h' := (win_iff_winSupp hn hT S).1 h
        exact ⟨⟨hT, (hiff T hT).2 (by rw [h', hS.2])⟩, h'⟩
    rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
    split_ifs <;> simp
  · intro T hT
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, mem_powersetCard] at hT ⊢
    exact ⟨subset_univ _, (hiff T hT.1).1 hT.2⟩

-- Half of the binomial coefficients, by weight, have even index.
private lemma sum_choose_even (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range (m + 1), (if Even j then m.choose j else 0) = 2 ^ (m - 1) := by
  have h0 := Int.alternating_sum_range_choose_of_ne (n := m) (by omega)
  have h1 := Nat.sum_range_choose m
  have hsplit : ∀ j, ((-1 : ℤ) ^ j * m.choose j) =
      2 * ((if Even j then m.choose j else 0 : ℕ) : ℤ) - m.choose j := by
    intro j
    rcases Nat.even_or_odd j with h | h
    · rw [h.neg_one_pow, ite_eq_left h]; ring
    · rw [h.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.2 h)]; push_cast; ring
  simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  have h3 : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have h1' : (∑ j ∈ range (m + 1), (m.choose j : ℤ)) = 2 ^ m := by exact_mod_cast h1
  rw [h1'] at h0
  have : ((∑ j ∈ range (m + 1), (if Even j then m.choose j else 0) : ℕ) : ℤ) = 2 ^ (m - 1) := by
    rw [Nat.cast_sum]
    have h3' : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by exact_mod_cast h3
    linarith
  exact_mod_cast this

-- The sizes of the odd sets, weighted by their numbers.
private lemma sum_mul_choose_odd (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), k * (if Odd k then n.choose k else 0) = n * 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  simp only [zero_mul, add_zero]
  have : ∀ j ∈ range (m + 1), (j + 1) * (if Odd (j + 1) then (m + 1).choose (j + 1) else 0) =
      (m + 1) * (if Even j then m.choose j else 0) := by
    intro j _
    by_cases h : Even j
    · rw [ite_eq_left (h.add_one), ite_eq_left h, mul_comm, ← Nat.add_one_mul_choose_eq]
    · rw [ite_eq_right (by rw [Nat.odd_add_one, not_not]; exact Nat.not_even_iff_odd.1 h),
        ite_eq_right h]
      simp
  rw [sum_congr rfl this, ← mul_sum, sum_choose_even m (by omega)]
  congr 1

open scoped Classical in
/-- **For $n \ge 2$, there are $2^{\binom n2}$ tournaments on $n$ answers, and their von Neumann
winners charge $n/2$ answers on average.** Let $n \ge 2$ and, for each $k$, let $N_k$ be the number
of tournaments on the answers $0, \dots, n - 1$ whose von Neumann winner charges exactly $k$
answers. Then:

1.  the number of tournaments on these answers is $2^{\binom n2}$;
2.  $\sum_{k=0}^{n} k N_k$ divided by the number of tournaments is $n/2$.

Source: in substance, D. C. Fisher and R. B. Reeves, *Optimal strategies for random tournament
games*, Linear Algebra and its Applications 217 (1995), 83–85. -/
theorem mean_card_support (hn : 2 ≤ n) :
    #{T : Fin n → Fin n → Bool | IsTournament T} = 2 ^ n.choose 2 ∧
      (∑ k ∈ range (n + 1), (k : ℝ) * #{T : Fin n → Fin n → Bool | IsTournament T ∧
          ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧ #{i | π i ≠ 0} = k}) /
        #{T : Fin n → Fin n → Bool | IsTournament T} = n / 2 := by
  refine ⟨card_tournament n, ?_⟩
  rw [card_tournament n]
  simp only [card_card_support_eq (by omega : 1 ≤ n)]
  have hsum : ∑ k ∈ range (n + 1), (k : ℝ) *
      ((if Odd k then n.choose k * 2 ^ (n.choose 2 - (n - 1)) else 0 : ℕ) : ℝ) =
      ((n * 2 ^ (n - 2) * 2 ^ (n.choose 2 - (n - 1)) : ℕ) : ℝ) := by
    rw [← sum_mul_choose_odd n hn, sum_mul]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hsum]
  have hc := le_choose_two n (by omega)
  have hp : n - 2 + (n.choose 2 - (n - 1)) + 1 = n.choose 2 := by omega
  have e : ((2 : ℝ) ^ n.choose 2) = 2 ^ (n - 2) * 2 ^ (n.choose 2 - (n - 1)) * 2 := by
    rw [← pow_add, ← pow_succ, hp]
  push_cast
  rw [e]
  field_simp

end Cslib.MachineLearning.PreferenceGame.TournamentWinner
