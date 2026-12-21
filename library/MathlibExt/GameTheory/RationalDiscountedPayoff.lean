/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.FieldSimp

/-! # Rational discounted payoffs for a fixed stationary policy pair -/

@[expose] public section

open Matrix Finset Convexity Filter Polynomial
open scoped Topology NNReal

namespace MathlibExt.GameTheory.DiscountedPolicy

variable {S : Type*}

/-- **Transition law under two fixed stationary strategies.**
In a turn-based game with state type $S$, let $A(s)$ be the actions at $s$, let a Boolean flag
select Max or Min at each state, and assign to every state-action pair a finitely supported
real probability distribution on successors. Each player specifies a deterministic action for
each state, independent of time and past play. At $s$ the transition row is the distribution
of the action specified by its owner (true selects Max). The other player's choice there is
ignored. This definition by itself does not need finite state or action types.

Source: Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1),
8 June 2010, §4, proof of Lemma 4 before (7); *EPTCS* 25 (2010), 7–21. -/
noncomputable def policyKernel {A : S → Type*} (maxTurn : S → Bool)
    (next : (s : S) → A s → StdSimplex ℝ S) (σ τ : (s : S) → A s) : Matrix S S ℝ :=
  Matrix.of fun s j => (next s (if maxTurn s then σ s else τ s)).weights j

/-- **Discounted reward contribution of one finite path.**
Let $P$ be a real transition matrix on a state type $S$, $d,r:S\to\mathbb R$ the continuation
factors and rewards, and $s_0$ the initial state. For a natural $k$ and a specified list of
$k$ successive states $s_1,\ldots,s_k$, the contribution is the terminal amount
$(1-d(s_k))r(s_k)$ times the product of $d(s_j)P(s_j,s_{j+1})$ for $0\le j<k$.
At $k=0$ the product is one. The expression also makes sense without stochasticity or bounds.

Source: Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1),
8 June 2010, §3, (5), and §4, proof of Lemma 4, (9)–(10); *EPTCS* 25 (2010), 7–21. -/
noncomputable def pathTerm (P : Matrix S S ℝ) (d r : S → ℝ) :
    (k : ℕ) → S → (Fin k → S) → ℝ
  | 0, s, _ => (1 - d s) * r s
  | k + 1, s, z => (d s * P s (z 0)) * pathTerm P d r k (z 0) (Fin.tail z)

variable [Fintype S]

/-- **Expected payoff as a discounted path series.**
Fix a finite state set $S$, initial state $s$, real transition matrix $P$, and real functions
$d,r$ on $S$. For every length $k\ge 0$, sum over all sequences of $k$ successors from $s$.
A sequence contributes its transition probability product times the continuation factors at
its first $k$ states and the amount $(1-d(j))r(j)$ at its last state $j$. Sum these stage
contributions over $k$. This defines the expected payoff for stochastic $P$ and $0\le d<1$;
outside these assumptions the total is defined to be zero for a nonsummable family.

Source: Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1),
8 June 2010, §3, (5), and §4, (9)–(10) in Lemma 4; *EPTCS* 25 (2010), 7–21.
This is the finite-path expectation formulation. -/
noncomputable def pathPayoff (P : Matrix S S ℝ) (d r : S → ℝ) (s : S) : ℝ :=
  ∑' k : ℕ, ∑ z : Fin k → S, pathTerm P d r k s z

variable [DecidableEq S]

private theorem stage_eq (P : Matrix S S ℝ) (d r : S → ℝ) (k : ℕ) (s : S) :
    (∑ z : Fin k → S, pathTerm P d r k s z) =
      ((diagonal d * P) ^ k *ᵥ (fun j => (1 - d j) * r j)) s := by
  induction k generalizing s with
  | zero => simp [pathTerm]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => S)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, pathTerm, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih]
    rw [pow_succ', ← mulVec_mulVec]
    simp [mulVec, dotProduct, diagonal_mul]

open scoped Matrix.Norms.Operator in
private theorem norm_continuation_lt_one {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {d : S → ℝ} (hd : ∀ i, d i ∈ Set.Ico 0 1) : ‖diagonal d * P‖ < 1 := by
  rw [linfty_opNorm_def]
  change (univ.sup fun i => ∑ j, ‖(diagonal d * P) i j‖₊) < (1 : ℝ≥0)
  apply (Finset.sup_lt_iff (by norm_num)).2
  intro i _
  change (∑ j, ‖(diagonal d * P) i j‖₊ : ℝ≥0) < 1
  apply NNReal.coe_lt_coe.mp
  simp only [NNReal.coe_sum, NNReal.coe_one]
  change (∑ j, ‖(diagonal d * P) i j‖) < 1
  simp only [diagonal_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hd i).1 (nonneg_of_mem_rowStochastic hP)), ← mul_sum,
    sum_row_of_mem_rowStochastic hP, mul_one]
  exact (hd i).2

/-- **Resolvent of the state-discounted path series.**
Let $S$ be a finite set with decidable equality, $P$ a real nonnegative matrix whose rows sum
to one, $r:S\to\mathbb R$ a reward, and $0\le d(s)<1$ at every state. Put
$M_{ij}=d(i)P_{ij}$ and $b_i=(1-d(i))r(i)$. The matrix $I-M$ is nonsingular. For each initial
state $s$ the series of expected stage contributions converges to the $s$-coordinate of
$(I-M)^{-1}b$. At stage $k$ the contribution is summed over paths of length $k$: multiply the
transition probabilities and continuation factors along the path by $b$ at its endpoint.

Source: Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1),
8 June 2010, §4, proof of Lemma 4, (7)–(10); *EPTCS* 25 (2010), 7–21. -/
theorem hasSum_path_resolvent {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {d : S → ℝ} (hd : ∀ i, d i ∈ Set.Ico 0 1) (r : S → ℝ) :
    let M := diagonal d * P
    (1 - M).det ≠ 0 ∧ ∀ s : S, HasSum (fun k => ∑ z : Fin k → S, pathTerm P d r k s z)
      (((1 - M)⁻¹ *ᵥ (fun j => (1 - d j) * r j)) s) := by
  intro M
  open scoped Matrix.Norms.Operator in
    have hsum : Summable (fun k : ℕ => M ^ k) :=
      summable_geometric_of_norm_lt_one (norm_continuation_lt_one hP hd)
  have h := hsum.one_sub_mul_tsum_pow
  refine ⟨det_ne_zero_of_right_inverse h, fun s => ?_⟩
  have geom : HasSum (fun k : ℕ => M ^ k) (1 - M)⁻¹ := by
    rw [inv_eq_right_inv h]; exact hsum.hasSum
  simp_rw [stage_eq]
  apply hasSum_sum
  intro j _
  exact ((Pi.hasSum.mp (Pi.hasSum.mp geom s) j).mul_right _)

omit [DecidableEq S] in
/-- **Rational dependence of a fixed strategy pair's expected payoff.**
Consider a finite set $S$ of states. Each state is assigned to Max or
Min, has an action type, and specifies a finitely supported real probability distribution
on successors for every action. Fix a deterministic stationary action choice for each player
at every state, using the owner's choice to form the transition matrix $P$. Let $r(s)$ be any
real state reward. For real parameters $t$ sufficiently close to $1$ from below, suppose every
continuation factor $d_t(s)$ lies in $[0,1)$ and equals $p_s(t)/q_s(t)$ for specified real
polynomials $p_s,q_s$, with $q_s(t)\ne 0$ there. Then there are real polynomials $N_s$ and a
single real polynomial $D$ such that throughout a left neighborhood of $1$, $D(t)\ne 0$ and
the expected discounted payoff from each $s$ is $N_s(t)/D(t)$. The expectation sums finite
path contributions over all stages: each transition contributes its probability and the
current state's continuation factor, and the terminal reward is scaled by one minus its
continuation factor. No assertion is made at $t=1$.

Source: Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1),
8 June 2010, §4, Lemma 4; *EPTCS* 25 (2010), 7–21. The paper also assumes the factors tend
to one and the action sets are finite; neither is needed for this fixed-policy statement. -/
theorem rational_pathPayoff {A : S → Type*} (maxTurn : S → Bool)
    (next : (s : S) → A s → StdSimplex ℝ S) (σ τ : (s : S) → A s) (r : S → ℝ)
    (d : ℝ → S → ℝ) (p q : S → ℝ[X]) (hd : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ i,
      (q i).eval t ≠ 0 ∧ d t i = (p i).eval t / (q i).eval t ∧ d t i ∈ Set.Ico 0 1) :
    ∃ (N : S → ℝ[X]) (D : ℝ[X]), ∀ᶠ t in 𝓝[<] (1 : ℝ), D.eval t ≠ 0 ∧ ∀ s,
      pathPayoff (policyKernel maxTurn next σ τ) (d t) r s = (N s).eval t / D.eval t := by
  classical
  let P := policyKernel maxTurn next σ τ
  have hP : P ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j => (next i _).weights_nonneg j, fun i => (next i _).total_of_fintype⟩
  -- Clear a separate denominator in each row of the Bellman system.
  let H : Matrix S S ℝ[X] := Matrix.of fun i j =>
    (if i = j then q i else 0) - p i * C (P i j)
  let b (i : S) := (q i - p i) * C (r i)
  refine ⟨fun s => (H.updateCol s b).det, H.det, ?_⟩
  filter_upwards [hd] with t ht
  let ev := evalRingHom t
  let R := 1 - diagonal (d t) * P
  let Q := diagonal (fun i => (q i).eval t)
  let u := pathPayoff P (d t) r
  have clear_d (i) : (q i).eval t * d t i = (p i).eval t := by
    rw [(ht i).2.1]; field_simp [(ht i).1]
  have hm : ev.mapMatrix H = Q * R := by
    ext i j
    change ((if i = j then q i else 0) - p i * C (P i j)).eval t = (Q * R) i j
    rw [diagonal_mul]
    change _ = (q i).eval t * ((1 - diagonal (d t) * P : Matrix S S ℝ) i j)
    rw [Matrix.sub_apply, Matrix.one_apply, diagonal_mul]
    by_cases e : i = j <;> simp [e, mul_sub, ← mul_assoc, clear_d]
  obtain ⟨hR, hseries⟩ := hasSum_path_resolvent hP (fun i => (ht i).2.2) r
  have hu : R *ᵥ u = fun i => (1 - d t i) * r i := by
    have eq : u = R⁻¹ *ᵥ (fun i => (1 - d t i) * r i) := funext fun i => (hseries i).tsum_eq
    rw [eq, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR), one_mulVec]
  have hsys : ev.mapMatrix H *ᵥ u = ev ∘ b := by
    rw [hm, ← mulVec_mulVec, hu]
    funext i
    rw [mulVec_diagonal]
    simp [b, ev, mul_sub, sub_mul, ← mul_assoc, clear_d]
  have hdet : H.det.eval t ≠ 0 := by
    change ev H.det ≠ 0
    rw [ev.map_det, hm, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (ht i).1)) hR
  refine ⟨hdet, fun s => (eq_div_iff hdet).mpr ?_⟩
  have cr : (ev.mapMatrix H).cramer (ev ∘ b) = (ev.mapMatrix H).det • u := by
    rw [← hsys, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  change u s * ev H.det = ev (H.updateCol s b).det
  rw [ev.map_det, ev.map_det, mul_comm]
  change _ = ((H.updateCol s b).map ev).det
  rw [map_updateCol]
  exact (congrFun cr s).symm

end MathlibExt.GameTheory.DiscountedPolicy
