/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.GameTheory.AssignmentGame
import MathlibExt.Combinatorics.SquareAssignment
import Mathlib.Tactic

/-!
# Balancing matched pairs against their outside options

**Fair edge updates converge to balanced bargaining payoffs.**
Fix a perfect assignment and index sellers by their assigned buyers, so $V_{ii}$ is the
value to split on pair $i$. The coordinates $p_i$ are seller payoffs and $V_{ii}-p_i$
are buyer payoffs. Each outside option excludes that pair and allows walking away for zero.
A single update shares the net gain over the two outside options equally. With the stated
initial inequalities, a fair schedule gives monotone convergence, with no guarantee of finite
termination.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.3, Theorem 17.5.5 and Lemma 17.5.6,
pp. 306–307, define excesses and describe this balancing process. The proof here uses
reindexed matched pairs and a monotone map on seller payoffs.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.BalancedBargaining

open Finset Set Filter
open scoped Topology

variable {I : Type*} [Fintype I]

/-- **Best payoff available outside the current pair.**
Given alternative payoffs indexed by a finite type, exclude the assigned index $i$ and
take the maximum of the remaining offers and zero. The value is zero when there are no
other offers or when all are unfavorable.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.3, p. 306, uses positive parts of
outside offers. The optional index here explicitly supplies the zero fallback. -/
noncomputable def outside (i : I) (v : I → ℝ) : ℝ := by
  classical exact univ.sup' univ_nonempty (fun j : Option I =>
    j.elim 0 fun k => if k = i then 0 else v k)

/-- **A bound on all outside alternatives includes the zero fallback.**
For finite offers $v$, the outside value for $i$ is at most $t$ precisely when $t$ is
nonnegative and every offer at an index other than $i$ is at most $t$. There is no bound
required on the ignored offer at $i$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.3, p. 306, compares against outside
options. The upper-bound equivalence for the finite representation is proved here. -/
theorem outside_le {i : I} {v : I → ℝ} {t : ℝ} : outside i v ≤ t ↔
    0 ≤ t ∧ ∀ k, k ≠ i → v k ≤ t := by
  classical
  unfold outside; rw [sup'_le_iff]
  simp only [Finset.mem_univ, forall_const, Option.forall, Option.elim_none, Option.elim_some,
    and_congr_right_iff]; intro h0; constructor
  · intro h k ne; simpa [ne] using h k
  · intro h k; by_cases eq : k = i <;> simp [eq, h0, h]

private theorem nonneg (i : I) (v : I → ℝ) : 0 ≤ outside i v := (outside_le.mp le_rfl).1
private theorem offer (i : I) (v : I → ℝ) (k : I) (h : k ≠ i) : v k ≤ outside i v :=
  (outside_le.mp le_rfl).2 k h

private theorem outside_mono {i : I} {v w : I → ℝ} (h : ∀ k, k ≠ i → v k ≤ w k) :
    outside i v ≤ outside i w :=
  outside_le.mpr ⟨nonneg .., fun k ne => (h k ne).trans (offer _ _ k ne)⟩

private theorem continuous_outside {X : Type*} [TopologicalSpace X] (i : I) (v : X → I → ℝ)
    (cont : ∀ k, Continuous (fun x => v x k)) : Continuous (fun x => outside i (v x)) := by
  classical
  let f (k : Option I) (x : X) : ℝ := k.elim 0 fun j => if j = i then 0 else v x j
  have hc : Continuous (univ.sup' univ_nonempty f) := Continuous.finset_sup' _ (fun k _ => by
    cases k with
    | none => exact continuous_const
    | some j => by_cases h : j = i <;> simp [f, h, cont, continuous_const])
  have eq : (fun x => outside i (v x)) = univ.sup' univ_nonempty f := by
    funext x; rw [Finset.sup'_apply]; rfl
  rwa [eq]

/-- **The two outside payoffs of a matched pair.**
For a finite square valuation matrix $V$ with the prescribed match on the diagonal, the
buyer in pair $i$ can buy another item $j$ at $p_j$, or walk away. The seller can instead
trade with buyer $j$ after allowing that buyer its current utility $V_{jj}-p_j$, or walk
away. The first component is the buyer's option; the second is the seller's option.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.3, p. 306, specifies these alternatives.
The ordered pair used below is the encoding for a fixed perfect assignment. -/
noncomputable def options (V : I → I → ℝ) (p : I → ℝ) (i : I) :=
  (outside i (fun j => V i j - p j), outside i (fun j => V j i - (V j j - p j)))

/-- **A stable split covers each possible trade.**
With matched pairs on the diagonal, $p$ is stable if each seller's payoff is nonnegative,
each buyer's payoff $V_{ii}-p_i$ is nonnegative, and those payoffs together cover the value
of every possible buyer–seller trade. Assigned pair values are split exactly by construction.
Equivalently (`stable_iff_cover`), the buyer payoffs $V_{ii}-p_i$ and the seller payoffs $p$
form a cover of the assignment game (`AssignmentGame.Cover`).

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.1, p. 306, defines stable outcomes.
Here a fixed perfect matching is represented by diagonal pairs. -/
structure Stable (V : I → I → ℝ) (p : I → ℝ) : Prop where
  seller : ∀ i, 0 ≤ p i
  buyer : ∀ i, p i ≤ V i i
  cover : ∀ i j, V i j ≤ V i i - p i + p j

omit [Fintype I] in
/-- **A stable split is a cover of the assignment game.**
For valuations $V$ with matched pairs on the diagonal and seller payoffs $p$, the split is
stable if and only if the buyer payoffs $u_i=V_{ii}-p_i$ and the seller payoffs $p$ form a cover
(`AssignmentGame.Cover`): $u_i\ge0$ and $p_j\ge0$ for all $i,j$, and $V_{ij}\le u_i+p_j$ for
every buyer $i$ and seller $j$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.1, p. 306, defines stable outcomes.
The translation between the diagonal encoding and covers is proved here. -/
theorem stable_iff_cover {V : I → I → ℝ} {p : I → ℝ} :
    Stable V p ↔ AssignmentGame.Cover V (fun i => V i i - p i) p :=
  ⟨fun h => ⟨fun i => sub_nonneg.mpr (h.buyer i), h.seller, h.cover⟩,
    fun ⟨hu, hp, hc⟩ => ⟨hp, fun i => sub_nonneg.mp (hu i), hc⟩⟩

/-- **The seller payoff that balances one matched pair at its current outside options.**
Given finite pairs, valuations $V$, current seller payoffs $p$ and selected pair $i$,
its seller keeps its outside option plus half the remaining value after paying both
outside options. The two outside options ignore the selected pair's own payoff. Thus the
price change is half the buyer's excess minus half the seller's excess.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 17.5.6, p. 307, gives the half-difference transfer.
This rearranged target price and its monotonicity are formalized here. -/
noncomputable def target (V : I → I → ℝ) (p : I → ℝ) (i : I) : ℝ :=
  (V i i + (options V p i).2 - (options V p i).1) / 2

/-- **A balanced split equalizes the two excesses on every matched edge.**
For the fixed finite perfect matching, require a stable split and equality of each buyer's
payoff above its outside option to its own seller's payoff above its outside option. Equal
excesses without stability are not the definition.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.3, p. 306, requires both conditions;
the excess equalities are expressed here in diagonal coordinates. -/
def Balanced (V : I → I → ℝ) (p : I → ℝ) : Prop := Stable V p ∧
  ∀ i, V i i - p i - (options V p i).1 = p i - (options V p i).2

private theorem stable_bounds {V : I → I → ℝ} {p : I → ℝ} (h : Stable V p) (i : I) :
    (options V p i).2 ≤ p i ∧ (options V p i).1 ≤ V i i - p i := by
  refine ⟨outside_le.mpr ⟨h.seller i, fun k _ => ?_⟩, outside_le.mpr
    ⟨sub_nonneg.mpr (h.buyer i), fun k _ => ?_⟩⟩
  · linarith [h.cover k i]
  · linarith [h.cover i k]

private theorem target_mono {V : I → I → ℝ} {p q : I → ℝ} (le : p ≤ q) :
    target V p ≤ target V q := by
  intro i; unfold target options
  have a : outside i (fun j => V i j - q j) ≤ outside i (fun j => V i j - p j) :=
    outside_mono (fun j _ => by linarith [le j])
  have b : outside i (fun j => V j i - (V j j - p j)) ≤
      outside i (fun j => V j i - (V j j - q j)) :=
    outside_mono (fun j _ => by linarith [le j])
  dsimp; linarith

private theorem continuous_target (V : I → I → ℝ) (i : I) : Continuous (fun p => target V p i) := by
  unfold target options; dsimp
  exact ((continuous_const.add (continuous_outside i _ (fun _ => by fun_prop))).sub
    (continuous_outside i _ (fun _ => by fun_prop))).div_const _

/-- **One asynchronous edge update.**
In a finite assignment with the prescribed perfect matching, change just the selected
seller's payoff to its balancing target, leaving all other pairs unchanged. The buyer's
payoff in that pair changes by the opposite amount.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 17.5.6, p. 307, updates one matched edge.
This coordinate update also leaves a pair unchanged if already balanced. -/
noncomputable def step (V : I → I → ℝ) (p : I → ℝ) (i : I) : I → ℝ := by
  classical exact Function.update p i (target V p i)

private theorem step_same (V : I → I → ℝ) (p : I → ℝ) (i : I) :
    step V p i i = target V p i := by classical simp [step]

private theorem step_other (V : I → I → ℝ) (p : I → ℝ) (i j : I) (h : j ≠ i) :
    step V p i j = p j := by classical simp [step, h]

private theorem options_same (V : I → I → ℝ) (p : I → ℝ) (i : I) :
    options V (step V p i) i = options V p i := by
  apply Prod.ext <;> apply le_antisymm <;> apply outside_mono <;>
    intro j ne <;> simp only [step_other V p i j ne, le_refl]

/-- **Balancing one edge preserves stability and the direction of all future transfers.**
Start from a stable split on a finite perfect assignment with each buyer's excess at least
that of its matched seller, equivalently $p_i$ no larger than its balancing target for every
$i$. Updating any one pair weakly raises seller prices, leaves a stable split, preserves
these inequalities, and makes the selected pair's excesses exactly equal.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 17.5.6, p. 307, proves the invariant for a
strict transfer. The result here also covers a zero transfer. -/
theorem step_invariant {V : I → I → ℝ} {p : I → ℝ} (h : Stable V p) (low : p ≤ target V p) (i : I) :
    let q := step V p i
    p ≤ q ∧ Stable V q ∧ q ≤ target V q ∧
      V i i - q i - (options V q i).1 = q i - (options V q i).2 := by
  classical
  intro q
  have up (j : I) : p j ≤ q j := by
    by_cases eq : j = i
    · subst j; change p i ≤ step V p i i; rw [step_same]; exact low i
    · exact (step_other _ _ _ _ eq).ge
  have own : q i = target V p i := step_same ..
  have cap : q i ≤ V i i - (options V p i).1 := by
    rw [own]; unfold target; linarith [(stable_bounds h i).1, (stable_bounds h i).2]
  refine ⟨up, ⟨fun j => (h.seller j).trans (up j), ?_, ?_⟩, ?_, ?_⟩
  · intro j; by_cases eq : j = i
    · subst j; have z : 0 ≤ (options V p i).1 := nonneg i _; linarith
    · change step V p i j ≤ _; rw [step_other _ _ _ _ eq]; exact h.buyer j
  · intro a b; by_cases eq : a = i
    · subst a; by_cases eb : b = i
      · subst b; linarith
      · have offer' : V i b - p b ≤ (options V p i).1 := offer i (fun k => V i k - p k) b eb
        linarith [up b]
    · have same : q a = p a := step_other _ _ _ _ eq
      linarith [h.cover a b, up b]
  · intro j; by_cases eq : j = i
    · subst j; exact own.le.trans (target_mono up i)
    · change step V p i j ≤ _; rw [step_other _ _ _ _ eq]; exact (low j).trans (target_mono up j)
  · have op := options_same V p i; change options V q i = _ at op
    rw [op, own]; unfold target; ring

/-- **Prices along a sequence of selected matched pairs.**
From any initial seller payoff vector, begin at time zero and update just the pair chosen
by the schedule at each natural-number time. On a perfect matching every buyer payoff can
be recovered at each time by subtracting that seller's payoff from its matched value.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.5.5, pp. 306–307, iterates a selected-pair
update. This recurrence records seller payoffs, including the initial time. -/
noncomputable def run (V : I → I → ℝ) (p : I → ℝ) (s : ℕ → I) : ℕ → I → ℝ
  | 0 => p
  | n + 1 => step V (run V p s n) (s n)

/-- **The cumulative excess gaps paid during updates have a finite budget.**
With stable initial prices and all buyer excesses at least their paired seller excesses,
choose any schedule and finite horizon $n$. Sum the selected buyer-minus-seller excess
gaps just before their updates. This sum is exactly twice the total rise in prices. It is
at most twice the initial total buyer payoff. The estimate does not assume fairness or
assert a rate in elapsed steps for schedules with unbounded gaps between visits.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 17.5.6, p. 307, transfers half the excess gap.
The finite-horizon identity and schedule-independent budget are derived here. -/
theorem transfer_budget {V : I → I → ℝ} {p : I → ℝ} (hp : Stable V p) (low : p ≤ target V p)
    (s : ℕ → I) (n : ℕ) : let x := run V p s
    let gap (m : ℕ) := let i := s m
      V i i - x m i - (options V (x m) i).1 - (x m i - (options V (x m) i).2)
    (∑ m ∈ range n, gap m) = 2 * ((∑ i, x n i) - ∑ i, p i) ∧
      (∑ m ∈ range n, gap m) ≤ 2 * ∑ i, (V i i - p i) := by
  classical
  intro x gap
  have eq (k : ℕ) : (∑ m ∈ range k, gap m) = 2 * ((∑ i, x k i) - ∑ i, p i) := by
    induction k with
    | zero => simp [x, run]
    | succ k ih =>
      rw [sum_range_succ, ih]
      have erase : (∑ i ∈ Finset.univ.erase (s k), x (k + 1) i) =
          ∑ i ∈ Finset.univ.erase (s k), x k i := by
        apply sum_congr rfl; intro i hi; exact step_other _ _ _ _ (mem_erase.mp hi).1
      rw [← sum_erase_add _ (x (k + 1)) (Finset.mem_univ (s k)), erase,
        ← sum_erase_add _ (x k) (Finset.mem_univ (s k))]
      have own : x (k + 1) (s k) = target V (x k) (s k) := step_same ..
      rw [own]; dsimp [gap, target]; ring
  have h (k : ℕ) : Stable V (x k) ∧ x k ≤ target V (x k) := by
    induction k with
    | zero => exact ⟨hp, low⟩
    | succ k ih => have hs := step_invariant ih.1 ih.2 (s k); exact ⟨hs.2.1, hs.2.2.1⟩
  refine ⟨eq n, ?_⟩; rw [eq, sum_sub_distrib]
  linarith [sum_le_sum (s := Finset.univ) fun i _ => (h n).1.buyer i]

/-- **Local balance is the fixed-point condition on a stable split.**
Fix a finite perfect assignment and a stable price vector. The two excesses agree at every
pair if and only if every seller is already at the outside-option target. The stability
hypothesis matters: the equality alone does not certify that other trades are unprofitable.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.5.3 and Lemma 17.5.6, pp. 306–307,
give balance and the local update. This fixed-point equivalence is proved here. -/
theorem fixed_iff {V : I → I → ℝ} {p : I → ℝ} (h : Stable V p) :
    Balanced V p ↔ p = target V p := by
  constructor
  · intro b; funext i; unfold target; linarith [b.2 i]
  · intro e; refine ⟨h, fun i => ?_⟩; have := congrFun e i; unfold target at this; linarith

omit [Fintype I] in
private theorem continuous_stable (V : I → I → ℝ) : IsClosed {p | Stable V p} := by
  have eq : {p | Stable V p} = {p : I → ℝ | ∀ i, 0 ≤ p i} ∩ {p | ∀ i, p i ≤ V i i} ∩
      {p | ∀ i j, V i j ≤ V i i - p i + p j} := by
    ext p; exact ⟨fun h => ⟨⟨h.seller, h.buyer⟩, h.cover⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
  rw [eq]; refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_ <;>
    simp only [Set.ofPred_forall] <;> (repeat' (apply isClosed_iInter; intro _)) <;>
    apply isClosed_le <;> fun_prop

/-- **Fair asynchronous balancing converges to the least balanced split above its start.**
Fix a finite perfect assignment and a stable initial payoff vector whose buyer excesses
are at least the corresponding seller excesses. For any schedule revisiting each edge
arbitrarily late, the seller prices increase weakly and converge to a balanced vector;
buyers' payoffs therefore decrease to their limiting split. Among balanced seller vectors
above the start, the limit is the least in every coordinate. Thus the limit from this start
is the same for all fair schedules. No bound on the time between visits is assumed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.5.5, pp. 306–307, proves fair convergence
from lowest envy-free prices. The broader start condition and least-limit characterization
using monotonicity are proved here. -/
theorem fair_convergence {V : I → I → ℝ} {p : I → ℝ} (hp : Stable V p) (low : p ≤ target V p)
    (s : ℕ → I) (fair : ∀ i n, ∃ m ≥ n, s m = i) :
    Monotone (run V p s) ∧ ∃ q, Tendsto (run V p s) atTop (𝓝 q) ∧
      IsLeast {z | p ≤ z ∧ Balanced V z} q := by
  let x := run V p s
  have inv (n : ℕ) : Stable V (x n) ∧ x n ≤ target V (x n) := by
    induction n with
    | zero => exact ⟨hp, low⟩
    | succ n ih => have h := step_invariant ih.1 ih.2 (s n); exact ⟨h.2.1, h.2.2.1⟩
  have mono : Monotone x := monotone_nat_of_le_succ fun n =>
    (step_invariant (inv n).1 (inv n).2 (s n)).1
  let q i := ⨆ n, x n i
  have conv : Tendsto x atTop (𝓝 q) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact tendsto_atTop_ciSup (fun m n h => mono h i)
      ⟨V i i, fun _ ⟨n, eq⟩ => eq ▸ (inv n).1.buyer i⟩
  have stable : Stable V q :=
    (continuous_stable V).mem_of_tendsto conv (.of_forall fun n => (inv n).1)
  have fix : q = target V q := by
    funext i
    have lim := (tendsto_pi_nhds.mp conv i).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique_of_frequently_eq lim
      ((continuous_target V i).continuousAt.tendsto.comp conv)
    apply frequently_atTop.mpr; intro n; obtain ⟨m, le, e⟩ := fair i n
    exact ⟨m, le, by change step V (x m) (s m) i = target V (x m) i; rw [e, step_same]⟩
  have start : p ≤ q := fun i => le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pi_nhds.mp conv i) (.of_forall fun n => mono (Nat.zero_le n) i)
  refine ⟨mono, q, conv, ⟨start,(fixed_iff stable).mpr fix⟩, ?_⟩
  rintro z ⟨pz, bz⟩
  have ez := (fixed_iff bz.1).mp bz
  have bounded (n : ℕ) : x n ≤ z := by
    induction n with
    | zero => exact pz
    | succ n ih =>
      intro j; change step V (x n) (s n) j ≤ z j
      by_cases e : j = s n
      · subst j; rw [step_same]; exact (target_mono ih _).trans_eq (congrFun ez _).symm
      · rw [step_other _ _ _ _ e]; exact ih j
  exact fun i => le_of_tendsto (tendsto_pi_nhds.mp conv i) (.of_forall fun n => bounded n i)

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction (IsMatching matchingWeight) in
open MathlibExt.Combinatorics.SquareAssignment (assignmentValue
  assignmentValue_le_of_forall_permValue_le) in
-- Complete the 0/1 matrix of a partial matching to a doubly stochastic matrix by spreading the
-- row deficits over the column deficits. With nonnegative values this only adds weight, and the
-- completed matrix is worth at most the optimal diagonal.
private theorem matchingWeight_le_diag (V : I → I → ℝ) (pos : ∀ i j, 0 ≤ V i j)
    (opt : ∀ M : Equiv.Perm I, (∑ i, V i (M i)) ≤ ∑ i, V i i) {N : I → Finset I}
    (hN : IsMatching N) : matchingWeight V N ≤ ∑ i, V i i := by
  classical
  let X : Matrix I I ℝ := fun i j => if j ∈ N i then 1 else 0
  have hx (i j : I) : 0 ≤ X i j := by dsimp [X]; split_ifs <;> norm_num
  have hr (i : I) : ∑ j, X i j ≤ 1 := by
    have h := hN.2 i; simp only [X, sum_boole, filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast h
  have hc (j : I) : ∑ i, X i j ≤ 1 := by
    simp only [X, sum_boole]
    have h : #(univ.filter fun i => j ∈ N i) ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      exact Finset.disjoint_left.mp (hN.1 (Set.mem_univ a) (Set.mem_univ b) hab)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact_mod_cast h
  let r i := 1 - ∑ j, X i j
  let c j := 1 - ∑ i, X i j
  let D := ∑ i, r i
  have hr0 i : 0 ≤ r i := sub_nonneg.mpr (hr i)
  have hc0 j : 0 ≤ c j := sub_nonneg.mpr (hc j)
  have hD : ∑ j, c j = D := by simp [D, r, c, sum_sub_distrib, sum_comm]
  let Y : Matrix I I ℝ := fun i j => X i j + r i * c j / D
  have add0 i j : 0 ≤ r i * c j / D :=
    div_nonneg (mul_nonneg (hr0 _) (hc0 _)) (sum_nonneg fun i _ => hr0 i)
  have hY : Y ∈ doublyStochastic ℝ I := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => add_nonneg (hx i j) (add0 i j), ?_, ?_⟩
    · intro i
      by_cases h : D = 0
      · have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => hr0 k)).mp h i (mem_univ _)
        simpa [Y, h, r] using sub_eq_zero.mp hi |>.symm
      · simp only [Y, sum_add_distrib, ← sum_div, ← mul_sum, hD, mul_div_cancel_right₀ _ h, r]
        ring
    · intro j
      by_cases h : D = 0
      · have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => hc0 k)).mp (hD.trans h) j (mem_univ _)
        simpa [Y, h, c] using sub_eq_zero.mp hj |>.symm
      · simp only [Y, sum_add_distrib, ← sum_div, ← sum_mul]
        change (∑ i, X i j) + D * c j / D = 1
        rw [mul_comm D, mul_div_cancel_right₀ _ h]; dsimp [c]; ring
  have hw : matchingWeight V N = assignmentValue V X := by
    simp [matchingWeight, assignmentValue, X, mul_ite, Finset.sum_ite_mem]
  rw [hw]
  refine le_trans ?_ (assignmentValue_le_of_forall_permValue_le V (fun σ => opt σ) hY)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (add0 i j)) (pos i j)

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction (matchingWeight) in
-- The optimal diagonal is a maximum matching among partial matchings, so the assignment-game
-- API gives a stable outcome on it; its seller prices are a stable split.
private theorem stable_seed (V : I → I → ℝ) (pos : ∀ i j, 0 ≤ V i j)
    (opt : ∀ M : Equiv.Perm I, (∑ i, V i (M i)) ≤ ∑ i, V i i) : ∃ p, Stable V p := by
  classical
  have hM : AssignmentGame.MaximumMatching V (fun i => {i}) := by
    refine ⟨⟨fun a _ b _ h => Finset.disjoint_singleton.mpr h, fun i => by simp⟩,
      fun N hN => ?_⟩
    have e : matchingWeight V (fun i => {i}) = ∑ i, V i i := by simp [matchingWeight]
    rw [e]; exact matchingWeight_le_diag V pos opt hN
  obtain ⟨u, p, ho, hs⟩ := AssignmentGame.exists_stable_of_maximum pos hM
  have hu (i : I) : u i = V i i - p i := by linarith [ho.split i i (Finset.mem_singleton_self i)]
  refine ⟨p, stable_iff_cover.mpr ⟨fun i => ?_, ho.price_nonneg, fun i j => ?_⟩⟩
  · change 0 ≤ V i i - p i; rw [← hu]; exact ho.buyer_nonneg i
  · change V i j ≤ V i i - p i + p j; rw [← hu]; exact hs i j

-- Initialize by iterating the seller outside options from zero. Every stable split bounds
-- the iterates above. Their limit is stable and every seller has zero excess there.
private theorem lowest_start {V : I → I → ℝ} {z : I → ℝ} (seed : Stable V z) :
    ∃ p, IsLeast {q | Stable V q} p ∧ (∀ i, (options V p i).2 = p i) ∧ p ≤ target V p := by
  let f p i := (options V p i).2
  have mono : Monotone f := by
    intro p q le i; apply outside_mono; intro k _; linarith [le k]
  let x (n : ℕ) := f^[n] 0
  have unfold_x (n : ℕ) : x (n + 1) = f (x n) := Function.iterate_succ_apply' ..
  have inc (n : ℕ) : x n ≤ x (n + 1) := by
    induction n with
    | zero => exact fun i => nonneg i _
    | succ n ih => exact (unfold_x n).le.trans ((mono ih).trans (unfold_x (n + 1)).symm.le)
  have inc' : Monotone x := monotone_nat_of_le_succ inc
  have below {y : I → ℝ} (hy : Stable V y) (n : ℕ) : x n ≤ y := by
    induction n with
    | zero => exact hy.seller
    | succ n ih => rw [unfold_x]; exact (mono ih).trans (fun i => (stable_bounds hy i).1)
  let p i := ⨆ n, x n i
  have conv : Tendsto x atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact tendsto_atTop_ciSup (fun _ _ h => inc' h i) ⟨z i, fun _ ⟨n, eq⟩ => eq ▸ below seed n i⟩
  have least {y} (hy : Stable V y) : p ≤ y := fun i => ciSup_le (fun n => below hy n i)
  have fixed (i) : f p i = p i := by
    have c : Continuous (fun q => f q i) := continuous_outside i _ (fun _ => by fun_prop)
    apply tendsto_nhds_unique_of_frequently_eq (c.continuousAt.tendsto.comp conv)
      ((tendsto_pi_nhds.mp conv i).comp (tendsto_add_atTop_nat 1))
    exact (Eventually.of_forall fun n => congrFun (unfold_x n).symm i).frequently
  have stable : Stable V p := by
    refine ⟨fun i => (nonneg i _).trans (fixed i).le,
      fun i => (least seed i).trans (seed.buyer i), ?_⟩
    intro i j; by_cases eq : i = j
    · subst j; linarith
    · have h : V i j - (V i i - p i) ≤ f p j := offer j (fun k => V k j - (V k k - p k)) i eq
      rw [fixed] at h; linarith
  refine ⟨p, ⟨stable, fun _ hy => least hy⟩, fixed, fun i => ?_⟩
  unfold target; change _ ≤ (V i i + f p i - _) / 2
  rw [fixed]; linarith [(stable_bounds stable i).2]

/-- **The lowest stable prices initialize fair convergence on an optimal assignment.**
Let a finite nonnegative real valuation table be indexed so the diagonal is a maximum-weight
perfect matching. There is a least stable seller payoff vector for that assignment, and
every seller's excess is zero there. Under any schedule visiting every pair arbitrarily
late, iterated half-difference updates converge monotonically from that initial vector to
the least balanced seller vector for the fixed matching. This selects a particular limit,
not uniqueness of balanced outcomes. Other fair schedules have the same limit.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.5.5 and its proof, pp. 306–307, start with
lowest prices and establish convergence. The seller-option initialization and extremal
selection among balanced splits of the fixed matching are proved here. -/
theorem from_lowest (V : I → I → ℝ) (pos : ∀ i j, 0 ≤ V i j)
    (opt : ∀ M : Equiv.Perm I, (∑ i, V i (M i)) ≤ ∑ i, V i i) :
    ∃ p, IsLeast {z | Stable V z} p ∧ (∀ i, (options V p i).2 = p i) ∧
      ∀ s : ℕ → I, (∀ i n, ∃ m ≥ n, s m = i) → Monotone (run V p s) ∧
        ∃ q, Tendsto (run V p s) atTop (𝓝 q) ∧ IsLeast {z | Balanced V z} q := by
  obtain ⟨z, seed⟩ := stable_seed V pos opt
  obtain ⟨p, least, zero, low⟩ := lowest_start seed
  refine ⟨p, least, zero, fun s fair => ?_⟩
  obtain ⟨mono, q, conv, l⟩ := fair_convergence least.1 low s fair
  exact ⟨mono, q, conv, l.1.2, fun z hz => l.2 ⟨least.2 hz.1, hz⟩⟩

/-- **Every finite square assignment market with nonnegative values has a balanced outcome.**
For any such valuation matrix, some maximum-weight perfect matching and some nonnegative
seller prices give a stable split with equal excesses on each matched pair. Buyers and
sellers may be relabeled separately; in the conclusion seller $M(i)$ is indexed by $i$.
Ties in values are allowed, including all-zero valuations and the empty market.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.5.5, pp. 306–307, states existence of a
balanced outcome and gives the pair-balancing process. We obtain this perfect-assignment
form by choosing an optimizer and a fair cyclic schedule, treating the empty case separately. -/
theorem exists_balanced (W : I → I → ℝ) (pos : ∀ i j, 0 ≤ W i j) :
    ∃ (M : Equiv.Perm I) (p : I → ℝ), (∀ N : Equiv.Perm I, (∑ i, W i (N i)) ≤ ∑ i, W i (M i)) ∧
      Balanced (fun i j => W i (M j)) p := by
  classical
  obtain ⟨M, _, best⟩ :=
    exists_max_image univ (fun N : Equiv.Perm I => ∑ i, W i (N i)) univ_nonempty
  let V (i j : I) := W i (M j)
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨M, 0, fun N => by simp, ⟨fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨p, _, _, go⟩ :=
      from_lowest V (fun i j => pos i _) (fun N => best (N.trans M) (Finset.mem_univ _))
    let e := Fintype.equivFin I
    let s (n : ℕ) := e.symm ⟨n % Fintype.card I, Nat.mod_lt _ Fintype.card_pos⟩
    have fair (i : I) (n : ℕ) : ∃ m ≥ n, s m = i := by
      let k := Fintype.card I
      refine ⟨(e i).val + n * k, ?_, ?_⟩
      · have h := Nat.mul_le_mul_left n (show 1 ≤ k from Fintype.card_pos); omega
      · apply e.injective; apply Fin.ext; simp [s, k, Nat.mod_eq_of_lt]
    obtain ⟨_, q, _, l⟩ := go s fair
    exact ⟨M, q, fun N => best N (Finset.mem_univ _), l.1⟩

end MathlibExt.GameTheory.Matching.BalancedBargaining
