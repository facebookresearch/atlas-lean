/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.KelsoCrawford
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# The Kelso–Crawford salary-adjustment process ends in the core

In a Kelso–Crawford market with finitely many firms and workers, each firm starts at the lowest
salary of each of its grids. In each round every firm offers jobs, at its current salaries, to
its chosen hiring set; every worker holds an acceptable offer of greatest utility, if she has
one, and rejects the others; and every rejected firm moves to its next salary for that worker,
past the top of the grid a salary at which it no longer hires her. The process stops when no
offer is rejected.

## Main results

* `salaryAdjustment_isCore`: offers held in a round are repeated at the same salaries in the
  next; the process stops within `∑_{f, w} |S(f, w)|` rounds, whatever the workers' choices in
  ties; and it stops at an individually rational allocation in the core.

## Implementation notes

A state of the process is the level `p f w : ℕ` of each firm's salary for each worker: the
`p f w`-th smallest salary of `S(f, w)`, counting from `0`, or, from `|S(f, w)|` on, the firm's
top salary `topSalary`, which exceeds every feasible salary of the firm and every difference of
its gross products, so that its chosen hiring sets never contain a worker at that salary. The
rounds are a relation (`Step`), with a round for every choice of held offers (`IsHold`), so the
results cover every way the workers break ties; the firms' choices are the market's chosen hiring
sets. A held offer is repeated because the firm's other salaries can only rise: this is where the
gross-substitutes condition is used. The core argument follows Kelso and Crawford: a worker's
best offer never gets worse (`standing`), so a firm whose salary for a worker has passed a level
was rejected there by a worker who ends at least as well off; hence in a coalition that would make
all its members strictly better off, the firm's final salaries are at most the coalition's, and
its final hiring set, a profit maximizer at those salaries, earns at least as much as the
coalition.

The strict core is not reached in general: with two firms, one worker, salaries `0` and `1`, and
each firm hiring the worker exactly below salary `1`, the process can stop with the worker at the
first firm at salary `0`, which the second firm and the worker improve upon (see the tests).

## References

* A. S. Kelso, Jr. and V. P. Crawford, *Job matching, coalition formation, and gross
  substitutes*, Econometrica 50 (1982), 1483–1504, Sections 3 and 4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.KelsoCrawfordMarket

open Finset

variable {F W : Type*} (M : KelsoCrawfordMarket F W)

/-! ### Salary levels -/

section Levels

variable [Fintype W]

-- A bound `∑_A |y_f(A)|` on the absolute values of firm `f`'s gross products.
noncomputable def productBound (f : F) : ℝ :=
  ∑ A : Finset W, |M.product f A|

-- Firm `f`'s salary past the top of its grids: above all its feasible salaries and all
-- differences of its gross products.
noncomputable def topSalary (f : F) : ℝ :=
  2 * M.productBound f + ∑ w, ∑ x ∈ M.salaries f w, |x| + 1

-- The salary of level `k` of firm `f` for worker `w`: the `k`-th smallest salary of `S(f, w)`,
-- counting from `0`, or `f`'s top salary from `|S(f, w)|` on.
noncomputable def levelSalary (f : F) (w : W) (k : ℕ) : ℝ :=
  if h : k < (M.salaries f w).card then (M.salaries f w).orderEmbOfFin rfl ⟨k, h⟩
  else M.topSalary f

theorem productBound_nonneg (f : F) : 0 ≤ M.productBound f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem le_topSalary {f : F} {w : W} {x : ℝ} (hx : x ∈ M.salaries f w) : x < M.topSalary f := by
  have h1 : |x| ≤ ∑ x ∈ M.salaries f w, |x| :=
    single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x) hx
  have h2 : ∑ x ∈ M.salaries f w, |x| ≤ ∑ w, ∑ x ∈ M.salaries f w, |x| :=
    single_le_sum (f := fun w => ∑ x ∈ M.salaries f w, |x|)
      (fun w _ => sum_nonneg fun x _ => abs_nonneg x) (mem_univ w)
  have h3 := M.productBound_nonneg f
  have h4 := le_abs_self x
  unfold topSalary
  linarith

theorem levelSalary_of_lt {f : F} {w : W} {k : ℕ} (hk : k < (M.salaries f w).card) :
    M.levelSalary f w k = (M.salaries f w).orderEmbOfFin rfl ⟨k, hk⟩ := by
  simp only [levelSalary, hk, ↓reduceDIte]

theorem levelSalary_mem {f : F} {w : W} {k : ℕ} (hk : k < (M.salaries f w).card) :
    M.levelSalary f w k ∈ M.salaries f w := by
  rw [M.levelSalary_of_lt hk]
  exact orderEmbOfFin_mem _ _ _

theorem levelSalary_of_le {f : F} {w : W} {k : ℕ} (hk : (M.salaries f w).card ≤ k) :
    M.levelSalary f w k = M.topSalary f := by
  simp only [levelSalary, not_lt.2 hk, ↓reduceDIte]

theorem levelSalary_mono (f : F) (w : W) : Monotone (M.levelSalary f w) := by
  intro k l hkl
  by_cases hl : l < (M.salaries f w).card
  · have hk : k < (M.salaries f w).card := lt_of_le_of_lt hkl hl
    rw [M.levelSalary_of_lt hk, M.levelSalary_of_lt hl]
    exact ((M.salaries f w).orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 hkl)
  · rw [M.levelSalary_of_le (not_lt.1 hl)]
    by_cases hk : k < (M.salaries f w).card
    · exact (M.le_topSalary (M.levelSalary_mem hk)).le
    · rw [M.levelSalary_of_le (not_lt.1 hk)]

-- Every feasible salary is the salary of some level within the grid.
theorem exists_levelSalary_eq {f : F} {w : W} {x : ℝ} (hx : x ∈ M.salaries f w) :
    ∃ j < (M.salaries f w).card, M.levelSalary f w j = x := by
  have : x ∈ Set.range ((M.salaries f w).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hx
  obtain ⟨⟨j, hj⟩, hjx⟩ := this
  exact ⟨j, hj, by rw [M.levelSalary_of_lt hj]; exact hjx⟩

-- A firm hires no worker at its top salary or above.
theorem notMem_choice {f : F} {s : W → ℝ} {w : W} (hs : M.topSalary f ≤ s w) :
    w ∉ M.choice f s := by
  classical
  intro hw
  have hmax := M.choice_mem_demand f s ((M.choice f s).erase w)
  rw [← sum_erase_add _ _ hw] at hmax
  have h1 : |M.product f (M.choice f s)| ≤ M.productBound f :=
    single_le_sum (f := fun A => |M.product f A|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have h2 : |M.product f ((M.choice f s).erase w)| ≤ M.productBound f :=
    single_le_sum (f := fun A => |M.product f A|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have h3 := le_abs_self (M.product f (M.choice f s))
  have h4 := neg_abs_le (M.product f ((M.choice f s).erase w))
  have h5 : M.topSalary f = 2 * M.productBound f + ∑ w, ∑ x ∈ M.salaries f w, |x| + 1 := rfl
  have h6 : 0 ≤ ∑ w, ∑ x ∈ M.salaries f w, |x| :=
    sum_nonneg fun w _ => sum_nonneg fun x _ => abs_nonneg x
  linarith

end Levels

/-! ### The process -/

section Process

variable [Fintype F] [Fintype W] [DecidableEq F] [DecidableEq W]

-- Firm `f`'s salary vector at the state `p`.
noncomputable def salaryVector (p : F → W → ℕ) (f : F) : W → ℝ :=
  fun w => M.levelSalary f w (p f w)

-- The firms offering worker `w` a job at the state `p`: those whose chosen hiring set at their
-- salary vector contains `w`.
noncomputable def offerers (p : F → W → ℕ) (w : W) : Finset F :=
  univ.filter fun f => w ∈ M.choice f (M.salaryVector p f)

-- The offers worker `w` finds acceptable at the state `p`: those giving her at least her utility
-- of unemployment.
noncomputable def acceptable (p : F → W → ℕ) (w : W) : Finset F :=
  (M.offerers p w).filter fun f => M.reservation w ≤ M.utility w f (M.salaryVector p f w)

-- `h` holds offers validly at the state `p`: each worker holds an acceptable offer of greatest
-- utility, or none if no offer is acceptable to her.
def IsHold (p : F → W → ℕ) (h : W → Option F) : Prop :=
  ∀ w, (h w = none ∧ M.acceptable p w = ∅) ∨
    ∃ f, h w = some f ∧ f ∈ M.acceptable p w ∧
      ∀ g ∈ M.acceptable p w,
        M.utility w g (M.salaryVector p g w) ≤ M.utility w f (M.salaryVector p f w)

-- The state after a round from `p` with the held offers `h`: every rejected firm, one offering a
-- worker a job that she does not hold, moves to its next level for her.
noncomputable def next (p : F → W → ℕ) (h : W → Option F) : F → W → ℕ :=
  fun f w => if f ∈ M.offerers p w ∧ h w ≠ some f then p f w + 1 else p f w

-- The process stops at the state `p` when no offer is rejected: every worker has at most one
-- offer, and that offer, if any, is acceptable.
def IsStopped (p : F → W → ℕ) : Prop :=
  ∀ w, M.offerers p w = M.acceptable p w ∧ (M.offerers p w).card ≤ 1

-- A round of the process from the state `p` to `p'`, at a state where it does not stop.
def Step (p p' : F → W → ℕ) : Prop :=
  ¬ M.IsStopped p ∧ ∃ h, M.IsHold p h ∧ p' = M.next p h

-- `p` is the state after `n` rounds from the initial state, every firm at level `0`.
inductive Reachable : ℕ → (F → W → ℕ) → Prop
  | zero : Reachable 0 0
  | step {n : ℕ} {p p' : F → W → ℕ} : Reachable n p → M.Step p p' → Reachable (n + 1) p'

-- The assignment at the state `p`: each worker goes to a firm offering her a job, if any.
noncomputable def stoppedAssignment (p : F → W → ℕ) (w : W) : Option F :=
  if h : (M.offerers p w).Nonempty then some h.choose else none

-- The salaries at the state `p`: each assigned worker gets her firm's salary for her.
noncomputable def stoppedSalaries (p : F → W → ℕ) (w : W) : ℝ :=
  (M.stoppedAssignment p w).elim 0 fun f => M.salaryVector p f w

-- Worker `w`'s best prospect at the state `p`: the greatest of her utility of unemployment and
-- the utilities of her offers.
noncomputable def standing (p : F → W → ℕ) (w : W) : ℝ :=
  (M.offerers p w).fold max (M.reservation w) fun f => M.utility w f (M.salaryVector p f w)

omit [DecidableEq F] in
theorem lt_card_of_mem_offerers {p : F → W → ℕ} {w : W} {f : F} (hf : f ∈ M.offerers p w) :
    p f w < (M.salaries f w).card := by
  by_contra h
  have hw : w ∈ M.choice f (M.salaryVector p f) := (mem_filter.1 hf).2
  exact M.notMem_choice (s := M.salaryVector p f) (w := w)
    (le_of_eq (M.levelSalary_of_le (not_lt.1 h)).symm) hw

omit [Fintype F] [DecidableEq F] [DecidableEq W] in
theorem salaryVector_mono {p p' : F → W → ℕ} (hp : p ≤ p') (f : F) :
    M.salaryVector p f ≤ M.salaryVector p' f :=
  fun w => M.levelSalary_mono f w (hp f w)

theorem le_next (p : F → W → ℕ) (h : W → Option F) : p ≤ M.next p h := by
  intro f w
  change p f w ≤ if f ∈ M.offerers p w ∧ h w ≠ some f then p f w + 1 else p f w
  split_ifs <;> omega

omit [DecidableEq F] in
theorem utility_le_standing {p : F → W → ℕ} {w : W} {f : F} (hf : f ∈ M.offerers p w) :
    M.utility w f (M.salaryVector p f w) ≤ M.standing p w :=
  (le_fold_max _).2 (Or.inr ⟨f, hf, le_rfl⟩)

omit [DecidableEq F] in
theorem reservation_le_standing (p : F → W → ℕ) (w : W) : M.reservation w ≤ M.standing p w :=
  (le_fold_max _).2 (Or.inl le_rfl)

-- A held offer is repeated in the next round at the same salary: the firm's other salaries can
-- only have risen, and gross substitutes keeps the worker in its chosen hiring set.
theorem mem_offerers_next {p : F → W → ℕ} {h : W → Option F} {w : W} {f : F}
    (hf : f ∈ M.offerers p w) (hh : h w = some f) :
    f ∈ M.offerers (M.next p h) w ∧ M.salaryVector (M.next p h) f w = M.salaryVector p f w := by
  have heq : M.next p h f w = p f w := by
    simp [next, hh]
  have hsal : M.salaryVector (M.next p h) f w = M.salaryVector p f w := by
    simp only [salaryVector, heq]
  refine ⟨?_, hsal⟩
  exact mem_filter.2 ⟨mem_univ f, M.grossSubstitutes f _ _ (M.salaryVector_mono (M.le_next p h) f)
    w (mem_filter.1 hf).2 hsal.symm⟩

omit [DecidableEq F] in
theorem exists_isHold (p : F → W → ℕ) : ∃ h, M.IsHold p h := by
  classical
  have key : ∀ w, ∃ o : Option F, (o = none ∧ M.acceptable p w = ∅) ∨
      ∃ f, o = some f ∧ f ∈ M.acceptable p w ∧ ∀ g ∈ M.acceptable p w,
        M.utility w g (M.salaryVector p g w) ≤ M.utility w f (M.salaryVector p f w) := by
    intro w
    rcases (M.acceptable p w).eq_empty_or_nonempty with he | hne
    · exact ⟨none, Or.inl ⟨rfl, he⟩⟩
    · obtain ⟨f, hf, hmax⟩ := exists_max_image (M.acceptable p w)
        (fun g => M.utility w g (M.salaryVector p g w)) hne
      exact ⟨some f, Or.inr ⟨f, rfl, hf, hmax⟩⟩
  choose h hh using key
  exact ⟨h, hh⟩

-- A worker's best prospect never gets worse from one round to the next.
theorem standing_le_next {p : F → W → ℕ} {h : W → Option F} (hh : M.IsHold p h) (w : W) :
    M.standing p w ≤ M.standing (M.next p h) w := by
  refine (fold_max_le _).2 ⟨M.reservation_le_standing _ w, fun g hg => ?_⟩
  by_cases hacc : M.reservation w ≤ M.utility w g (M.salaryVector p g w)
  · have hgacc : g ∈ M.acceptable p w := mem_filter.2 ⟨hg, hacc⟩
    rcases hh w with ⟨-, he⟩ | ⟨f, hfw, hf, hmax⟩
    · simp [he] at hgacc
    · have hfo : f ∈ M.offerers p w := (mem_filter.1 hf).1
      obtain ⟨hnext, hsal⟩ := M.mem_offerers_next hfo hfw
      calc M.utility w g (M.salaryVector p g w) ≤ M.utility w f (M.salaryVector p f w) :=
            hmax g hgacc
        _ = M.utility w f (M.salaryVector (M.next p h) f w) := by rw [hsal]
        _ ≤ M.standing (M.next p h) w := M.utility_le_standing hnext
  · exact (le_of_lt (not_le.1 hacc)).trans (M.reservation_le_standing _ w)

-- At a state where the process does not stop, every choice of held offers rejects some offer.
omit [DecidableEq F] in
theorem exists_rejected {p : F → W → ℕ} {h : W → Option F} (hh : M.IsHold p h)
    (hp : ¬ M.IsStopped p) : ∃ f w, f ∈ M.offerers p w ∧ h w ≠ some f := by
  by_contra hno
  push Not at hno
  apply hp
  intro w
  have hacc : M.offerers p w = M.acceptable p w := by
    refine Subset.antisymm (fun f hf => ?_) (filter_subset _ _)
    have := hno f w hf
    rcases hh w with ⟨hn, -⟩ | ⟨g, hg, hga, -⟩
    · rw [hn] at this
      exact absurd this (by simp)
    · rw [hg] at this
      cases this
      exact hga
  refine ⟨hacc, card_le_one.2 fun f hf g hg => ?_⟩
  have h1 := hno f w hf
  have h2 := hno g w hg
  rw [h1] at h2
  exact Option.some_injective _ h2

theorem sum_next_ge {p : F → W → ℕ} {h : W → Option F} (hh : M.IsHold p h)
    (hp : ¬ M.IsStopped p) :
    ∑ f, ∑ w, p f w + 1 ≤ ∑ f, ∑ w, M.next p h f w := by
  obtain ⟨f₀, w₀, hf₀, hw₀⟩ := M.exists_rejected hh hp
  have hle : ∀ f w, p f w ≤ M.next p h f w := fun f w => M.le_next p h f w
  have hlt : p f₀ w₀ + 1 ≤ M.next p h f₀ w₀ := by
    simp [next, hf₀, hw₀]
  have hrow : ∑ w, p f₀ w + 1 ≤ ∑ w, M.next p h f₀ w := by
    rw [← sum_erase_add _ _ (mem_univ w₀), ← sum_erase_add _ _ (mem_univ w₀)]
    have := sum_le_sum fun w (_ : w ∈ univ.erase w₀) => hle f₀ w
    omega
  rw [← sum_erase_add _ _ (mem_univ f₀), ← sum_erase_add _ _ (mem_univ f₀)]
  have := sum_le_sum fun f (_ : f ∈ univ.erase f₀) => sum_le_sum fun w (_ : w ∈ univ) => hle f w
  omega

/-! ### Invariants of the reachable states -/

-- Firms never pass the top of a grid by more than one level.
variable {M} in
theorem Reachable.le_card {n : ℕ} {p : F → W → ℕ} (hp : M.Reachable n p) (f : F) (w : W) :
    p f w ≤ (M.salaries f w).card := by
  induction hp with
  | zero => exact Nat.zero_le _
  | @step n p p' _ hstep ih =>
    obtain ⟨-, h, -, rfl⟩ := hstep
    change (if f ∈ M.offerers p w ∧ h w ≠ some f then p f w + 1 else p f w) ≤ _
    split_ifs with hrej
    · exact M.lt_card_of_mem_offerers hrej.1
    · exact ih

variable {M} in
theorem Reachable.le_sum {n : ℕ} {p : F → W → ℕ} (hp : M.Reachable n p) :
    n ≤ ∑ f, ∑ w, p f w := by
  induction hp with
  | zero => exact Nat.zero_le _
  | @step n p p' _ hstep ih =>
    obtain ⟨hns, h, hh, rfl⟩ := hstep
    have := M.sum_next_ge hh hns
    omega

-- A firm whose salary for a worker has passed a level offered her that level and was rejected:
-- her best prospect then, and so ever after, is at least that offer's utility.
variable {M} in
theorem Reachable.utility_le_standing {n : ℕ} {p : F → W → ℕ} (hp : M.Reachable n p) {f : F}
    {w : W} {k : ℕ} (hk : k < p f w) :
    M.utility w f (M.levelSalary f w k) ≤ M.standing p w := by
  induction hp generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | @step n p p' _ hstep ih =>
    obtain ⟨-, h, hh, rfl⟩ := hstep
    refine le_trans ?_ (M.standing_le_next hh w)
    by_cases hkp : k < p f w
    · exact ih hkp
    · have hrej : f ∈ M.offerers p w ∧ h w ≠ some f := by
        by_contra hno
        have : M.next p h f w = p f w := by
          change (if f ∈ M.offerers p w ∧ h w ≠ some f then p f w + 1 else p f w) = p f w
          simp only [hno, ↓reduceIte]
        omega
      have hk' : k = p f w := by
        have : M.next p h f w = p f w + 1 := by
          change (if f ∈ M.offerers p w ∧ h w ≠ some f then p f w + 1 else p f w) = p f w + 1
          simp only [hrej, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        omega
      subst hk'
      exact M.utility_le_standing hrej.1

/-! ### The stopped allocation -/

omit [DecidableEq F] in
theorem stoppedAssignment_eq_some_iff {p : F → W → ℕ} (hp : M.IsStopped p) {w : W} {f : F} :
    M.stoppedAssignment p w = some f ↔ f ∈ M.offerers p w := by
  unfold stoppedAssignment
  split_ifs with hne
  · have hc := hne.choose_spec
    constructor
    · intro hf
      cases hf
      exact hc
    · intro hf
      exact congrArg some (card_le_one.1 (hp w).2 _ hc _ hf)
  · constructor
    · intro hf
      cases hf
    · intro hf
      exact absurd ⟨f, hf⟩ hne

omit [DecidableEq F] in
theorem stoppedAssignment_eq_none_iff {p : F → W → ℕ} {w : W} :
    M.stoppedAssignment p w = none ↔ M.offerers p w = ∅ := by
  unfold stoppedAssignment
  split_ifs with hne
  · simp only [false_iff]
    exact hne.ne_empty
  · simp only [true_iff]
    exact not_nonempty_iff_eq_empty.1 hne

theorem hired_stoppedAssignment {p : F → W → ℕ} (hp : M.IsStopped p) (f : F) :
    hired (M.stoppedAssignment p) f = M.choice f (M.salaryVector p f) := by
  ext w
  simp only [hired, mem_filter, mem_univ, true_and, M.stoppedAssignment_eq_some_iff hp, offerers]

omit [DecidableEq F] in
theorem stoppedSalaries_eq {p : F → W → ℕ} (hp : M.IsStopped p) {w : W} {f : F}
    (hf : f ∈ M.offerers p w) : M.stoppedSalaries p w = M.salaryVector p f w := by
  simp [stoppedSalaries, (M.stoppedAssignment_eq_some_iff hp).2 hf]

theorem profit_stopped {p : F → W → ℕ} (hp : M.IsStopped p) (f : F) :
    M.profit (M.stoppedAssignment p) (M.stoppedSalaries p) f =
      M.product f (M.choice f (M.salaryVector p f)) -
        ∑ w ∈ M.choice f (M.salaryVector p f), M.salaryVector p f w := by
  unfold profit
  rw [M.hired_stoppedAssignment hp]
  refine congrArg _ (sum_congr rfl fun w hw => M.stoppedSalaries_eq hp ?_)
  exact mem_filter.2 ⟨mem_univ f, hw⟩

omit [DecidableEq F] in
theorem payoff_stopped {p : F → W → ℕ} (hp : M.IsStopped p) (w : W) :
    M.payoff (M.stoppedAssignment p) (M.stoppedSalaries p) w = M.standing p w := by
  rcases (M.offerers p w).eq_empty_or_nonempty with he | ⟨f, hf⟩
  · have hn := (M.stoppedAssignment_eq_none_iff (p := p) (w := w)).2 he
    simp [payoff, hn, standing, he]
  · have hs := (M.stoppedAssignment_eq_some_iff hp).2 hf
    have hone : M.offerers p w = {f} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hf, fun g hg => card_le_one.1 (hp w).2 _ hg _ hf⟩
    have hacc : f ∈ M.acceptable p w := (hp w).1 ▸ hf
    have hres := (mem_filter.1 hacc).2
    simp only [payoff, hs, Option.elim, M.stoppedSalaries_eq hp hf, standing, hone, fold_singleton]
    exact (max_eq_left hres).symm

theorem isIndividuallyRational_stopped {p : F → W → ℕ} (hp : M.IsStopped p) :
    M.IsIndividuallyRational (M.stoppedAssignment p) (M.stoppedSalaries p) := by
  refine ⟨fun w f hf => ?_, fun f => ?_⟩
  · have hfo := (M.stoppedAssignment_eq_some_iff hp).1 hf
    have hacc : f ∈ M.acceptable p w := (hp w).1 ▸ hfo
    rw [M.stoppedSalaries_eq hp hfo]
    exact ⟨M.levelSalary_mem (M.lt_card_of_mem_offerers hfo), (mem_filter.1 hacc).2⟩
  · rw [M.profit_stopped hp]
    have := M.choice_mem_demand f (M.salaryVector p f) ∅
    simpa using this

variable {M} in
theorem Reachable.isCore {n : ℕ} {p : F → W → ℕ} (hr : M.Reachable n p) (hp : M.IsStopped p) :
    M.IsCore (M.stoppedAssignment p) (M.stoppedSalaries p) := by
  refine ⟨M.isIndividuallyRational_stopped hp, ?_⟩
  rintro ⟨f, A, r, hr_mem, hw, hf⟩
  -- the firm's final salaries for the coalition's workers are at most the coalition's salaries
  have hle : ∀ w ∈ A, M.salaryVector p f w ≤ r w := by
    intro w hwA
    obtain ⟨j, hj, hjr⟩ := M.exists_levelSalary_eq (hr_mem w hwA)
    have hpj : p f w ≤ j := by
      by_contra hlt
      have h1 := hr.utility_le_standing (not_le.1 hlt)
      rw [hjr, ← M.payoff_stopped hp w] at h1
      exact absurd (hw w hwA) (not_lt.2 h1)
    rw [← hjr]
    exact M.levelSalary_mono f w hpj
  have hmax := M.choice_mem_demand f (M.salaryVector p f) A
  rw [M.profit_stopped hp] at hf
  have hsum : ∑ w ∈ A, M.salaryVector p f w ≤ ∑ w ∈ A, r w := sum_le_sum hle
  linarith

/-! ### The theorem -/

/-- **The Kelso–Crawford salary-adjustment process ends in the core.** Consider a Kelso–Crawford
market with finitely many firms and workers. In the salary-adjustment process each firm $f$ has,
for each worker $w$, a salary level, initially $0$; level $k$ is the $k$-th smallest salary of
$S(f,w)$ counting from $0$, and from $\lvert S(f,w)\rvert$ on a salary above all of $f$'s feasible
salaries and all differences of its gross products, at which $f$ never hires. In each round every
firm offers jobs, at the salaries of its levels, to its chosen hiring set at those salaries; every
worker holds an offer of greatest utility among those giving her at least her utility of
unemployment, if there is one (any one, in a tie), and rejects her other offers; and every
rejected firm moves to the next level for that worker. The process stops when no offer is
rejected, that is, when every worker has at most one offer and that offer, if any, is acceptable
to her; it then assigns each worker to the firm offering her a job, if any, at that firm's salary.
Then:
1. an offer held in a round is made again in the next round, at the same salary;
2. the process stops within $\sum_{f\in F}\sum_{w\in W}\lvert S(f,w)\rvert$ rounds, however the
   workers break ties, and until it stops it can always go on;
3. it stops at an individually rational allocation in the core.

Source: A. S. Kelso, Jr. and V. P. Crawford, "Job matching, coalition formation, and gross
substitutes", Econometrica 50(6) (1982), 1483–1504 (read in the copy of the published article posted
on Crawford's website), Section 4 (from p. 1489), Theorem 1 with Lemmas 1–4, for their process R1–R5
of Section 3 (pp. 1488–1489), which starts every salary at the one $\sigma_{ij}$ that makes the
worker indifferent to unemployment and raises it by integer steps, in a market with finitely many
workers and firms and integer salaries satisfying (MP), (NFL) and (GS) on all profit maximizers,
where every worker ends employed; derived here: the forms of items 1–3 for the model here, with
finite salary grids, unemployment and the chosen hiring sets, and the bound on the number of rounds.
-/
theorem salaryAdjustment_isCore :
    (∀ n p, M.Reachable n p → ∀ h, M.IsHold p h → ∀ w f, h w = some f →
      f ∈ M.offerers (M.next p h) w ∧ M.salaryVector (M.next p h) f w = M.salaryVector p f w) ∧
    (∀ n p, M.Reachable n p → n ≤ ∑ f, ∑ w, (M.salaries f w).card) ∧
    (∀ n p, M.Reachable n p → ¬ M.IsStopped p → ∃ p', M.Step p p') ∧
    (∃ n p, M.Reachable n p ∧ M.IsStopped p) ∧
    ∀ n p, M.Reachable n p → M.IsStopped p →
      M.IsCore (M.stoppedAssignment p) (M.stoppedSalaries p) := by
  have hbound : ∀ n p, M.Reachable n p → n ≤ ∑ f, ∑ w, (M.salaries f w).card := by
    intro n p hp
    exact hp.le_sum.trans (sum_le_sum fun f _ => sum_le_sum fun w _ => hp.le_card f w)
  have hcont : ∀ n p, M.Reachable n p → ¬ M.IsStopped p → ∃ p', M.Step p p' := by
    intro n p _ hns
    obtain ⟨h, hh⟩ := M.exists_isHold p
    exact ⟨M.next p h, hns, h, hh, rfl⟩
  refine ⟨fun n p _ h hh w f hf => ?_, hbound, hcont, ?_, fun n p hr hp => hr.isCore hp⟩
  · rcases hh w with ⟨hn, -⟩ | ⟨g, hg, hga, -⟩
    · rw [hn] at hf
      cases hf
    · rw [hg] at hf
      cases hf
      exact M.mem_offerers_next (mem_filter.1 hga).1 hg
  · -- run the process until it stops, by induction on the rounds left before the bound
    suffices key : ∀ m n p, M.Reachable n p → ∑ f, ∑ w, (M.salaries f w).card - n = m →
        ∃ n p, M.Reachable n p ∧ M.IsStopped p from key _ 0 0 Reachable.zero rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n p hp hm
      by_cases hs : M.IsStopped p
      · exact ⟨n, p, hp, hs⟩
      · obtain ⟨p', hstep⟩ := hcont n p hp hs
        have hp' := Reachable.step hp hstep
        have hb := hbound _ _ hp'
        exact ih _ (by omega) (n + 1) p' hp' rfl

end Process

end MathlibExt.GameTheory.Matching.KelsoCrawfordMarket
