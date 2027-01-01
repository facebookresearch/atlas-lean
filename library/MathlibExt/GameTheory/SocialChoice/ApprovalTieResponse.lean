/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Approval best responses when the winning tie is drawn uniformly -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ApprovalTieResponse

open Finset

/-- **Utility of the winning approval tie.** In a finite candidate election, with all other
approval ballots fixed, let $L$ be the nonempty group of current leaders and $F$ the
candidates one approval behind.
A new ballot can approve any subsets $S⊆L$ and $T⊆F$; candidates further back are
irrelevant. If $S$ is nonempty, it is the winning tie. Otherwise all leaders and the
approved fringe candidates tie. Under a uniform draw the voter's utility is their mean,
using utilities $u,v$ on the two groups. The groups need not be the same size.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, describes approval counts.
The uniform-tie single-ballot payoff is defined here. -/
def payoff {L F : Type*} [Fintype L] (u : L → ℝ) (v : F → ℝ) (S : Finset L) (T : Finset F) :=
  if S.Nonempty then (∑ i ∈ S, u i) / (S.card : ℝ) else
    ((∑ i, u i)+∑ j ∈ T, v j) / ((Fintype.card L : ℝ) + T.card)

private theorem average_eq {F : Type*} (v : F → ℝ) (A n r : ℝ) (pos : 0 < n) (T : Finset F) :
    (A+∑ j ∈ T, v j) / (n + T.card)=r ↔ A + (∑ j ∈ T, (v j - r))=n * r := by
  have denom : 0 < n + (T.card : ℝ) := add_pos_of_pos_of_nonneg pos (Nat.cast_nonneg _)
  rw [div_eq_iff denom.ne', sum_sub_distrib, sum_const, nsmul_eq_mul]
  constructor <;> intro eq <;> linarith

/-- **Cutoff ballot versus a favorite leader.** For finite $L≠∅$ and finite $F$, the best
single-ballot utility is the larger of the highest current leader utility and the unique $r$ solving
$|L|r=\sum_{i\in L}u_i+\sum_{j\in F}\max(0,v_j-r)$. For the branch approving no current
leader, attaining $r$ requires approving every fringe candidate worth more than $r$ and
none worth less; exact equals can be chosen arbitrarily. In the other branch a singleton
approval of a favorite leader attains the largest leader utility. The fringe may be empty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, discusses approval voting.
The utility cutoff and optimal response under uniform ties are proved here. -/
theorem best {L F : Type*} [Fintype L] [Nonempty L] [Fintype F] (u : L → ℝ) (v : F → ℝ) :
    let A := ∑ i, u i; let n : ℝ := Fintype.card L
    let high := univ.sup' univ_nonempty u
    let equation := fun r : ℝ => n * r=A+∑ j, max 0 (v j - r)
    ∃ r, equation r ∧ (∀ z, equation z → z=r) ∧
      IsGreatest {w : ℝ | ∃ S T, payoff u v S T=w} (max high r) ∧
      ∀ T, payoff u v ∅ T=r ↔ (∀ j ∈ T, r ≤ v j) ∧ (∀ j ∉ T, v j ≤ r) := by
  classical
  intro A n high equation
  have pos : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := L))
  let f := fun T : Finset F => (A+∑ j ∈ T, v j) / (n + T.card)
  obtain ⟨P, _, top⟩ := exists_max_image (univ : Finset (Finset F)) f univ_nonempty
  let r := f P; have opt T : f T ≤ r := top T (mem_univ _)
  let H := univ.filter fun j => r < v j
  have resid T : A + (∑ j ∈ T, (v j - r)) ≤ n * r := by
    have h := (div_le_iff₀ (by positivity : 0 < n + (T.card : ℝ))).1 (opt T)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; linarith
  have exactP : A + (∑ j ∈ P, (v j - r))=n * r := by
    have h : r * (n + P.card)=A+∑ j ∈ P, v j := div_mul_cancel₀ _ (by positivity)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; linarith
  have positivePart : (∑ j ∈ H, (v j - r))=∑ j, max 0 (v j - r) := by
    dsimp [H]; rw [sum_filter]; apply sum_congr rfl; intro j _; split_ifs <;> grind
  have gap T : (∑ j, max 0 (v j - r)) - (∑ j ∈ T, (v j - r)) =
      ∑ j, if j ∈ T then max 0 (r - v j) else max 0 (v j - r) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ T) (fun j => max 0 (v j - r))]
    rw [sum_ite]; simp only [filter_mem_eq_inter, univ_inter]
    rw [add_sub_right_comm,← sum_sub_distrib]
    congr 1; apply sum_congr rfl; intro j _; grind
  have nonneg (T : Finset F) j : 0 ≤ (if j ∈ T then max 0 (r - v j) else max 0 (v j - r)) := by
    split_ifs <;> exact le_max_left ..
  have eqr : equation r := by
    have upper := resid H; rw [positivePart] at upper; have low := gap P
    linarith only [upper, exactP, low, sum_nonneg (s := univ) fun j _ => nonneg P j]
  have unique z (e : equation z) : z=r := by
    change n * z=A + _ at e; change n * r=A + _ at eqr
    have dec (x y : ℝ) (le : x ≤ y) : (∑ j, max 0 (v j - y)) ≤ ∑ j, max 0 (v j - x) :=
      sum_le_sum fun j _ => max_le_max_left _ (by linarith)
    rcases lt_trichotomy z r with h | h|h
    · linarith [mul_lt_mul_of_pos_left h pos, dec z r h.le]
    · exact h
    · linarith [mul_lt_mul_of_pos_left h pos, dec r z h.le]
  obtain ⟨i, _, best⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty u
  have choice (S : Finset L) (T : Finset F) : payoff u v S T ≤ max high r := by
    dsimp [payoff]; split_ifs with h
    · apply le_trans _ (le_max_left ..); apply (div_le_iff₀ (by exact_mod_cast h.card_pos)).2
      have le := sum_le_sum (s := S) fun i _ => le_sup' u (mem_univ i)
      change (∑ i ∈ S, u i) ≤ ∑ _i ∈ S, high at le
      rw [sum_const, nsmul_eq_mul, mul_comm] at le; exact le
    · exact (opt T).trans (le_max_right ..)
  refine ⟨r, eqr, unique,⟨?_, ?_⟩, ?_⟩
  · rcases le_total high r with h | h
    · exact ⟨∅, P, by simp [payoff, max_eq_right h, r, f, A, n]⟩
    · exact ⟨{i},∅, by rw [max_eq_left h]; simp [payoff, high, best]⟩
  · rintro _ ⟨S, T, rfl⟩; exact choice S T
  · intro T; have fmean : payoff u v ∅ T=r ↔ A + (∑ j ∈ T, (v j - r))=n * r := by
      simp only [payoff, Finset.not_nonempty_empty, ite_false]
      exact average_eq v A n r pos T
    rw [fmean]; have h := gap T; change n * r=A + _ at eqr
    constructor
    · intro eq; have z : (∑ j, if j ∈ T then max 0 (r - v j) else max 0 (v j - r))=0 := by
        linarith only [eq, eqr, h]
      have each := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg T j)).1 z
      constructor
      · intro j hj; have val := each j (mem_univ _); rw [ite_eq_left hj] at val
        linarith [le_max_right 0 (r - v j)]
      · intro j hj; have val := each j (mem_univ _); rw [ite_eq_right hj] at val
        linarith [le_max_right 0 (v j - r)]
    · rintro ⟨inside, out⟩
      have zero (j) : (if j ∈ T then max 0 (r - v j) else max 0 (v j - r))=0 := by
        split_ifs with hj
        · exact max_eq_left (sub_nonpos.mpr (inside j hj))
        · exact max_eq_left (sub_nonpos.mpr (out j hj))
      simp_rw [zero, sum_const_zero] at h; linarith

end MathlibExt.GameTheory.ApprovalTieResponse
