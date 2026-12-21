/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SymmetricZeroSumGame
import Mathlib.Tactic

/-!
# Pure saddle points of symmetric zero-sum matrices

The matrix stores the row player's utility rather than its payment. Accordingly its negative
is the transfer matrix used by the row-minimizing saddle and solution predicates.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SkewPureSaddles

open Finset Matrix Convexity

variable {X : Type*}

private theorem skew {A : Matrix X X ℝ} (h : Aᵀ = -A) (i j : X) : A j i = -A i j :=
  congrFun (congrFun h i) j

private theorem diag {A : Matrix X X ℝ} (h : Aᵀ = -A) (i : X) : A i i = 0 := by
  linarith only [skew h i i]

/-- **Pure saddle pairs are exactly pairs of unbeaten actions.**
Let two players have the same action set and opposite real utilities, with skew-symmetric
row payoff $A$. A pure pair $(r,c)$ is a saddle if the row cannot improve by changing $r$ and
the column cannot improve by changing $c$. This holds exactly when both $r$ and $c$, used as
row actions, obtain at least zero against every pure action. In particular distinct actions
may form a saddle pair. The saddle predicate uses $-A$, the row player's payment.

Source: Duersch, Oechssler and Schipper, [arXiv:1003.4277v1](https://arxiv.org/pdf/1003.4277v1),
22 March 2010, §2, Definition 1, Remark 1 and Theorem 1. The explicit product description,
without a finiteness hypothesis, is proved here. -/
theorem saddle_iff_unbeaten {A : Matrix X X ℝ} (h : Aᵀ = -A) (r c : X) :
    IsSaddlePointOn Set.univ Set.univ (-A) r c ↔
      (∀ j, 0 ≤ A r j) ∧ (∀ j, 0 ≤ A c j) := by
  constructor
  · intro s
    constructor
    · intro j; have t := s c trivial j trivial
      change -A r j ≤ -A c c at t; rw [diag h] at t; linarith
    · intro i; have t := s i trivial r trivial
      change -A r r ≤ -A i c at t; rw [diag h,skew h c i] at t; linarith
  · rintro ⟨row,col⟩ i _ j _; change -A r j ≤ -A i c
    rw [skew h c i]; linarith [row j,col i]

/-- **The rock-paper-scissors obstruction to a pure saddle.**
In a two-player zero-sum game on a common set of pure actions with real skew-symmetric row
payoff $A$, a pure saddle exists if and only if it is false that every column admits a
strictly positive entry. When a pure saddle exists, the players can both use the same action
and obtain zero. The transfer matrix for the row-minimizing saddle predicate is $-A$.

Source: Duersch, Oechssler and Schipper, [arXiv:1003.4277v1](https://arxiv.org/pdf/1003.4277v1),
22 March 2010, §2, Definition 2, Remark 1 and Theorem 1, pp. 4–5 (finite games). The absence
of a finiteness requirement in this equivalence is proved here. -/
theorem exists_saddle_iff {A : Matrix X X ℝ} (h : Aᵀ = -A) :
    ((∃ r c, IsSaddlePointOn Set.univ Set.univ (-A) r c) ↔ ¬∀ c, ∃ r, 0 < A r c) ∧
    ((∃ r c, IsSaddlePointOn Set.univ Set.univ (-A) r c) ↔
      ∃ z, A z z = 0 ∧ IsSaddlePointOn Set.univ Set.univ (-A) z z) := by
  classical
  constructor
  · constructor
    · rintro ⟨r,c,s⟩ all
      obtain ⟨i,hi⟩ := all r
      linarith [(saddle_iff_unbeaten h r c).mp s |>.1 i,skew h i r]
    · intro no; push Not at no; obtain ⟨c,hc⟩ := no
      have hh i : 0 ≤ A c i := by linarith [hc i,skew h i c]
      exact ⟨c,c,(saddle_iff_unbeaten h c c).mpr ⟨hh,hh⟩⟩
  · constructor
    · rintro ⟨r,c,s⟩; have hh := ((saddle_iff_unbeaten h r c).mp s).1
      exact ⟨r,diag h r,(saddle_iff_unbeaten h r r).mpr ⟨hh,hh⟩⟩
    · rintro ⟨z,_,hz⟩; exact ⟨z,z,hz⟩

/-- **Single-peaked columns in a common action order.**
Fix a linearly ordered set of pure actions for both players and a real row-payoff matrix.
In each column there must be an action at which the entries switch from weakly increasing
to weakly decreasing as the row index increases. A flat region of maximal payoff is allowed;
the column peaks need not be the same action.

Source: Duersch, Oechssler and Schipper, [arXiv:1003.4277v1](https://arxiv.org/pdf/1003.4277v1),
22 March 2010, §2, Definition 3, pp. 5–6. Their finite enumeration is expressed using a
linear order, without indexing assumptions in the predicate. -/
def SinglePeakedColumns [LinearOrder X] (A : Matrix X X ℝ) : Prop :=
  ∀ c, ∃ p, MonotoneOn (fun i => A i c) (Set.Iic p) ∧ AntitoneOn (fun i => A i c) (Set.Ici p)

private theorem interval_of_peak [LinearOrder X] {A : Matrix X X ℝ} (h : SinglePeakedColumns A)
    (c : X) : Set.OrdConnected {i | 0 ≤ A i c} := by
  obtain ⟨p,up,down⟩ := h c
  constructor; intro l hl r hr k hk; rcases le_total k p with kp|pk
  · exact hl.trans (up (hk.1.trans kp) kp hk.1)
  · exact hr.trans (down pk (pk.trans hk.2) hk.2)

/-- **A pure saddle under interval-shaped nonnegative payoffs.**
Consider a finite nonempty linearly ordered set of actions and a real skew-symmetric matrix
$A$ giving the row player's utility; the other player receives its negative. Suppose that
for each column the rows returning at least zero form an interval in the common order.
There is an action that guarantees a nonnegative payoff in every column, and all such actions
form an interval. If both players use any such action, neither can gain by changing actions.

Source: Duersch, Oechssler and Schipper, [arXiv:1003.4277v1](https://arxiv.org/pdf/1003.4277v1),
22 March 2010, §2, Theorem 2, p. 6, assumes single-peaked columns. This zero-level interval
criterion and the interval description of all securing actions are proved here. -/
theorem interval_security [LinearOrder X] [Finite X] [Nonempty X] {A : Matrix X X ℝ}
    (h : Aᵀ = -A) (hc : ∀ c, Set.OrdConnected {i | 0 ≤ A i c}) :
    (∃ z, ∀ j, 0 ≤ A z j) ∧ Set.OrdConnected {z | ∀ j, 0 ≤ A z j} := by
  classical
  let _ := Fintype.ofFinite X
  let L c := univ.filter (fun i => 0 ≤ A i c)
  have mem (c i : X) : i ∈ L c ↔ 0 ≤ A i c := by simp [L]
  have nonempty (c : X) : (L c).Nonempty := ⟨c,(mem c c).mpr (diag h c).ge⟩
  let left c := (L c).min' (nonempty c)
  have in_left c : left c ∈ L c := min'_mem ..
  obtain ⟨b,_,maximal⟩ := univ.exists_max_image left univ_nonempty
  constructor
  · refine ⟨left b,fun c => ?_⟩
    -- The two nonnegative columns intersect at one of their diagonal rows.
    obtain ⟨v,vb,vc⟩ : ∃ v, v ∈ L b ∧ v ∈ L c := by
      by_cases yes : 0 ≤ A b c
      · exact ⟨b,(mem b b).mpr (diag h b).ge,(mem c b).mpr yes⟩
      · exact ⟨c,(mem b c).mpr (by linarith [skew h b c]),(mem c c).mpr (diag h c).ge⟩
    exact (hc c).out ((mem c _).mp (in_left c)) ((mem c _).mp vc)
      ⟨maximal c (mem_univ c), min'_le _ v vb⟩
  · constructor; intro l hl r hr k hk c; exact (hc c).out (hl c) (hr c) hk

/-- **Finite single-peaked symmetric zero-sum games have a pure solution.**
Use a finite nonempty linearly ordered common action set and a real skew-symmetric row payoff
$A$. Suppose each column increases weakly up to a peak and decreases weakly thereafter. There
is a pure action $z$ such that $(z,z)$ is a saddle: no row deviation raises the row payoff,
and no column deviation lowers it. Moreover the probability distribution concentrated on $z$
is a solution of the symmetric zero-sum game with row payment matrix $-A$, against arbitrary
mixed deviations as well.

Source: Duersch, Oechssler and Schipper, [arXiv:1003.4277v1](https://arxiv.org/pdf/1003.4277v1),
22 March 2010, §2, Theorem 2, pp. 6–8. The explicit link to the mixed solution predicate is
proved here. -/
theorem exists_pure_solution [LinearOrder X] [Fintype X] [Nonempty X] {A : Matrix X X ℝ}
    (h : Aᵀ = -A) (peaked : SinglePeakedColumns A) :
    ∃ z : X, IsSaddlePointOn Set.univ Set.univ (-A) z z ∧
      IsSymmetricZeroSumSolution (-A) (StdSimplex.single z) := by
  classical
  obtain ⟨z,hz⟩ := (interval_security h (interval_of_peak peaked)).1
  refine ⟨z,(saddle_iff_unbeaten h z z).mpr ⟨hz,hz⟩,?_,?_⟩
  · rw [transpose_neg,h]
  · intro i; simp only [StdSimplex.weights_single,Finsupp.single_eq_pi_single,mulVec_single_one]
    change 0 ≤ -A i z; linarith [hz i,skew h i z]

end MathlibExt.GameTheory.SkewPureSaddles
