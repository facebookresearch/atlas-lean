/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# An absolute level breaks multiplicative fold ambiguities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups polynomial evaluations at multiplicatively spaced
keys. A ratio reader and a hidden geometric factor chain impose a different inverse problem here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.GeometricFactorFoldLevelAnchor
open Finset

/-- **Normalized level of a finite geometric chain of linear factors.**
At key $t$ a word of depth $d$ and stride $q>1$ has one factor
$1+t/q^i$ for each index from zero up to but not including $d$.
In particular all these words take value one at zero. The folded ratio
compares the level at $t/q$ with the level at $t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan folds symbols on a multiplicative progression. Here the
message polynomial itself has geometrically scaled linear factors, and the ratio discards one
absolute level. -/
noncomputable def level (d : ℕ) (q t : ℝ) := ∏ i∈range d,(1+t/q^i)

private theorem telescope (d : ℕ) (q t : ℝ) :
    level d q (t/q)*(1+t)=level d q t*(1+t/q^d) := by
  induction d with
  | zero => simp [level]
  | succ d ih =>
    simp only [level,prod_range_succ] at ih ⊢
    rw [show t/q/q^d=t/q^(d+1) by rw [div_div,pow_succ,mul_comm q]]
    linear_combination (1+t/q^(d+1))*ih

private theorem extend (d e : ℕ) (lt : d < e) (q t : ℝ) (pq : 0 < q) (pt : 0 < t) :
    level d q t<level e q t := by
  have step (i : ℕ) : level i q t<level (i+1) q t := by
    have p : 0<level i q t := prod_pos (fun j _ ↦ by have h := div_pos pt (pow_pos pq j); linarith)
    dsimp only [level]; rw [prod_range_succ]; change level i q t<level i q t*(1+t/q^i)
    nlinarith only [mul_pos p (div_pos pt (pow_pos pq i))]
  exact strictMono_nat_of_lt_succ step lt

/-- **All depths share one ratio curve, but one positive absolute level orders them strictly.**
Fix a terminal scale $R>1$. Every positive integer depth admits a stride
above one ending at $R$. For a fixed positive depth, two strides above one
have the same terminal scale only if equal. At every nonnegative key every
such fit reports the same ratio, $(1+t/R)/(1+t)$. At every strictly positive
key, among all fits ending at $R$, increasing depth strictly raises the
absolute word level. Thus a ratio instrument supplemented by one positive
level cannot confuse two different depths or strides in this family.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses multiplicatively adjacent evaluations. These ratio
aliases concern words of unbounded degree and are removed by one reading that retains scale. -/
theorem calibrate (R : ℝ) (big : 1 < R) :
    (∀ d : ℕ,0<d → ∃! q : ℝ,1<q ∧ q^d=R) ∧
      (∀ d q,1<q → q^d=R → ∀ t≥0,level d q (t/q)/level d q t=(1+t/R)/(1+t)) ∧
      ∀ d e : ℕ,∀ q Q : ℝ,0<d → 0<e → 1<q → 1<Q → q^d=R → Q^e=R → ∀ t>0,
        (level d q t<level e Q t ↔ d<e) := by
  have pr := zero_lt_one.trans big
  have order (d e : ℕ) (q Q t : ℝ) (lt : d<e) (pq : 1<q) (pQ : 1<Q) (ed : q^d=R) (ee : Q^e=R)
      (pt : 0<t) :
      level d q t<level e Q t := by
    have le : Q≤q := by
      by_contra! bad; have h := pow_le_pow_left₀ (zero_le_one.trans pq.le) bad.le d
      linarith only [h,pow_lt_pow_right₀ pQ lt,ed,ee]
    apply lt_of_le_of_lt _ (extend d e lt Q t (zero_lt_one.trans pQ) pt)
    have nonneg (j : ℕ) : 0 ≤ 1+t/q^j := by
      have h := div_pos pt (pow_pos (zero_lt_one.trans pq) j); linarith only [h]
    apply prod_le_prod₀ (fun j _ ↦ nonneg j)
    intro j _
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left pt.le (pow_pos (zero_lt_one.trans pQ) _) (pow_le_pow_left₀
        (zero_le_one.trans pQ.le) le j)
  refine ⟨?_,?_,?_⟩
  · intro d pd; let q := R^((d:ℝ)⁻¹); have p : 0<(d:ℝ) := by exact_mod_cast pd
    have eq : q^d=R := Real.rpow_inv_natCast_pow pr.le pd.ne'
    have pq : 1<q := Real.one_lt_rpow big (inv_pos.mpr p)
    refine ⟨q,⟨pq,eq⟩,?_⟩; rintro Q ⟨pQ,h⟩; rcases lt_trichotomy Q q with l|l|l
    · linarith only [pow_lt_pow_left₀ l (zero_le_one.trans pQ.le) pd.ne',eq,h]
    · exact l
    · linarith only [pow_lt_pow_left₀ l (zero_le_one.trans pq.le) pd.ne',eq,h]
  · intro d q pq e t pt; have pos := zero_lt_one.trans pq
    have l : 0<level d q t := by
      apply prod_pos; intro j _
      have h := div_nonneg pt (pow_pos pos j).le; linarith only [h]
    apply (div_eq_div_iff l.ne' (by linarith : 1+t≠0)).mpr; rw [←e,mul_comm (1+t/q^d)]
    exact telescope d q t
  · intro d e q Q pd _ pq pQ ed ee t pt; refine ⟨?_,fun l ↦ order _ _ _ _ _ l pq pQ ed ee pt⟩
    intro h; by_contra! bad; rcases bad.eq_or_lt with same|small
    · subst e; have eq : q=Q := by
        rcases lt_trichotomy q Q with l|l|l
        · linarith only [pow_lt_pow_left₀ l (zero_le_one.trans pq.le) pd.ne',ed,ee]
        · exact l
        · linarith only [pow_lt_pow_left₀ l (zero_le_one.trans pQ.le) pd.ne',ed,ee]
      rw [eq] at h; exact h.false
    · exact (order _ _ _ _ _ small pQ pq ee ed pt).not_gt h

end MathlibExt.InformationTheory.GeometricFactorFoldLevelAnchor
