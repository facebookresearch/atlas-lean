/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Normalized averages with interval weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Definition 3.29, p. 71.
Vadhan estimates a uniform oracle average. The interval-weight uncertainty and exact extremal
ratio certificates are local and give no sampling tail guarantee.
-/

@[expose] public section
namespace MathlibExt.Probability.IntervalWeightedAverageAudit
open Finset
variable {I : Type*} [Fintype I]

/-- **Normalized oracle score.** For real weights $w_i$ and scores $x_i$ over a finite index
set, the value is the ratio $(\sum_i w_i x_i)/(\sum_i w_i)$. When $\sum_i w_i = 0$ (for
instance for an empty index set) Lean's convention $y/0 = 0$ makes the value $0$, whatever the
numerator. For arbitrary real weights this is only an algebraic ratio; it is a probability
average of the scores when the weights are nonnegative with positive total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Definition 3.29, p. 71.
Vadhan averages uniform oracle samples. This normalization allows interval-valued query weights.
-/
private lemma avg_eq (w x : I → ℝ) : univ.centerMass w x = (∑ i, w i*x i)/(∑ i, w i) := by
  simp [Finset.centerMass, smul_eq_mul, div_eq_inv_mul]

local notation "avg" => Finset.univ.centerMass

/-- **Threshold weights for testing a bound.** Give the upper endpoint to every query whose
value exceeds the proposed answer and the lower endpoint to all others. On a tie either
weight has the same centered contribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Definition 3.29, p. 71. The
oracle averaging problem is source context only. The extremal threshold rule is local. -/
noncomputable def vertex (l u x : I → ℝ) (a : ℝ) (i : I) := if a < x i then u i else l i

/-- **Certificate for a universal upper bound.** For finite interval weights with ordered
endpoints and positive sum of lower endpoints, every permitted normalized average is at most
$a$ iff the centered score at the threshold vertex is nonpositive. For a probability
interpretation take nonnegative lower endpoints; positivity of the total suffices algebraically.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Definition 3.29, p. 71. The
source seeks an additive approximation to a uniform oracle average. This exact certificate for a
box of weights is derived here. -/
theorem certificate (l u x : I → ℝ) (lu : ∀ i, l i ≤ u i) (hl : 0 < ∑ i, l i) (a : ℝ) :
    (∀ w : I → ℝ, (∀ i, l i ≤ w i ∧ w i ≤ u i) → avg w x ≤ a) ↔
      ∑ i, vertex l u x a i*(x i-a) ≤ 0 := by
  have sign (w : I → ℝ) (h : ∀ i, l i ≤ w i ∧ w i ≤ u i) : avg w x ≤ a ↔ ∑ i, w i*(x i-a) ≤ 0 := by
    rw [avg_eq, div_le_iff₀ (hl.trans_le (sum_le_sum fun i _ ↦ (h i).1))]
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]; rw [sub_nonpos,mul_comm a]
  have fit i : l i ≤ vertex l u x a i ∧ vertex l u x a i ≤ u i := by
    unfold vertex; split_ifs <;> simp [lu]
  constructor
  · exact fun h ↦ (sign _ fit).mp (h _ fit)
  · intro h w hw; apply (sign w hw).mpr; apply le_trans (sum_le_sum ?_) h; intro i _
    unfold vertex; split_ifs with pos
    · exact mul_le_mul_of_nonneg_right (hw i).2 (sub_nonneg.mpr pos.le)
    · exact mul_le_mul_of_nonpos_right (hw i).1 (sub_nonpos.mpr (le_of_not_gt pos))

/-- **Attained maximum and all optimizing weights.** Let the index set be finite, let
$l_i \le u_i$ for every $i$, and let $\sum_i l_i > 0$. Then some $a$ is the greatest value of
the normalized average over all weights $w$ with $l_i \le w_i \le u_i$ for every $i$, and it
is attained. Moreover, a feasible $w$ attains $a$ if and only if $w_i = u_i$ whenever
$x_i > a$ and $w_i = l_i$ whenever $x_i < a$; at a tie $x_i = a$ any weight in $[l_i, u_i]$ is
allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Definition 3.29, p. 71. The
textbook does not optimize uncertain normalized weights. The attainment and classification are
derived here. -/
theorem optimum (l u x : I → ℝ) (lu : ∀ i, l i ≤ u i) (hl : 0 < ∑ i, l i) :
    ∃ a, IsGreatest {v | ∃ w : I → ℝ, (∀ i, l i ≤ w i ∧ w i ≤ u i) ∧ v=avg w x} a ∧
      ∀ w : I → ℝ, (∀ i, l i ≤ w i ∧ w i ≤ u i) →
        (avg w x = a ↔ ∀ i, (a < x i → w i=u i) ∧ (x i < a → w i=l i)) := by
  classical
  let w := fun (b : I → Bool) i ↦ if b i then u i else l i
  obtain ⟨b,_,best⟩ := univ.exists_max_image (fun b ↦ avg (w b) x) univ_nonempty
  let a := avg (w b) x; let z := vertex l u x a
  have fb c i : l i ≤ w c i ∧ w c i ≤ u i := by dsimp [w]; split_ifs <;> simp [lu]
  have fz i : l i ≤ z i ∧ z i ≤ u i := by dsimp [z,vertex]; split_ifs <;> simp [lu]
  have pos (v : I → ℝ) (h : ∀ i, l i ≤ v i ∧ v i ≤ u i) : 0 < ∑ i, v i :=
    hl.trans_le (sum_le_sum fun i _ ↦ (h i).1)
  have cent (v : I → ℝ) : ∑ i, v i*(x i-a) = (∑ i, v i*x i) - a*(∑ i, v i) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]; ring
  have zw : z = w (fun i ↦ decide (a < x i)) := by
    funext i; dsimp only [z,vertex,w]; simp
  have vz : avg z x ≤ a := by rw [zw]; exact best _ (mem_univ _)
  have bound : ∑ i, z i*(x i-a) ≤ 0 := by
    rw [avg_eq] at vz; rw [cent]; linarith [(div_le_iff₀ (pos z fz)).mp vz]
  have all := (certificate l u x lu hl a).mpr bound
  refine ⟨a,⟨⟨w b,fb b,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨v,fv,rfl⟩; exact all v fv
  · intro v hv
    have gap i : 0 ≤ z i*(x i-a)-v i*(x i-a) := by
      dsimp [z,vertex]; split_ifs with h
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hv i).2 (by linarith))
      · exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right (hv i).1 (by linarith))
    have zero (v' : I → ℝ) (f : ∀ i, l i ≤ v' i ∧ v' i ≤ u i) :
        avg v' x = a ↔ ∑ i, v' i*(x i-a) = 0 := by
      rw [avg_eq,div_eq_iff (pos v' f).ne',cent,sub_eq_zero]
    have ez : ∑ i, z i*(x i-a) = 0 := by
      have lb : ∑ i, (w b i)*(x i-a) ≤ ∑ i, z i*(x i-a) := by
        apply sum_le_sum; intro i _; dsimp [z,vertex]; split_ifs with h
        · exact mul_le_mul_of_nonneg_right (fb b i).2 (by linarith)
        · exact mul_le_mul_of_nonpos_right (fb b i).1 (by linarith)
      rw [(zero _ (fb b)).mp rfl] at lb; linarith
    rw [zero v hv]; constructor
    · intro e; have zsum : ∑ i, (z i*(x i-a)-v i*(x i-a)) = 0 := by
        rw [sum_sub_distrib,ez,e,sub_self]
      intro i; have g := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ gap j)).mp zsum i (mem_univ i)
      dsimp [z,vertex] at g; constructor <;> intro h <;> split_ifs at g <;> nlinarith
    · intro pick; rw [← ez]; apply sum_congr rfl; intro i _; have h := pick i
      rcases lt_trichotomy a (x i) with lt|eq|gt
      · simp [z,vertex,lt,h.1 lt]
      · simp [eq]
      · simp [z,vertex,not_lt.mpr gt.le,h.2 gt]

end MathlibExt.Probability.IntervalWeightedAverageAudit
