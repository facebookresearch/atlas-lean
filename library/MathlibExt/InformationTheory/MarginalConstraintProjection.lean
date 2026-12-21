/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Algebra.BigOperators.Field



open scoped BigOperators

namespace InformationTheory
namespace MarginalConstraint

variable {α β ι : Type*}

private noncomputable def logRatioSum [Fintype ι] (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * Real.log (w i / v i)

private noncomputable def independentTable (p : α → ℝ) (q : β → ℝ) : α × β → ℝ :=
  fun z => p z.1 * q z.2

private def IsCoupling [Fintype α] [Fintype β]
    (w : α × β → ℝ) (p : α → ℝ) (q : β → ℝ) : Prop :=
  (∀ z, 0 ≤ w z) ∧
    (∀ a, (∑ b, w (a, b)) = p a) ∧
    (∀ b, (∑ a, w (a, b)) = q b)

private theorem self_sum [Fintype ι] (w : ι → ℝ) : logRatioSum w w = 0 := by
  unfold logRatioSum
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : w i = 0 <;> simp [hi]

private theorem sum_nonneg_eq_zero [Fintype ι] {w v : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1)
    (hsupp : ∀ i, v i = 0 → w i = 0) :
    0 ≤ logRatioSum w v ∧ (logRatioSum w v = 0 ↔ w = v) := by
  classical
  let L : ℝ := ∑ i, |w i - v i|
  have hP : L ^ 2 ≤ 2 * logRatioSum w v :=
    MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
      w v hw hv hw1 hv1 hsupp
  refine ⟨by nlinarith [sq_nonneg L], ?_⟩
  constructor
  · intro h
    have hs : L ^ 2 = 0 :=
      le_antisymm (by simpa only [h, mul_zero] using hP) (sq_nonneg L)
    have hLL : L * L = 0 := by simpa only [pow_two] using hs
    have hL : L = 0 := (mul_eq_zero.mp hLL).elim id id
    funext i
    have hi : |w i - v i| ≤ L :=
      Finset.single_le_sum (fun j _ => abs_nonneg (w j - v j)) (Finset.mem_univ i)
    rw [hL] at hi
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  · rintro rfl
    exact self_sum _

variable [Fintype α] [Fintype β]

private theorem product_couples {p : α → ℝ} {q : β → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1) (hq : (∀ b, 0 ≤ q b) ∧ (∑ b, q b) = 1) :
    IsCoupling (independentTable p q) p q := by
  refine ⟨fun z => mul_nonneg (hp.1 z.1) (hq.1 z.2), ?_, ?_⟩
  · intro a
    simp only [independentTable, ← Finset.mul_sum, hq.2, mul_one]
  · intro b
    simp only [independentTable, ← Finset.sum_mul, hp.2, one_mul]

private theorem coupling_mass {w : α × β → ℝ} {p : α → ℝ} {q : β → ℝ}
    (hw : IsCoupling w p q) (hp : ∑ a, p a = 1) :
    ∑ z, w z = 1 := by
  rw [Fintype.sum_prod_type];simpa only [hw.2.1] using hp

private theorem positive_marginals {w : α × β → ℝ} {p : α → ℝ} {q : β → ℝ}
    (hw : IsCoupling w p q) {a : α} {b : β} (hn : w (a, b) ≠ 0) :
    0 < p a ∧ 0 < q b := by
  classical
  have hpos : 0 < w (a, b) := lt_of_le_of_ne (hw.1 _) hn.symm
  constructor
  · rw [← hw.2.1 a]
    exact hpos.trans_le
      (Finset.single_le_sum (fun j _ => hw.1 (a, j)) (Finset.mem_univ b))
  · rw [← hw.2.2 b]
    exact hpos.trans_le
      (Finset.single_le_sum (fun i _ => hw.1 (i, b)) (Finset.mem_univ a))

private theorem split_cost {w : α × β → ℝ} {p r : α → ℝ} {q s : β → ℝ}
    (hw : IsCoupling w p q) (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) :
    logRatioSum w (independentTable r s) =
      logRatioSum w (independentTable p q) + (logRatioSum p r + logRatioSum q s) := by
  classical
  have cell (a : α) (b : β) :
      w (a, b) * Real.log (w (a, b) / (r a * s b)) =
        w (a, b) * Real.log (w (a, b) / (p a * q b)) +
          (w (a, b) * Real.log (p a / r a) +
           w (a, b) * Real.log (q b / s b)) := by
    by_cases h : w (a, b) = 0
    · simp [h]
    · obtain ⟨ha, hb⟩ := positive_marginals hw h
      rw [Real.log_div h (mul_pos (hr a) (hs b)).ne',
        Real.log_div h (mul_pos ha hb).ne',
        Real.log_mul (hr a).ne' (hs b).ne', Real.log_mul ha.ne' hb.ne',
        Real.log_div ha.ne' (hr a).ne', Real.log_div hb.ne' (hs b).ne']
      ring
  have rows (f : α → ℝ) :
      (∑ a, ∑ b, w (a, b) * f a) = ∑ a, p a * f a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hw.2.1 a]
  have cols (f : β → ℝ) :
      (∑ a, ∑ b, w (a, b) * f b) = ∑ b, q b * f b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hw.2.2 b]
  simp only [logRatioSum, Fintype.sum_prod_type, independentTable, cell,
    Finset.sum_add_distrib, rows (fun a => Real.log (p a / r a)),
    cols (fun b => Real.log (q b / s b))]

end MarginalConstraint

open MarginalConstraint

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Independence uniquely minimizes divergence subject to two prescribed marginals.**
Let $p,q$ be probability laws on two finite alphabets, and $r,s$ strictly positive reference
laws on the same alphabets. Over joint tables with marginals $p,q$, the least relative entropy
to $r\otimes s$ is $D(p\Vert r)+D(q\Vert s)$ in nats. The product $p\otimes q$ uniquely attains
it. For every feasible table $w$ the excess is exactly $D(w\Vert p\otimes q)$, even when cells
or whole rows or columns have zero mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.12, first display, pp. 331–332, asks for the
reduction of minimum divergence under constraints on marginals. The two-coordinate finite
formula for excess divergence and its equality characterization are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem marginal_constraint_projection
    (p r : α → ℝ) (q s : β → ℝ)
    (hp : (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1) (hq : (∀ b, 0 ≤ q b) ∧ (∑ b, q b) = 1)
    (rn : ∑ a, r a = 1) (sn : ∑ b, s b = 1)
    (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) :
    let independentTable := fun (f : α → ℝ) (g : β → ℝ) (z : α × β) => f z.1 * g z.2
    let K := fun (f g : α × β → ℝ) => ∑ z, f z * Real.log (f z / g z)
    let IsCoupling := fun (w : α × β → ℝ) (f : α → ℝ) (g : β → ℝ) =>
      (∀ z, 0 ≤ w z) ∧ (∀ a, (∑ b, w (a,b)) = f a) ∧ (∀ b, (∑ a, w (a,b)) = g b)
    let m := independentTable p q
    let v := independentTable r s
    let k := (∑ i, p i * Real.log (p i / r i)) +
      ∑ j, q j * Real.log (q j / s j)
    IsCoupling v r s ∧ IsCoupling m p q ∧ K m v = k ∧
      ∀ w, IsCoupling w p q →
        K w v = K w m + k ∧
        k ≤ K w v ∧ (K w v = k ↔ w = m) := by
  classical
  let m := independentTable p q
  let v := independentTable r s
  let k := logRatioSum p r + logRatioSum q s
  change IsCoupling v r s ∧ IsCoupling m p q ∧ logRatioSum m v = k ∧
    ∀ w, IsCoupling w p q →
      logRatioSum w v = logRatioSum w m + k ∧
      k ≤ logRatioSum w v ∧ (logRatioSum w v = k ↔ w = m)
  have hm : IsCoupling m p q :=
    MarginalConstraint.product_couples hp hq
  have hv : logRatioSum m v = k := by
    have h : logRatioSum m v = logRatioSum m m + k :=
      MarginalConstraint.split_cost hm hr hs
    simpa only [MarginalConstraint.self_sum, zero_add] using h
  refine ⟨MarginalConstraint.product_couples ⟨fun a => (hr a).le, rn⟩
    ⟨fun b => (hs b).le, sn⟩, hm, hv, ?_⟩
  intro w hw
  have hsupp (z : α × β) : m z = 0 → w z = 0 := by
    obtain ⟨a, b⟩ := z
    intro hz
    by_contra hn
    obtain ⟨ha, hb⟩ := MarginalConstraint.positive_marginals hw hn
    exact (mul_pos ha hb).ne' hz
  obtain ⟨hnonneg, hzero⟩ :=
    MarginalConstraint.sum_nonneg_eq_zero hw.1 hm.1
      (MarginalConstraint.coupling_mass hw hp.2)
      (MarginalConstraint.coupling_mass hm hp.2) hsupp
  have hd : logRatioSum w v = logRatioSum w m + k :=
    MarginalConstraint.split_cost hw hr hs
  refine ⟨hd, by linarith, ?_⟩
  constructor
  · intro h
    exact hzero.mp (by linarith)
  · intro h
    simpa only [h] using hv

end InformationTheory
