/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FieldSimp

/-!
# Smoothing a finite law by uniform noise on a subgroup

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §7.2, identity (7.4).
-/

namespace InformationTheory
open Finset
open scoped ENNReal

/-- **Exact mass and entropy after adding uniform subgroup noise.**
Let $X$ be a random element with law $p$ in a finite abelian group $G$. For a subgroup
$H\le G$ let $U$ be independently uniform on $H$, let $\pi:G\to G/H$ be the quotient map,
and let $Q$ be the law of $X+U$. Each $g\in G$ has mass $Q(g)=\Pr(\pi X=\pi g)/|H|$.
Consequently $H_2(Q)=H_2(\pi X)+\log_2|H|$, where $H_2$ denotes Shannon entropy in bits.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §7.2, proof of Lemma 7.4, (7.4), p. 37. Entropy is expressed here in bits rather than nats. -/
public theorem entropy_uniform_subgroup_noise {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] [Fintype (G ⧸ H)] (p : PMF G) :
    let π := QuotientAddGroup.mk' H
    let q := p.bind fun a => (PMF.uniformFintype H).map fun h : H => a + (h : G)
    (∀ x, (q x).toReal = ((p.map π) (π x)).toReal / Fintype.card H) ∧
      shannonEntropy q = shannonEntropy (p.map π) + Real.logb 2 (Fintype.card H) := by
  classical
  intro π q
  let N := Fintype.card H
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have shift (a x : G) : (PMF.map (fun h : H => a + h) (PMF.uniformFintype H)) x =
      if π x = π a then (N : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.map_apply,tsum_fintype]; simp only [PMF.uniformFintype_apply]
    by_cases hx : π x = π a
    · rw [ite_eq_left hx]; let h : H := ⟨x-a,QuotientAddGroup.eq_iff_sub_mem.mp hx⟩
      rw [sum_eq_single h]; · simp [h,N]
      · intro j _ hj; apply ite_eq_right; intro he; apply hj; apply Subtype.ext
        change (j : G) = x-a; rw [he]; abel
      · simp
    · rw [ite_eq_right hx]; apply sum_eq_zero; intro j _; apply ite_eq_right; intro e; apply hx
      rw [e,map_add]; simp [π]
  have mass (x : G) : (q x).toReal = ((p.map π) (π x)).toReal / N := by
    have he : q x = (p.map π) (π x) * (N : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply,tsum_fintype,PMF.map_apply,tsum_fintype,sum_mul]
      apply sum_congr rfl; intro a _; rw [shift]; split <;> simp
    rw [he, ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv]
  refine ⟨mass,?_⟩
  let e : G ≃ (G ⧸ H) × H := AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  have groupSum (f : G ⧸ H → ℝ) : ∑ x : G, f (π x) = N * ∑ t, f t := by
    change ∑ x : G, (fun v : (G ⧸ H) × H => f v.1) (e x) = _
    rw [e.sum_comp (fun v : (G ⧸ H) × H => f v.1), Fintype.sum_prod_type]; simp [N,mul_sum]
  have total : ∑ t, ((p.map π) t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      ← tsum_fintype (L := .unconditional _), PMF.tsum_coe]; rfl
  unfold shannonEntropy; simp_rw [mass]
  rw [groupSum (fun t => Real.negMulLog (((p.map π) t).toReal / N))]
  simp_rw [div_eq_mul_inv,Real.negMulLog_mul]; rw [sum_add_distrib,←mul_sum,←sum_mul,total,one_mul]
  rw [Real.negMulLog, Real.log_inv, Real.logb]; field_simp [hn]; ring

end InformationTheory
