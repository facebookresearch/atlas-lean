/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Entropy of differences in terms of representation counts

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §§5.1, 5.3.
-/

namespace InformationTheory
open Finset
open scoped Pointwise ENNReal

private lemma fiber_entropy {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [DecidableEq β] (f : α → β) :
    let M := Fintype.card α
    let r := fun b => (univ.filter fun a => f a = b).card
    let p := (PMF.uniformFintype α).map f
    shannonEntropy p * Real.log 2 = Real.log M - (∑ b, r b * Real.log (r b)) / M ∧
      (shannonEntropy p = Real.logb 2 (Fintype.card β) ↔
        ∀ b, r b * Fintype.card β = M) := by
  classical
  intro M r p
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mass (b : β) : (p b).toReal = r b / (M : ℝ) := by
    change (((PMF.uniformFintype α).map f) b).toReal = _
    rw [PMF.map_apply,tsum_fintype]
    simp only [PMF.uniformFintype_apply, eq_comm (a := b), ← Finset.sum_filter, sum_const,
      nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
    rfl
  have hsum : ∑ b, (r b : ℝ) = M := by
    have hh := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset β))
      (f := f) (fun _ _ => mem_univ _)
    exact_mod_cast (show ∑ b, r b = M by simpa [M,r] using hh.symm)
  constructor
  · rw [shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    have term (b : β) : Real.negMulLog (p b).toReal =
        (r b * Real.log M - r b * Real.log (r b)) / M := by
      rw [mass,Real.negMulLog]; by_cases h : r b = 0
      · simp [h]
      rw [Real.log_div (Nat.cast_ne_zero.mpr h) hm]; ring
    simp_rw [term]; rw [← sum_div, sum_sub_distrib, ← sum_mul, hsum]; field_simp
  · rw [shannonEntropy_eq_logb_card_iff]; constructor
    · intro h b
      have hh := congrArg (fun q : PMF β => (q b).toReal) h
      change (p b).toReal = ((PMF.uniformFintype β) b).toReal at hh
      rw [mass] at hh; simp only [PMF.uniformFintype_apply,ENNReal.toReal_inv,
        ENNReal.toReal_natCast] at hh
      field_simp at hh; exact_mod_cast hh
    · intro h; ext b
      apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (PMF.apply_ne_top _ _)).mp
      rw [mass]; simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv,ENNReal.toReal_natCast]
      field_simp; exact_mod_cast h b

/-- **Shannon entropy of a uniform pair difference.**
Let $A,B$ be nonempty finite subsets of an abelian group, $S=A-B$, and $M=|A||B|$. A uniform
ordered pair in $A\times B$ has independent uniform coordinates; subtract the second from
the first to obtain a law $p$ on $S$. With $r(z)$ the number of pairs of difference $z$,
its entropy in nats is $\log M-M^{-1}\sum_{z\in S}r(z)\log r(z)$. The entropy in bits is
$\log_2|S|$ exactly when $r(z)|S|=M$ for every $z\in S$, that is, the fibers are balanced.
Here unadorned logarithms are natural, and entropy in bits uses base-two logarithms.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §5.1, (5.1), (5.4), pp. 25–26, and §5.3, (5.17), p. 29. The exact difference-fiber formula is derived here. -/
public theorem uniform_difference_entropy_fiber_formula {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    letI : Nonempty (↥A × ↥B) := ⟨(⟨hA.choose,hA.choose_spec⟩,⟨hB.choose,hB.choose_spec⟩)⟩
    let f := fun u : ↥A × ↥B => (⟨u.1.1 - u.2.1, sub_mem_sub u.1.2 u.2.2⟩ : ↥(A-B))
    let p := (PMF.uniformFintype (↥A × ↥B)).map f
    let r := fun z => (univ.filter fun u => f u = z).card
    let M := A.card * B.card
    shannonEntropy p * Real.log 2 = Real.log M - (∑ z, r z * Real.log (r z)) / M ∧
      (shannonEntropy p = Real.logb 2 (A-B).card ↔ ∀ z, r z * (A-B).card = M) := by
  intro f p r M
  have : Nonempty (↥A × ↥B) := ⟨(⟨hA.choose,hA.choose_spec⟩,⟨hB.choose,hB.choose_spec⟩)⟩
  have : Nonempty ↥(A-B) := ⟨f (Classical.choice inferInstance)⟩
  simpa only [Fintype.card_prod, Fintype.card_coe] using fiber_entropy f

end InformationTheory
