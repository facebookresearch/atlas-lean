/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Tactic

/-!
# Composition of multiplicative Lubin–Tate binomial endomorphisms

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter I, Example 2.18.
-/

namespace PowerSeries
open scoped PowerSeries

/-- **Composition of the binomial endomorphisms of the multiplicative Lubin–Tate law.**
For $a\in\mathbb Z_p$, set $B_a=(1+T)^a-1$ using the formal binomial series. Its linear
coefficient is $a$ and $B_a(B_b(T))=B_{ab}(T)$. In particular it commutes under formal
substitution with the power endomorphism $(1+T)^p-1$ of the multiplicative formal group.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, Chapter I, Example 2.18, p. 35, identifies the scalar series and its commutation with the power endomorphism. The two-scalar composition formula is derived here from the binomial series. -/
public theorem multiplicative_lubin_tate_binomial_endomorphisms (p : ℕ) [Fact p.Prime] :
    let B := fun a : ℤ_[p] => binomialSeries ℤ_[p] a - 1
    let f : PowerSeries ℤ_[p] := (1 + X)^p - 1
    (∀ a, coeff 1 (B a) = a) ∧ (∀ a b, (B a).subst (B b) = B (a*b)) ∧
      ∀ a, (B a).subst f = f.subst (B a) := by
  classical
  intro B f
  have h0 (b : ℤ_[p]) : constantCoeff (B b) = 0 := by simp [B]
  have hs (b : ℤ_[p]) := HasSubst.of_constantCoeff_zero' (h0 b)
  have form (a b : ℤ_[p]) (n : ℕ) : coeff n ((binomialSeries ℤ_[p] a).subst (B b)) =
      ∑ k ∈ Finset.range (n+1), Ring.choose a k * coeff n (B b ^ k) := by
    rw [coeff_subst' (hs b),finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
    · simp only [binomialSeries_coeff,smul_eq_mul,mul_one]
    · intro k hk; by_contra hkr
      have nk : n<k := by simpa [Finset.mem_range] using hkr
      apply hk; change coeff k (binomialSeries ℤ_[p] a) • coeff n (B b ^ k) = 0
      rw [coeff_of_lt_order n ((by exact_mod_cast nk : (n:ℕ∞)<k).trans_le
        (le_order_pow_of_constantCoeff_eq_zero k (h0 b))),smul_zero]
  have comp (a b : ℤ_[p]) : (B a).subst (B b)=B (a*b) := by
    suffices h : (binomialSeries ℤ_[p] a).subst (B b)=binomialSeries ℤ_[p] (a*b) by
      simpa [B,←coe_substAlgHom (hs b)] using congrArg (fun s : PowerSeries ℤ_[p] => s-1) h
    apply PowerSeries.ext; intro n
    rw [form,binomialSeries_coeff,smul_eq_mul,mul_one]
    let P (x : ℤ_[p]) := ∑ k ∈ Finset.range (n+1), Ring.choose x k * coeff n (B b^k)
    let Q (x : ℤ_[p]) := Ring.choose (x*b) n
    have PN : Continuous P := by dsimp [P]; fun_prop
    have QN : Continuous Q := by dsimp [Q]; fun_prop
    apply congrFun (PadicInt.denseRange_natCast.equalizer PN QN ?_) a
    funext m; change P (m:ℤ_[p])=Q (m:ℤ_[p])
    rw [show P (m:ℤ_[p]) = coeff n ((binomialSeries ℤ_[p] (m:ℤ_[p])).subst (B b)) from
        (form _ _ _).symm,
      binomialSeries_nat,subst_pow (hs b),←coe_substAlgHom (hs b),map_add,map_one,substAlgHom_X]
    have mult : binomialSeries ℤ_[p] (m*b)=(binomialSeries ℤ_[p] b)^m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,binomialSeries_add,ih,pow_succ]
    have C := congrArg (coeff n) mult.symm; simpa [B,Q,add_comm] using C
  refine ⟨fun a => by simp [B],comp,?_⟩; intro a
  have fp : f=B (p:ℤ_[p]) := by simp [f,B]
  rw [fp,comp,comp,mul_comm]

end PowerSeries
