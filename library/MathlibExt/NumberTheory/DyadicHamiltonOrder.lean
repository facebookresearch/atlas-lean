/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The dyadic Hamilton valuation ring

Clear a common power-of-two denominator in the four coordinates. Modulo eight, a sum of
four squares can vanish only when all four entries are even. At the last denominator two,
vanishing modulo four says instead that the entries have the same parity.

## References

* J. Voight, *Quaternion Algebras*, v1.0.7u, Exercise 13.1(b), pp. 206–207,
  <https://jvoight.github.io/quat-book.pdf>.
-/

namespace Quaternion

private noncomputable abbrev red (k : ℕ) := PadicInt.toZModPow k (p := 2)

private lemma even_sub (x y : ℤ_[2]) (h : red 1 x = red 1 y) : ∃ t, x = y + 2*t := by
  have hz : x-y ∈ RingHom.ker (red 1) := by rw [RingHom.mem_ker,map_sub,h,sub_self]
  rw [show RingHom.ker (red 1) = _ by exact PadicInt.ker_toZModPow 1, pow_one,
    Ideal.mem_span_singleton] at hz
  obtain ⟨t,ht⟩ := hz; exact ⟨t,by linear_combination ht⟩

private lemma mod4 : ∀ a b c d : ZMod 4, a^2+b^2+c^2+d^2 = 0 →
    (a.cast : ZMod 2) = d.cast ∧ (b.cast : ZMod 2) = d.cast ∧ (c.cast : ZMod 2) = d.cast := by
  decide +kernel

private lemma mod8 : ∀ a b c d : ZMod 8, a^2+b^2+c^2+d^2 = 0 →
    (a.cast : ZMod 2) = 0 ∧ (b.cast : ZMod 2) = 0 ∧ (c.cast : ZMod 2) = 0 ∧
      (d.cast : ZMod 2) = 0 := by decide +kernel

private def lattice (x : Fin 4 → ℚ_[2]) : Prop := ∃ a b c d : ℤ_[2],
  x 0 = a + (d : ℚ_[2])/2 ∧ x 1 = b + (d : ℚ_[2])/2 ∧ x 2 = c + (d : ℚ_[2])/2 ∧ x 3 = (d : ℚ_[2])/2

private lemma descend (x : Fin 4 → ℚ_[2]) (N : ℤ_[2])
    (hn : (N : ℚ_[2]) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    (k : ℕ) (v : Fin 4 → ℤ_[2])
    (hv : ∀ i, (v i : ℚ_[2]) = 2 ^ k * x i) : lattice x := by
  have coe2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
  have aux (k : ℕ) (v : Fin 4 → ℤ_[2]) (hv : ∀ i, (v i : ℚ_[2]) = 2 ^ k * x i) :
      v 0^2+v 1^2+v 2^2+v 3^2 = ((2 : ℤ_[2])^k)^2 * N := by
    apply PadicInt.ext; push_cast; simp only [hv,hn,coe2]; ring
  induction k generalizing v with
  | zero =>
    simp only [pow_zero,one_mul] at hv
    refine ⟨v 0-v 3,v 1-v 3,v 2-v 3,2*v 3,?_⟩
    push_cast; simp only [hv,coe2]; exact ⟨by ring,by ring,by ring,by ring⟩
  | succ k ih =>
    have H := aux _ _ hv
    cases k with
    | zero =>
      have hr := congrArg (red 2) H
      simp only [map_add,map_pow,map_mul,map_ofNat] at hr
      have hzero : ((2 : ZMod 4)^1)^2 = 0 := by decide
      rw [hzero,zero_mul] at hr
      obtain ⟨h0,h1,h2⟩ := mod4 _ _ _ _ hr
      have cast2 (v : ℤ_[2]) : ((red 2 v).cast : ZMod 2) = red 1 v :=
        PadicInt.cast_toZModPow 1 2 (by decide) v
      rw [cast2,cast2] at h0 h1 h2
      obtain ⟨a,ha⟩ := even_sub _ _ h0
      obtain ⟨b,hb⟩ := even_sub _ _ h1
      obtain ⟨c,hc⟩ := even_sub _ _ h2
      refine ⟨a,b,c,v 3,?_⟩
      have hv1 (i) : (v i : ℚ_[2]) = 2*x i := by simpa using hv i
      have A := congrArg (fun u : ℤ_[2] ↦ (u : ℚ_[2])) ha
      have B := congrArg (fun u : ℤ_[2] ↦ (u : ℚ_[2])) hb
      have C := congrArg (fun u : ℤ_[2] ↦ (u : ℚ_[2])) hc
      push_cast at A B C; simp only [hv1,coe2] at A B C ⊢
      exact ⟨by linear_combination A/2,by linear_combination B/2,
        by linear_combination C/2,by ring⟩
    | succ k =>
      have hr := congrArg (red 3) H
      simp only [map_add,map_pow,map_mul,map_ofNat] at hr
      have hzero : ((2 : ZMod 8)^(k+2))^2 = 0 := by
        rw [pow_add,mul_pow,show ((2:ZMod 8)^2)^2 = 0 by decide,mul_zero]
      rw [hzero,zero_mul] at hr
      obtain ⟨h0,h1,h2,h3⟩ := mod8 _ _ _ _ hr
      have cast3 (v : ℤ_[2]) : ((red 3 v).cast : ZMod 2) = red 1 v :=
        PadicInt.cast_toZModPow 1 3 (by decide) v
      rw [cast3] at h0 h1 h2 h3
      have he (i) : ∃ a : ℤ_[2], v i = 2*a := by
        have hi : red 1 (v i) = red 1 0 := by
          rw [map_zero]; fin_cases i <;> assumption
        simpa using even_sub _ _ hi
      choose u hu using he; apply ih u
      intro i; have hh := congrArg (fun t : ℤ_[2] ↦ (t : ℚ_[2])) (hu i)
      push_cast at hh; rw [coe2,hv i,pow_succ] at hh; linear_combination -hh/2

/-- **The dyadic Hamilton valuation ring in coordinates.**
For a quaternion $q=t+xi+yj+zk$ over the dyadic field $\mathbb Q_2$, where $i^2=j^2=-1$
and $k=ij$, its reduced norm $t^2+x^2+y^2+z^2$ is in $\mathbb Z_2$ exactly when $q$
belongs to the $\mathbb Z_2$-lattice with basis $1,i,j,(1+i+j+k)/2$.

Source: posed as an exercise in J. Voight, *Quaternion Algebras*, v1.0.7u, Exercise 13.1(b), pp.
206–207,
<https://jvoight.github.io/quat-book.pdf>. The parity descent is derived here. -/
public theorem dyadic_norm_integral_iff (q : Quaternion ℚ_[2]) :
    (∃ n : ℤ_[2], normSq q = n) ↔ ∃ a b c d : ℤ_[2],
      q.re = a + (d : ℚ_[2])/2 ∧ q.imI = b + (d : ℚ_[2])/2 ∧
      q.imJ = c + (d : ℚ_[2])/2 ∧ q.imK = (d : ℚ_[2])/2 := by
  let x : Fin 4 → ℚ_[2] := ![q.re,q.imI,q.imJ,q.imK]
  constructor
  · rintro ⟨N,hN⟩
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (∑ i, ‖x i‖) (by norm_num : (1:ℝ) < 2)
    have hi (i) : ‖x i‖ ≤ (2:ℝ)^k :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans hk.le
    have hclear (i) : ‖(2:ℚ_[2])^k * x i‖ ≤ 1 := by
      rw [norm_mul,norm_pow,show ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ by exact Padic.norm_p,
        inv_pow,← div_eq_inv_mul,div_le_one (by positivity)]; exact hi i
    exact descend x N (hN.symm.trans (normSq_def' q)) k (fun i ↦ ⟨_,hclear i⟩) (fun _ ↦ rfl)
  · rintro ⟨a,b,c,d,h0,h1,h2,h3⟩
    refine ⟨a^2+b^2+c^2+d^2+(a+b+c)*d,?_⟩
    rw [normSq_def',h0,h1,h2,h3]; push_cast; ring

end Quaternion
