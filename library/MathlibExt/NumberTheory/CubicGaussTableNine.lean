/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The cubic character of conductor nine and its Gauss sum

## References

* K. Buzzard, [*L-functions*, Sheet 4](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht4.pdf),
  problem 3(b–c), pp. 1–2: the coset-sum vanishing for a primitive character of conductor
  $p^n$, whose case $p=3$, $n=2$ gives the vanishing at frequencies divisible by three.
-/

namespace MetaMathlibExt
open AddChar DirichletCharacter
private def expo (a : ZMod 9) : ZMod 9 := ![0,0,3,0,6,6,0,3,0] a
private noncomputable def char9 {ζ : ℂ} (h : ζ ^ 9 = 1) : DirichletCharacter ℂ 9 where
  toFun a := if a.val%3=0 then 0 else zmodChar 9 h (expo a)
  map_one' := by change (zmodChar 9 h) 0=1; exact map_zero_eq_one _
  map_mul' := by
    intro a b
    have hz := (show ∀ a b : ZMod 9, (a*b).val%3=0 ↔ a.val%3=0 ∨ b.val%3=0 by decide) a b
    have he := (show ∀ a b : ZMod 9, a.val%3≠0 → b.val%3≠0 → expo (a*b)=expo a+expo b by decide) a b
    by_cases ha : a.val%3=0 <;> by_cases hb : b.val%3=0 <;>
      simp [hz,ha,hb,he,AddChar.map_add_eq_mul]
  map_nonunit' := by
    intro a ha
    apply ite_eq_left; by_contra! H; apply ha
    have hc := (show ∀ t : ZMod 9, t.val%3≠0 → t.val.Coprime 9 by decide) a H
    simpa using (ZMod.isUnit_iff_coprime a.val 9).mpr hc

private lemma prim {ζ : ℂ} (h : IsPrimitiveRoot ζ 9) : (char9 h.pow_eq_one).IsPrimitive := by
  let χ := char9 h.pow_eq_one
  change χ.conductor=9; by_contra H
  obtain ⟨n,hn,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (show χ.conductor ∣ 3^2 from χ.conductor_dvd_level)
  have hd : χ.conductor ∣ 3 := by interval_cases n <;> simp_all
  have hf := χ.factorsThrough_conductor.mono χ hd (by decide : 3 ∣ 9)
  let u := ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 9)
  have hu : u ∈ (ZMod.unitsMap (by decide : 3 ∣ 9)).ker := by
    rw [MonoidHom.mem_ker]; apply Units.ext; decide +kernel
  have hχ := (factorsThrough_iff_ker_unitsMap (by decide : 3 ∣ 9)).mp hf hu
  rw [MonoidHom.mem_ker] at hχ; have hh := congrArg Units.val hχ
  change χ u.val=1 at hh
  rw [show u.val=4 by decide +kernel] at hh
  change ζ^6=1 at hh; exact (by decide : ¬9 ∣ 6) (h.dvd_of_pow_eq_one _ hh)

private lemma base_eval {ζ : ℂ} (h : IsPrimitiveRoot ζ 9) :
    gaussSum (char9 h.pow_eq_one) (zmodChar 9 h.pow_eq_one)=3*ζ := by
  have hc := (h.pow (by decide) (show 9=3*3 by decide)).geom_sum_eq_zero (by decide)
  have H : 1+ζ^3+ζ^6=0 := by
    simpa [Finset.sum_range_succ,← pow_mul] using hc
  change (∑ a : Fin 9, char9 h.pow_eq_one a * zmodChar 9 h.pow_eq_one a)=_
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*ζ^0+(ζ^0*ζ^1+(ζ^3*ζ^2+(0*ζ^3+(ζ^6*ζ^4+(ζ^6*ζ^5+(0*ζ^6+(ζ^3*ζ^7+ζ^0*ζ^8)))))))=_
  linear_combination ζ^2*H+(2*ζ+ζ^2)*(h.pow_eq_one)

/-- **Frequency table for the primitive cubic Gauss sum of conductor nine.**
Let $\zeta=\exp(2\pi i/9)$ and write $\psi(a)=\zeta^a$ on $\mathbb Z/9$. There is a primitive
Dirichlet character $\chi$ modulo nine with $\chi(2)=\zeta^3$, extended by zero on nonunits.
For each residue $k$ the sum $\sum_{a\bmod9}\chi(a)\psi(ka)$ is zero when $3\mid k$ and
$3\zeta/\chi(k)$ otherwise. In particular the positive-exponent Gauss sum at one is $3\zeta$.

Source: the vanishing of the sums at frequencies divisible by $3$ is the case $p=3$, $n=2$ of
the coset-sum vanishing in K. Buzzard, [*L-functions*, Sheet 4](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht4.pdf),
problem 3(b–c), pp. 1–2. The character, the value $3\zeta$ and the values at frequencies prime
to $3$ are derived here. -/
public theorem cubic_character_conductor_nine_gauss_table :
    let ζ := Complex.exp (2*Real.pi*Complex.I/9)
    ∃ χ : DirichletCharacter ℂ 9, χ.IsPrimitive ∧ χ 2=ζ^3 ∧
      ∃ ψ : AddChar (ZMod 9) ℂ, (∀ a, ψ a=ζ^a.val) ∧ gaussSum χ ψ=3*ζ ∧
        ∀ k, gaussSum χ (ψ.mulShift k) = if k.val%3=0 then 0 else 3*ζ/(χ k) := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/9)
  have h : IsPrimitiveRoot ζ 9 := Complex.isPrimitiveRoot_exp 9 (by decide)
  let χ := char9 h.pow_eq_one; let ψ := zmodChar 9 h.pow_eq_one
  refine ⟨χ,prim h,rfl,ψ,zmodChar_apply _,base_eval h,?_⟩
  intro k; rw [gaussSum_mulShift_of_isPrimitive ψ (prim h),base_eval h,MulChar.inv_apply_eq_inv]
  change Ring.inverse (χ k)*(3*ζ) = if k.val%3=0 then 0 else 3*ζ/(χ k)
  by_cases hk : k.val%3=0
  · have hh : χ k=0 := ite_eq_left hk
    simp [hk,hh]
  · simp [hk,div_eq_mul_inv,mul_comm]

end MetaMathlibExt
