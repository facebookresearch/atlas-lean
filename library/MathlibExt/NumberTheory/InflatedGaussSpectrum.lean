/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The spectrum of an inflated prime-level character

Writing a residue as a base residue plus a multiple of the prime modulus splits its character
sum into a prime-level Gauss sum and a complete additive-character sum on the remaining digit.

## References

* K. S. Kedlaya, *The functional equations for Dirichlet L-functions*, §1, p. 2, and Exercise 3,
  p. 3, <https://kskedlaya.org/18.785/funceq2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset Complex DirichletCharacter

private noncomputable def wave (q k : ℕ) : ℂ := exp (2*Real.pi*I*k/q)
private lemma wave_eq (q k : ℕ) [NeZero q] : wave q k = ZMod.stdAddChar (k : ZMod q) := by
  simpa [wave] using (ZMod.stdAddChar_coe (N := q) (k:ℤ)).symm
private lemma fe (q : ℕ) [NeZero q] (a : Fin q) : ZMod.finEquiv q a = (a.val : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => exact (Fin.cast_val_eq_self a).symm
private lemma twisted (q m : ℕ) [NeZero q] :
    ∑ x : Fin q, wave q (x.val*m) = if q ∣ m then (q:ℂ) else 0 := by
  have H := AddChar.sum_mulShift (m : ZMod q) (ZMod.isPrimitive_stdAddChar q)
  rw [← (ZMod.finEquiv q).toEquiv.sum_comp] at H
  simpa [wave_eq,fe,Nat.cast_mul,ZMod.natCast_eq_zero_iff,Fintype.card_fin,ZMod.card] using H

/-- **Fourier spectrum of a prime-level Dirichlet character inflated to a prime power.**
Let $p$ be prime, $\chi$ a nonprincipal character modulo $p$, and $d=p^k$ with $k\ge1$.
The inflation to modulus $dp$ has values $\chi(n\bmod p)$. Its positive-exponential Fourier
sum at frequency $m$ vanishes unless $d\mid m$. At $m=db$ it is
$d\,\chi^{-1}(b)\,\tau(\chi)$, where $\tau$ uses the standard positive additive character.

Source: An imprimitive counterexample to the primitive Gauss-sum norm is posed as an exercise
in K. S. Kedlaya, *The functional equations for Dirichlet L-functions*, Exercise 3, p. 3;
§1, p. 2 states the primitive frequency relation. <https://kskedlaya.org/18.785/funceq2.pdf>.
The full inflated prime-power spectrum and its proof are derived here. -/
public theorem inflated_gauss_spectrum (p k : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (m : ℕ) :
    let d := p^(k+1)
    (∑ x : Fin (d*p), χ (x.val : ZMod p) *
      Complex.exp (2*Real.pi*I*(x.val*m:ℕ)/(d*p:ℕ))) =
      if d ∣ m then d * χ⁻¹ ((m/d:ℕ) : ZMod p) * gaussSum χ ZMod.stdAddChar else 0 := by
  intro d; have hp : p.Prime := Fact.out; have hd : 0 < d := pow_pos hp.pos _
  have : NeZero d := ⟨hd.ne'⟩
  have prim : χ.IsPrimitive := ((Nat.dvd_prime hp).mp χ.conductor_dvd_level).resolve_left
    (fun h ↦ hχ (χ.eq_one_iff_conductor_eq_one.mpr h))
  let f (x : Fin (d*p)) := χ (x.val:ZMod p) * wave (d*p) (x.val*m)
  change ∑ x, f x = _; rw [← finProdFinEquiv.sum_comp f,Fintype.sum_prod_type_right]
  have split (a : Fin p) (j : Fin d) : f (finProdFinEquiv (j,a)) =
      (χ (a.val:ZMod p) * wave (d*p) (a.val*m)) * wave d (j.val*m) := by
    change χ ((a.val+p*j.val:ℕ):ZMod p) * wave (d*p) ((a.val+p*j.val)*m) = _
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,wave,← mul_assoc]
    rw [mul_assoc (χ _),← Complex.exp_add]; congr 2; field_simp [hd.ne',hp.ne_zero]
  simp_rw [split,← mul_sum,twisted]
  split_ifs with hm
  · obtain ⟨b,rfl⟩ := hm
    have small (a : Fin p) : wave (d*p) (a.val*(d*b)) = wave p (a.val*b) := by
      unfold wave; congr 1; push_cast; field_simp [hd.ne',hp.ne_zero]
    simp only [small,Nat.mul_div_cancel_left _ hd,← sum_mul]
    have lower := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar prim (b:ZMod p)
    unfold gaussSum at lower ⊢; rw [← (ZMod.finEquiv p).toEquiv.sum_comp] at lower
    have hh : ∑ a : Fin p, χ (a.val:ZMod p)*wave p (a.val*b) =
        χ⁻¹ (b:ZMod p) * ∑ a : ZMod p, χ a * ZMod.stdAddChar a := by
      simpa [wave_eq,fe,AddChar.mulShift_apply,mul_comm] using lower
    rw [hh]; ring
  · simp

end MathlibExt.NumberTheory
