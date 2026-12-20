/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gaussian gcds associated to the roots of minus one modulo forty-one

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 6 solutions](http://www.fen.bilkent.edu.tr/~franz/nt/nthw06a.pdf),
  Spring 2005, problem 3, pp. 1–2.
-/

namespace MetaMathlibExt
open EuclideanDomain
private abbrev I : GaussianInt := ⟨0,1⟩
private abbrev D : GaussianInt := ⟨5,-4⟩
private abbrev E : GaussianInt := ⟨5,4⟩
private lemma cert (r : ℤ) (u v s t : GaussianInt) (hf : u * v = 41) (hs : u * s = r + I)
    (ht : (41 : GaussianInt) - t * (r + I) = u) (x : ℤ) (hx : (x : ZMod 41) = r) :
    Associated (EuclideanDomain.gcd ((x:GaussianInt)+I) 41) u := by
  obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff x r 41).mp hx))
  have he : (x:GaussianInt)+I=(r+I)-41*(k:GaussianInt) := by
    have H : (r:GaussianInt)-x=41*(k:GaussianInt) := by exact_mod_cast hk
    linear_combination -H
  let g := EuclideanDomain.gcd ((x:GaussianInt)+I) 41
  have ha : g ∣ (x:GaussianInt)+I := EuclideanDomain.gcd_dvd_left ..
  have hb : g ∣ (41:GaussianInt) := EuclideanDomain.gcd_dvd_right ..
  have hc : g ∣ (r:GaussianInt)+I := by
    convert dvd_add ha (hb.mul_right (k:GaussianInt)) using 1; rw [he]; ring
  apply associated_of_dvd_dvd
  · rw [← ht]; exact dvd_sub hb (hc.mul_left _)
  · apply EuclideanDomain.dvd_gcd
    · rw [he,← hs,← hf]; exact dvd_sub (dvd_mul_right ..) ((dvd_mul_right ..).mul_right _)
    · exact ⟨v,hf.symm⟩

/-- **The two Gaussian gcds attached to the square roots of minus one modulo forty-one.**
For an integer $x$, the congruence $x^2=-1$ modulo $41$ holds precisely at $x=9,-9$ modulo
$41$. In the first case a greatest common divisor of $x+i$ and $41$ in the Gaussian integers
is $5-4i$; in the second case it is $5+4i$. Gcds are determined up to Gaussian units.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 6 solutions](http://www.fen.bilkent.edu.tr/~franz/nt/nthw06a.pdf),
problem 3, pp. 1–2, computes the root $9$ and the Gaussian gcd $5-4i$ at that root. The complete
residue classification, the extension to all representatives, and the conjugate gcd are
derived here. -/
public theorem gaussian_gcd_two_roots_minus_one_mod_41 (x : ℤ) :
    ((x:ZMod 41)^2= -1 ↔ (x:ZMod 41)=9 ∨ (x:ZMod 41)= -9) ∧
      ((x:ZMod 41)=9 → Associated (EuclideanDomain.gcd ((x:GaussianInt)+⟨0,1⟩) 41) ⟨5,-4⟩) ∧
      ((x:ZMod 41)= -9 → Associated (EuclideanDomain.gcd ((x:GaussianInt)+⟨0,1⟩) 41) ⟨5,4⟩) := by
  refine ⟨(show ∀ a : ZMod 41, a^2= -1 ↔ a=9 ∨ a= -9 by decide +kernel) x,?_,?_⟩
  · intro h; exact cert 9 D E ⟨1,1⟩ 4 (by decide) (by decide) (by decide) x (by simpa using h)
  · intro h
    exact cert (-9) E D ⟨-1,1⟩ (-4) (by decide) (by decide) (by decide) x (by simpa using h)

end MetaMathlibExt
