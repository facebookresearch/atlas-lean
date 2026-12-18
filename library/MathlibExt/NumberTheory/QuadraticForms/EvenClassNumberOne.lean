/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
import MathlibExt.NumberTheory.QuadraticForms.Genera
import Mathlib.Tactic.NormNum

/-!
# Classify negative even fundamental discriminants of class number one

## References

* F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §5.1, Proposition 5.1 and its conclusion, pp. 77–78.
-/

namespace MetaMathlibExt

open BinaryQuadraticForm

private theorem class_number_gt_one {m : ℤ} (hm : m < -2) (hs : Squarefree m)
    (hmod : m % 4 = 2 ∨ m % 4 = 3) : 1 < gaussClassNumber (4 * m) := by
  have hf : IsFundamentalDiscriminant (4 * m) := Or.inr ⟨m, rfl, hs, hmod⟩
  have mem (a b c : ℤ) (hd : discrim a b c = 4 * m) (hr : IsGaussReduced a b c) :
      (a, b, c) ∈ primitiveReducedForms (4 * m) := by
    exact mem_primitiveReducedForms.mpr ⟨hr, hd,
      gcd_eq_one_of_isFundamentalDiscriminant (hd ▸ hf)⟩
  have principal := mem 1 0 (-m) (by simp [discrim]) (by
    unfold IsGaussReduced; norm_num [discrim]; omega)
  rw [← card_primitiveReducedForms, Finset.one_lt_card]
  refine ⟨(1, 0, -m), principal, ?_⟩
  rcases hmod with h | h
  · refine ⟨(2, 0, -(m / 2)), mem 2 0 (-(m / 2)) ?_ ?_, ?_⟩
    · norm_num [discrim]; omega
    · unfold IsGaussReduced; norm_num [discrim]; omega
    · intro e; have H := congrArg Prod.fst e; norm_num at H
  · refine ⟨(2, 2, (1 - m) / 2), mem 2 2 ((1 - m) / 2) ?_ ?_, ?_⟩
    · norm_num [discrim]; omega
    · unfold IsGaussReduced; norm_num [discrim]; omega
    · intro e; have H := congrArg Prod.fst e; norm_num at H

/-- **Even negative fundamental discriminants of class number one.** For a negative even
fundamental discriminant $D$, the Gauss class number is one exactly when $D=-4$ or $D=-8$.
For $D=4m$ with $m<-2$, the principal form and a primitive reduced form of leading
coefficient two already give two distinct classes.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §5.1, Proposition 5.1 and its conclusion, pp. 77–78. -/
public theorem even_fundamental_class_number_one_iff {D : ℤ} (hD : D < 0) (he : Even D)
    (hf : IsFundamentalDiscriminant D) : gaussClassNumber D = 1 ↔ D = -4 ∨ D = -8 := by
  constructor
  · intro h
    rcases hf with ⟨_, hm⟩ | ⟨m, rfl, hs, hmod⟩
    · obtain ⟨k, hk⟩ := he; omega
    · by_contra! hn
      have hm : m < -2 := by omega
      have := class_number_gt_one hm hs hmod; omega
  · rintro (rfl | rfl) <;> decide +kernel

end MetaMathlibExt
