/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# Fractional-linear generators of the rational function field

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 9.25.
-/

open IntermediateField
open scoped IntermediateField Polynomial
namespace RatFunc
variable {F : Type*} [Field F]

private lemma lin_ne {c d : F} (h : c ≠ 0 ∨ d ≠ 0) : C c * X + C d ≠ (0 : RatFunc F) := by
  have hp : Polynomial.C c * Polynomial.X + Polynomial.C d ≠ 0 := by
    intro e; have h₀ := congrArg (fun p : F[X] => p.coeff 0) e
    have h₁ := congrArg (fun p : F[X] => p.coeff 1) e
    exact h.elim (fun hn => hn (by simpa using h₁)) (fun hn => hn (by simpa using h₀))
  simpa [algebraMap_X,algebraMap_C] using RatFunc.algebraMap_ne_zero hp

/-- **Generators of a rational function field in one variable.**
Let $F$ be a field, $X$ an indeterminate, and $u\in F(X)$. The intermediate field $F(u)$
is all of $F(X)$ exactly when $u=(aX+b)/(cX+d)$ for some $a,b,c,d\in F$ with
$ad-bc\ne0$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (2022), Example 9.25, p. 119. -/
public theorem ratfunc_generates_iff_fractional_linear (u : RatFunc F) :
    F⟮u⟯ = ⊤ ↔ ∃ a b c d : F, a * d - b * c ≠ 0 ∧
      u = (C a * X + C b) / (C c * X + C d) := by
  constructor
  · intro he
    have deg := u.finrank_eq_max_natDegree
    rw [he,IntermediateField.finrank_top] at deg
    obtain ⟨a,b,hp⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
      (p := u.num) (by omega : u.num.natDegree ≤ 1)
    obtain ⟨c,d,hq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
      (p := u.denom) (by omega : u.denom.natDegree ≤ 1)
    have hcd : c≠0 ∨ d≠0 := by by_contra! hh; exact u.denom_ne_zero (by simp [hq,hh.1,hh.2])
    have nz := lin_ne hcd
    have hu : u = (C a*X+C b)/(C c*X+C d) := by
      nth_rw 1 [←num_div_denom u]; rw [hp,hq]; simp [algebraMap_C,algebraMap_X]
    have notC (s : F) : u ≠ C s := by rintro e; simp [e] at deg
    refine ⟨a,b,c,d,?_,hu⟩; intro e
    by_cases hc : c=0
    · subst c; have hd := hcd.resolve_left (by simp)
      have ha : a=0 := (mul_eq_zero.mp (by simpa using e : a*d=0)).resolve_right hd
      exact notC (b/d) (by simpa [ha,map_div₀] using hu)
    · apply notC (a/c); rw [hu,div_eq_iff nz,map_div₀]; field_simp [hc]
      have H := congrArg (C : F →+* RatFunc F) e
      simp only [map_sub,map_mul,map_zero] at H; linear_combination -H
  · rintro ⟨a,b,c,d,hdet,hu⟩
    have nz : C c*X+C d ≠ (0 : RatFunc F) := lin_ne (by by_contra! hh; simp [hh.1,hh.2] at hdet)
    have H := (eq_div_iff nz).mp hu
    have he : u*C c-C a ≠ 0 := by
      intro hz; apply hdet; apply RatFunc.C_injective (K := F)
      rw [map_zero,map_sub,map_mul,map_mul]
      linear_combination C c*H - (C c*X+C d)*hz
    apply top_unique; rw [←RatFunc.adjoin_X (K := F),adjoin_simple_le_iff]
    have e : (X : RatFunc F)=(C b-u*C d)/(u*C c-C a) :=
      (eq_div_iff he).mpr (by linear_combination H)
    rw [e]; let S := F⟮u⟯; have h (s : F) : C s ∈ S := S.algebraMap_mem s
    have U : u ∈ S := mem_adjoin_simple_self F u
    exact S.div_mem (S.sub_mem (h b) (S.mul_mem U (h d))) (S.sub_mem (S.mul_mem U (h c)) (h a))

end RatFunc
