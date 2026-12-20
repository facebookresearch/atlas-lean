/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Euclidean minimum for the degree norm on a polynomial ring

## References
* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210313121153id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf),
  Example 18.28, p. 149.
-/

namespace MetaMathlibExt
open Polynomial

/-- **The degree norm on a polynomial ring has Euclidean minimum one over its base.**
Let $k$ be a field and $a\ge2$ an integer. Give each nonzero rational function the norm
$a^{\deg f}$, using numerator degree minus denominator degree, and give zero norm zero.
The supremum over $k(t)$ of the infimum of the distances to $k[t]$ is $1/a$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210313121153id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf),
Example 18.28, p. 149, with the definition of the Euclidean minimum on p. 148. The source states
the value without proof; the proof is derived here. -/
public theorem polynomial_degree_euclidean_minimum (k : Type*) [Field k] (a : ℕ) (ha : 2 ≤ a) :
    letI := Classical.decEq (RatFunc k)
    let N (x : RatFunc k) := if x = 0 then (0 : ℝ) else (a : ℝ) ^ x.intDegree
    (⨆ x : RatFunc k, ⨅ f : k[X], N (x - algebraMap k[X] (RatFunc k) f)) = 1 / (a : ℝ) := by
  classical
  dsimp only
  let N (x : RatFunc k) := if x = 0 then (0 : ℝ) else (a : ℝ) ^ x.intDegree
  let j := algebraMap k[X] (RatFunc k)
  let D (x : RatFunc k) := ⨅ f : k[X], N (x - j f)
  change (⨆ x, D x) = _
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have ha0 : 0 < (a : ℝ) := zero_lt_one.trans_le ha'
  have nj {f : k[X]} (h : f ≠ 0) : j f ≠ 0 :=
    (map_ne_zero_iff j (RatFunc.algebraMap_injective k)).mpr h
  have eqn (f g : k[X]) (hg : g ≠ 0) (hq : f ≠ 0) :
      (j f / j g).intDegree = (f.natDegree : ℤ) - g.natDegree := by
    rw [RatFunc.intDegree_div (nj hq) (nj hg), RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
  have upper (x : RatFunc k) : D x ≤ 1 / (a : ℝ) := by
    have lower : BddBelow (Set.range (fun f : k[X] ↦ N (x - j f))) := by
      refine ⟨0, ?_⟩; rintro _ ⟨f, rfl⟩; change 0 ≤ N _
      dsimp [N]; split
      · exact le_rfl
      · exact zpow_nonneg ha0.le _
    apply (ciInf_le lower (x.num / x.denom)).trans
    have ident : x - j (x.num / x.denom) = j (x.num % x.denom) / j x.denom := by
      have e := congrArg j (EuclideanDomain.mod_add_div x.num x.denom)
      rw [map_add, map_mul] at e
      conv_lhs => lhs; rw [← RatFunc.num_div_denom x]
      change j x.num / j x.denom - _ = _
      field_simp [nj x.denom_ne_zero]; linear_combination -e
    rw [ident]; by_cases h : x.num % x.denom = 0
    · simp [h, N]
    · dsimp only [N]
      rw [ite_eq_right (div_ne_zero (nj h) (nj x.denom_ne_zero)), eqn _ _ x.denom_ne_zero h]
      have H := natDegree_lt_natDegree h (degree_mod_lt x.num x.denom_ne_zero)
      simpa using zpow_le_zpow_right₀ ha' (show (x.num % x.denom).natDegree -
        (x.denom.natDegree : ℤ) ≤ -1 by omega)
  refine le_antisymm (ciSup_le upper) ((le_trans ?_ (le_ciSup ⟨_, Set.forall_mem_range.mpr upper⟩
    ((RatFunc.X : RatFunc k)⁻¹))))
  apply le_ciInf; intro f
  have h : (1 - X * f : k[X]) ≠ 0 := by
    intro h; have H := congrArg (Polynomial.eval 0) h; simp at H
  have hx : (RatFunc.X : RatFunc k)⁻¹ - j f = j (1 - X*f) / j X := by
    rw [map_sub, map_one, map_mul, ← RatFunc.algebraMap_X]
    change (j X)⁻¹ - j f = (1 - j X * j f) / j X; field_simp [nj X_ne_zero]
  rw [hx]; dsimp only [N]
  rw [ite_eq_right (div_ne_zero (nj h) (nj X_ne_zero)), eqn _ _ X_ne_zero h, natDegree_X]
  simpa using zpow_le_zpow_right₀ ha' (show (-1 : ℤ) ≤ ((1-X*f).natDegree : ℤ)-1 by omega)

end MetaMathlibExt
