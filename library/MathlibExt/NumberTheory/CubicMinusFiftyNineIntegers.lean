/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import MathlibExt.RingTheory.MonogenicDiscriminant
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cubic field with power discriminant minus fifty-nine

## References

* T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
  Exercise 3.18, p. 75, and Solution 3.18, p. 157.
-/

namespace MetaMathlibExt
open Polynomial Matrix NumberField
open scoped NumberField Matrix
private noncomputable abbrev f : ℚ[X] := X^3+2*X+1
private lemma mon : f.Monic := by dsimp [f]; monicity!
private lemma deg : f.natDegree=3 := by dsimp [f]; compute_degree!
private lemma irr : Irreducible f := by
  let g : ℤ[X] := X^3+2*X+1
  have hm : g.Monic := by dsimp [g]; monicity!
  have hirr : Irreducible g := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) g hm
    rw [show g.map (Int.castRingHom (ZMod 3)) = X^3+2*X+1 by simp [g]]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X^3+2*X+1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
      simp [hd]
    · intro x; simp only [IsRoot,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
      exact (show ∀ t : ZMod 3, t^3+2*t+1 ≠ 0 by decide) x
  simpa [f,g] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hirr

private def gram : Matrix (Fin 3) (Fin 3) ℤ := !![3,0,-4;0,-4,-3;-4,-3,8]
private def comp : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,-1;1,0,-2;0,1,0]

private lemma trace_table {K : Type*} [Field K] [Algebra ℚ K] (t : K)
    (e : Module.Basis (Fin 3) ℚ K) (he : ∀ i, e i = t ^ (i : ℕ)) (ht : t ^ 3 + 2 * t + 1 = 0) :
    ∀ i j : Fin 3, Algebra.trace ℚ K (t^(i:ℕ)*t^(j:ℕ)) = (gram i j:ℚ) := by
  have hc (j : Fin 3) : t*e j = (comp 0 j) • e 0 + (comp 1 j) • e 1 + (comp 2 j) • e 2 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> norm_num [comp]
    all_goals first | linear_combination ht | ring
  have hM : Algebra.leftMulMatrix e t = comp := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,hc]
    fin_cases i <;> simp [Module.Basis.repr_self]
  intro i j; rw [← pow_add,Algebra.trace_eq_matrix_trace e,map_pow,hM]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- **Integral power basis of the cubic of discriminant minus fifty-nine.**
Let $f(X)=X^3+2X+1$, $K=\mathbb Q[X]/(f)$, and $t$ the image of $X$ in $K$. The polynomial
$f$ is irreducible, the discriminant of $(1,t,t^2)$ is $-59$, and $\mathbb Z[t]$ equals the
integral closure of $\mathbb Z$ in $K$. Thus $(1,t,t^2)$ is an integral power basis.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 3.18, p. 75, and Solution 3.18, p. 157. -/
public theorem cubic_minus_fifty_nine_integral_basis :
    let p : ℚ[X] := X^3+2*X+1
    let K := AdjoinRoot p
    let t := AdjoinRoot.root p
    Irreducible p ∧ Algebra.discr ℚ (fun i : Fin 3 ↦ t^(i:ℕ)) = -59 ∧
      Algebra.adjoin ℤ {t} = integralClosure ℤ K := by
  classical
  let K := AdjoinRoot f; let t := AdjoinRoot.root f
  let : Fact (Irreducible f) := ⟨irr⟩
  let pb := AdjoinRoot.powerBasis mon.ne_zero
  let : FiniteDimensional ℚ K := pb.finite
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hd : pb.dim=3 := deg
  let e := pb.basis.reindex (finCongr hd)
  have he (i : Fin 3) : e i = t^(i:ℕ) := by rw [Module.Basis.reindex_apply,pb.basis_eq_pow]; rfl
  have ht : t^3+2*t+1 = 0 := by simpa [t,f] using AdjoinRoot.eval₂_root f
  have htab := trace_table t e he ht
  have htr : Algebra.traceMatrix ℚ (fun i : Fin 3 ↦ t^(i:ℕ)) = gram.map (Int.castRingHom ℚ) := by
    ext i j; exact htab i j
  have hD : Algebra.discr ℚ (fun i : Fin 3 ↦ t^(i:ℕ)) = -59 := by
    rw [Algebra.discr_def,htr,Matrix.det_fin_three]; decide +kernel
  have hint : IsIntegral ℤ t := by
    refine ⟨(X^3+2*X+1 : ℤ[X]),by monicity!,?_⟩
    change aeval t (X^3+2*X+1 : ℤ[X])=0
    simpa only [map_add,map_pow,map_mul,map_ofNat,aeval_X,map_one] using ht
  let u : 𝓞 K := ⟨t,hint⟩
  have htg : Algebra.traceMatrix ℤ (fun i : Fin 3 ↦ u^(i:ℕ)) = gram := by
    ext i j; apply Int.cast_injective (α := ℚ)
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.coe_trace_int]
    change Algebra.trace ℚ K ((algebraMap (𝓞 K) K) (u^(i:ℕ)*u^(j:ℕ))) = _
    rw [map_mul,map_pow,map_pow]; exact htab i j
  have hDz : Algebra.discr ℤ (fun i : Fin 3 ↦ u^(i:ℕ)) = -59 := by
    rw [Algebra.discr_def,htg,Matrix.det_fin_three]; decide +kernel
  have rank : Module.finrank ℤ (𝓞 K)=3 := (RingOfIntegers.rank K).trans (pb.finrank.trans hd)
  have htop := Algebra.adjoin_eq_top_of_squarefree_discr (Module.finBasisOfFinrankEq ℤ (𝓞 K) rank)
    u 1 0 59 ((Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 59)).squarefree)
    (by rw [hDz]; decide) (by intro z hz; simpa using hz)
  refine ⟨irr,hD,le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hint)) ?_⟩
  intro x hx
  let y : 𝓞 K := ⟨x,hx⟩
  have hy : y ∈ Algebra.adjoin ℤ {u} := htop ▸ trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
  obtain ⟨q,hq⟩ := hy
  refine ⟨q,?_⟩
  have HH := congrArg (algebraMap (𝓞 K) K) hq
  change algebraMap (𝓞 K) K (q.eval₂ (algebraMap ℤ (𝓞 K)) u) = x at HH
  rw [hom_eval₂,RingHom.ext_int ((algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)))
    (algebraMap ℤ K)] at HH
  exact HH

end MetaMathlibExt
