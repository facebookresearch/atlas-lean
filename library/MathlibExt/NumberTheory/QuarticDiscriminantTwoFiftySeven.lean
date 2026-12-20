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
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quartic field of prime discriminant 257

## References

* P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
  September 2026, §4, Exercise 21, p. 50.
-/

namespace MetaMathlibExt
set_option maxRecDepth 4096
open Polynomial Matrix NumberField
open scoped NumberField Matrix
private noncomputable abbrev f : ℚ[X] := X^4+X^2+X+1
private lemma mon : f.Monic := by dsimp [f]; monicity!
private lemma deg : f.natDegree=4 := by dsimp [f]; compute_degree!
private lemma mod_three_irred : Irreducible (X^4+X^2+X+1 : (ZMod 3)[X]) := by
  let F : (ZMod 3)[X] := X^4+X^2+X+1
  have hd : F.natDegree=4 := by dsimp [F]; compute_degree!
  have hm : F.Monic := by dsimp [F]; monicity!
  change Irreducible F
  apply (hm.irreducible_iff_lt_natDegree_lt (by intro he; simp [he] at hd)).mpr
  intro q hq hsmall hdiv; rw [Finset.mem_Ioc,hd] at hsmall
  by_cases h₁ : q.natDegree=1
  · let x := -q.coeff 0
    have hroot : q.eval x=0 := by
      rw [q.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
      have hc : q.coeff 1=1 := h₁ ▸ hq.coeff_natDegree
      simp [Finset.sum_range_succ,hc,x]
    have hh := (Polynomial.evalRingHom x).map_dvd hdiv
    change q.eval x ∣ F.eval x at hh; rw [hroot,zero_dvd_iff] at hh
    exact (show ∀ t : ZMod 3, t^4+t^2+t+1 ≠ 0 by decide) x (by simpa [F] using hh)
  · have h₂ : q.natDegree=2 := by omega
    let a := q.coeff 1; let b := q.coeff 0
    let A := QuadraticAlgebra (ZMod 3) (-b) (-a); let w : A := QuadraticAlgebra.omega
    have H (a b : ZMod 3) : let w : QuadraticAlgebra (ZMod 3) (-b) (-a) := QuadraticAlgebra.omega
        w^4+w^2+w+1 ≠ 0 := by
      exact (show ∀ a b : ZMod 3,
        let v : QuadraticAlgebra (ZMod 3) (-b) (-a) := QuadraticAlgebra.omega
        v^4+v^2+v+1 ≠ 0 by decide +kernel) a b
    have hc : q.coeff 2=1 := h₂ ▸ hq.coeff_natDegree
    have he : q=C b + C a*X + X^2 := by
      nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
      simp [Finset.sum_range_succ,hc,a,b]
    have hz : aeval w q=0 := by
      rw [he]; simp only [map_add,map_mul,aeval_C,aeval_X,map_pow]
      change (⟨b,0⟩ : A) + ⟨a,0⟩ * ⟨0,1⟩ + (⟨0,1⟩ : A)^2=0
      apply QuadraticAlgebra.ext
      · change b+(a*0+(-b)*0*1)+(0*0+(-b)*1*1)=0; ring
      · change 0+(a*1+0*0+(-a)*0*1)+(0*1+1*0+(-a)*1*1)=0; ring
    have hh := (aeval w).toRingHom.map_dvd hdiv
    change aeval w q ∣ aeval w F at hh; rw [hz,zero_dvd_iff] at hh
    exact H a b (by simpa [F] using hh)

private lemma irr : Irreducible f := by
  let g : ℤ[X] := X^4+X^2+X+1
  have hm : g.Monic := by dsimp [g]; monicity!
  have hi : Irreducible g := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) g hm
    simpa [g] using mod_three_irred
  simpa [g,f] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

private def gram : Matrix (Fin 4) (Fin 4) ℤ := !![4,0,-2,-3;0,-2,-3,-2;-2,-3,-2,5;-3,-2,5,7]
private def comp : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,-1;1,0,0,-1;0,1,0,-1;0,0,1,0]

private lemma trace_table {K : Type*} [Field K] [Algebra ℚ K] (t : K)
    (e : Module.Basis (Fin 4) ℚ K) (he : ∀ i, e i = t ^ (i : ℕ)) (ht : t ^ 4 + t ^ 2 + t + 1 = 0) :
    ∀ i j : Fin 4, Algebra.trace ℚ K (t^(i:ℕ)*t^(j:ℕ)) = (gram i j:ℚ) := by
  have hc (j : Fin 4) : t*e j =
       (comp 0 j) • e 0 + (comp 1 j) • e 1 + (comp 2 j) • e 2 + (comp 3 j) • e 3 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> norm_num [comp]
    all_goals first | linear_combination ht | ring
  have hM : Algebra.leftMulMatrix e t = comp := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,hc]
    fin_cases i <;> simp [Module.Basis.repr_self]
  intro i j; rw [← pow_add,Algebra.trace_eq_matrix_trace e,map_pow,hM]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- **Power sums and integral basis of the quartic of discriminant 257.**
Let $f=X^4+X^2+X+1$, $K=\mathbb Q[X]/(f)$ and $t$ the residue of $X$. The polynomial is
irreducible. Its root power sums, equivalently the rational traces of $t^k$ for $0\le k\le6$,
are $4,0,-2,-3,-2,5,7$. The discriminant of $(1,t,t^2,t^3)$ is $257$ and the full ring of
integers of $K$ is $\mathbb Z[t]$.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§4, Exercise 21, p. 50. The numerical values are derived here. -/
public theorem quartic_discriminant_257 :
    let p : ℚ[X] := X^4+X^2+X+1
    let K := AdjoinRoot p
    let t := AdjoinRoot.root p
    Irreducible p ∧ (∀ k : Fin 7, Algebra.trace ℚ K (t^(k:ℕ)) = ![4,0,-2,-3,-2,5,7] k) ∧
      Algebra.discr ℚ (fun i : Fin 4 ↦ t^(i:ℕ)) = 257 ∧
      Algebra.adjoin ℤ {t} = integralClosure ℤ K := by
  classical
  let K := AdjoinRoot f; let t := AdjoinRoot.root f
  let : Fact (Irreducible f) := ⟨irr⟩
  let pb := AdjoinRoot.powerBasis mon.ne_zero
  let : FiniteDimensional ℚ K := pb.finite
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hd : pb.dim=4 := deg
  let e := pb.basis.reindex (finCongr hd)
  have he (i : Fin 4) : e i = t^(i:ℕ) := by rw [Module.Basis.reindex_apply,pb.basis_eq_pow]; rfl
  have ht : t^4+t^2+t+1 = 0 := by simpa [t,f] using AdjoinRoot.eval₂_root f
  have htab := trace_table t e he ht
  have htr : Algebra.traceMatrix ℚ (fun i : Fin 4 ↦ t^(i:ℕ)) = gram.map (Int.castRingHom ℚ) := by
    ext i j; exact htab i j
  have hD : Algebra.discr ℚ (fun i : Fin 4 ↦ t^(i:ℕ)) = 257 := by
    rw [Algebra.discr_def,htr]; decide +kernel
  have hint : IsIntegral ℤ t := by
    refine ⟨(X^4+X^2+X+1 : ℤ[X]),by monicity!,?_⟩
    change aeval t (X^4+X^2+X+1 : ℤ[X])=0
    simpa only [map_add,map_pow,map_mul,map_ofNat,aeval_X,map_one] using ht
  let u : 𝓞 K := ⟨t,hint⟩
  have htg : Algebra.traceMatrix ℤ (fun i : Fin 4 ↦ u^(i:ℕ)) = gram := by
    ext i j; apply Int.cast_injective (α := ℚ)
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.coe_trace_int]
    change Algebra.trace ℚ K ((algebraMap (𝓞 K) K) (u^(i:ℕ)*u^(j:ℕ))) = _
    rw [map_mul,map_pow,map_pow]; exact htab i j
  have hDz : Algebra.discr ℤ (fun i : Fin 4 ↦ u^(i:ℕ)) = 257 := by
    rw [Algebra.discr_def,htg]; decide +kernel
  have rank : Module.finrank ℤ (𝓞 K)=4 := (RingOfIntegers.rank K).trans (pb.finrank.trans hd)
  have htop := Algebra.adjoin_eq_top_of_squarefree_discr (Module.finBasisOfFinrankEq ℤ (𝓞 K) rank)
    u 1 0 257 ((Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 257)).squarefree)
    (by rw [hDz]; decide) (by intro z hz; simpa using hz)
  have hsum (k : Fin 7) : Algebra.trace ℚ K (t^(k:ℕ)) = ![4,0,-2,-3,-2,5,7] k := by
    have H (i j : Fin 4) : Algebra.trace ℚ K (t^((i:ℕ)+(j:ℕ))) = (gram i j:ℚ) := by
      simpa only [pow_add] using htab i j
    fin_cases k
    · exact (H 0 0).trans (by decide +kernel)
    · exact (H 1 0).trans (by decide +kernel)
    · exact (H 2 0).trans (by decide +kernel)
    · exact (H 3 0).trans (by decide +kernel)
    · exact (H 3 1).trans (by decide +kernel)
    · exact (H 3 2).trans (by decide +kernel)
    · exact (H 3 3).trans (by decide +kernel)
  refine ⟨irr,hsum,hD,le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hint)) ?_⟩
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
