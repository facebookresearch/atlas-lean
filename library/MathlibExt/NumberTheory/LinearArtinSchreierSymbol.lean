/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# A linear Artin–Schreier symbol modulo an irreducible polynomial

In characteristic two a quadratic additive equation is solvable precisely on the kernel
of the absolute trace, with two solutions there. Transitivity of trace and the trace of a
power-basis generator reduce a linear right hand side to two leading coefficients.

## References

* Keith Conrad, *Quadratic reciprocity in characteristic 2*, Theorems 2.3, 3.8 and 3.10,
  Example 3.12, <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRchar2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial Finset

private def AS (E : Type*) [Field E] [CharP E 2] : E →+ E where
  toFun x := x^2+x
  map_zero' := by simp
  map_add' x y := by rw [add_pow_char ..]; abel

private lemma counts {E : Type*} [Field E] [Finite E] [CharP E 2] [Algebra (ZMod 2) E] (u : E) :
    Nat.card {x : E // x^2+x=u} = if Algebra.trace (ZMod 2) E u=0 then 2 else 0 := by
  classical
  let _ := Fintype.ofFinite E
  let t := (Algebra.trace (ZMod 2) E).toAddMonoidHom
  have kerAS : ((AS E).ker : Set E) = {0,1} := by
    ext x; change (x^2+x=0) ↔ x ∈ ({0,1} : Set E)
    rw [show x^2+x=x*(x+1) by ring,mul_eq_zero,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
    simp
  have kerCard : Nat.card (AS E).ker = 2 := by
    change Nat.card ↥((AS E).ker : Set E)=2; rw [kerAS]; simp
  have hSq (x : E) : t (x^2)=t x ^2 := by
    apply (FaithfulSMul.algebraMap_injective (ZMod 2) E); dsimp [t]
    rw [map_pow (algebraMap (ZMod 2) E),FiniteField.algebraMap_trace_eq_sum_pow,
      FiniteField.algebraMap_trace_eq_sum_pow,
      sum_pow_char]; apply sum_congr rfl; intro j _; rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have incl : (AS E).range ≤ t.ker := by
    rintro _ ⟨x,rfl⟩; change t (x^2+x) = 0; rw [map_add,hSq]
    have hz : ∀ a : ZMod 2, a^2+a=0 := by decide
    exact hz _
  have c1 := AddSubgroup.card_ker_mul_card_range (AS E)
  have c2 := AddSubgroup.card_ker_mul_card_of_surjective
    (show Function.Surjective t from Algebra.trace_surjective (ZMod 2) E)
  rw [kerCard] at c1; rw [Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card] at c2
  have equal : ((AS E).range : Set E) = (t.ker : Set E) := by
    apply Set.eq_of_subset_of_card_le incl
    simp only [← Nat.card_eq_fintype_card]
    change Nat.card t.ker ≤ Nat.card (AS E).range; omega
  change Nat.card {x : E // x^2+x=u} = if t u=0 then 2 else 0
  by_cases hu : t u = 0
  · have hin : u ∈ (AS E).range := by change u ∈ ((AS E).range : Set E); rw [equal]; exact hu
    obtain ⟨a,ha⟩ := hin
    let equiv : {x : E // x^2+x=u} ≃ (AS E).ker :=
      { toFun := fun x ↦ ⟨x.val-a,by
          change AS E (x.val-a)=0; rw [map_sub,ha]; exact sub_eq_zero.mpr x.property⟩
        invFun := fun x ↦ ⟨x.val+a,by change AS E (x.val+a)=u; rw [map_add,x.property,ha,zero_add]⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel ..)
        right_inv := fun x ↦ Subtype.ext (add_sub_cancel_right ..) }
    rw [ite_eq_left hu,Nat.card_congr equiv,kerCard]
  · rw [ite_eq_right hu]; have : IsEmpty {x : E // x^2+x=u} :=
      ⟨fun x ↦ hu (incl (show u ∈ (AS E).range from ⟨x.val,x.property⟩))⟩
    simp

/-- **The Artin–Schreier symbol of a linear polynomial and its quadratic fibers.**
Let $F$ be a finite field of characteristic two, $P$ an irreducible polynomial of degree $d$,
and $a_d,a_{d-1}$ its leading and next coefficients. Write $t$ for the residue of $T$ in
$E=F[T]/(P)$. The absolute trace of $u=c_0+c_1t$ is
$w=d\operatorname{Tr}(c_0)+\operatorname{Tr}(c_1a_{d-1}/a_d)$ in $\mathbb F_2$. The equation
$x^2+x=u$ in $E$ has two solutions for $w=0$ and none for $w=1$.

Source: Keith Conrad, *Quadratic reciprocity in characteristic 2*, Theorem 2.3, p. 3,
Theorems 3.8 and 3.10, p. 7, and Example 3.12, p. 8,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRchar2.pdf>. -/
public theorem linear_artin_schreier_symbol {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (P : F[X]) [Fact (Irreducible P)] (c₀ c₁ : F) :
    let E := AdjoinRoot P
    let u := algebraMap F E c₀ + algebraMap F E c₁ * AdjoinRoot.root P
    let w := (P.natDegree : ZMod 2) * Algebra.trace (ZMod 2) F c₀ +
      Algebra.trace (ZMod 2) F (c₁ * P.nextCoeff / P.leadingCoeff)
    Algebra.trace (ZMod 2) E u = w ∧ Nat.card {x : E // x^2+x=u} = if w=0 then 2 else 0 := by
  intro E u w; have hP : P ≠ 0 := (Fact.out : Irreducible P).ne_zero
  let pb := AdjoinRoot.powerBasis hP
  have : FiniteDimensional F E := pb.finite
  have : Finite E := Module.finite_of_finite F
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  have hr : Algebra.trace F E (AdjoinRoot.root P) = P.nextCoeff / P.leadingCoeff := by
    have H := pb.trace_gen_eq_nextCoeff_minpoly
    rw [show pb.gen=AdjoinRoot.root P by rfl,AdjoinRoot.minpoly_root hP,mul_comm,nextCoeff_C_mul,
      CharTwo.neg_eq] at H
    simpa [div_eq_mul_inv,mul_comm] using H
  have deg : Module.finrank F E = P.natDegree := pb.finrank
  have H : Algebra.trace (ZMod 2) E u = w := by
    rw [← Algebra.trace_trace (S := F) u]; dsimp only [u,w]
    rw [map_add,Algebra.trace_algebraMap,← Algebra.smul_def,map_smul,hr,deg,smul_eq_mul,
      map_add]; simp [← nsmul_eq_mul,map_nsmul,div_eq_mul_inv,mul_assoc]
  exact ⟨H,by rw [counts,H]⟩

end MathlibExt.NumberTheory
