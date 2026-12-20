/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Tactic

/-!
# The even Clifford algebra of a ternary diagonal quadratic form

For the form with coefficients $a,b,c$, the two even products of adjacent basis vectors
square to $-ab$ and $-bc$ and anticommute. Over a field with $b$ invertible they account
for the full even algebra. The coordinate formula below proves both inverse identities.

## References

* Brian Conrad, Math 210C, *Clifford algebras and spin groups*, Example 2.12, p. 8,
  <https://math.stanford.edu/~conrad/210CPage/handouts/clifford.pdf>.
-/

namespace MathlibExt.NumberTheory

open CliffordAlgebra QuaternionAlgebra Module
open scoped Quaternion

variable {K : Type*} [Field K] (a b c : K)
local notation "V" => Fin 3 → K
local notation "H" => ℍ[K,-(a*b),0,-(b*c)]
private noncomputable def form : QuadraticForm K (Fin 3 → K) :=
  QuadraticMap.weightedSumSquares K ![a,b,c]
private lemma form_apply (x : V) : form a b c x=a*x 0*x 0+b*x 1*x 1+c*x 2*x 2 := by
  simp [form,QuadraticMap.weightedSumSquares,Fin.sum_univ_three]; ring
private abbrev eps (i : Fin 3) : V := Pi.single i 1
private def prodCoord (x y : V) : H :=
  ⟨a*x 0*y 0+b*x 1*y 1+c*x 2*y 2,x 0*y 1-x 1*y 0,x 1*y 2-x 2*y 1,(x 0*y 2-x 2*y 0)/b⟩
private noncomputable def into (hb : b ≠ 0) : EvenHom (form a b c) H where
  bilin := LinearMap.mk₂ K (prodCoord a b c)
    (fun x y z ↦ by ext <;> simp [prodCoord] <;> ring)
    (fun k x y ↦ by ext <;> simp [prodCoord] <;> ring)
    (fun x y z ↦ by ext <;> simp [prodCoord] <;> ring)
    (fun k x y ↦ by ext <;> simp [prodCoord] <;> ring)
  contract x := by ext <;> simp [prodCoord,form_apply,hb] <;> ring
  contract_mid x y z := by
    change prodCoord a b c x y*prodCoord a b c y z=form a b c y • prodCoord a b c x z
    ext <;> simp [prodCoord,form_apply] <;> field_simp [hb] <;> ring
private noncomputable abbrev E := even (form a b c)
private noncomputable abbrev pair (i j : Fin 3) : E a b c :=
  (even.ι (form a b c)).bilin (eps i) (eps j)
private lemma diag (i : Fin 3) : pair a b c i i = algebraMap K _ (![a,b,c] i) := by
  rw [pair,(even.ι _).contract]; congr 1; fin_cases i <;> simp [form_apply,eps]
private lemma swap (i j : Fin 3) (ne : i ≠ j) : pair a b c i j= -pair a b c j i := by
  apply Subtype.ext; change ι _ _*ι _ _ = -(ι _ _*ι _ _)
  apply ι_mul_ι_comm_of_isOrtho
  fin_cases i <;> fin_cases j <;>
    first | contradiction | simp [QuadraticMap.IsOrtho,form_apply,eps,add_comm]
private lemma chain (i j k : Fin 3) :
    pair a b c i j*pair a b c j k=(![a,b,c] j) • pair a b c i k := by
  rw [pair,pair,(even.ι _).contract_mid]; congr 1; fin_cases j <;> simp [form_apply,eps]
private noncomputable def gens : QuaternionAlgebra.Basis (E a b c) (-(a*b)) 0 (-(b*c)) where
  i := pair a b c 0 1
  j := pair a b c 1 2
  k := b • pair a b c 0 2
  i_mul_i := by
    nth_rw 2 [swap a b c 0 1 (by decide)]; rw [mul_neg,chain,diag]
    simpa [Algebra.smul_def] using congrArg Neg.neg (Algebra.commutes b (algebraMap K (E a b c) a))
  j_mul_j := by
    nth_rw 2 [swap a b c 1 2 (by decide)]; rw [mul_neg,chain,diag]
    simpa [Algebra.smul_def] using congrArg Neg.neg (Algebra.commutes c (algebraMap K (E a b c) b))
  i_mul_j := chain a b c 0 1 2
  j_mul_i := by
    rw [swap a b c 1 2 (by decide),swap a b c 0 1 (by decide),neg_mul_neg,chain,
      swap a b c 2 0 (by decide)]; simp

/-- **The even algebra of a diagonal ternary form is the quaternion symbol on adjacent pairs.**
For the nondegenerate form $ax_1^2+bx_2^2+cx_3^2$ in characteristic different from two,
there is an algebra isomorphism from $(-ab,-bc)$ to its even Clifford algebra taking
$i,j$ to $e_1e_2,e_2e_3$. Their product is $be_1e_3$.

Source: Brian Conrad, Math 210C, *Clifford algebras and spin groups*, Example 2.12, p. 8,
<https://math.stanford.edu/~conrad/210CPage/handouts/clifford.pdf>. The handout states
the quaternion conclusion for nondegenerate ternary forms and identifies these generators
in the negative definite real example. The general symbol formula is derived here; the
coordinate proof only requires the middle coefficient to be nonzero. -/
public theorem ternary_even_clifford_quaternion (hb : b ≠ 0) :
    let Q := QuadraticMap.weightedSumSquares K ![a,b,c]
    let e (i : Fin 3) := CliffordAlgebra.ι Q (Pi.single i 1)
    ∃ f : ℍ[K,-(a*b),0,-(b*c)] ≃ₐ[K] CliffordAlgebra.even Q,
      (f ⟨0,1,0,0⟩ : CliffordAlgebra Q)=e 0*e 1 ∧
      (f ⟨0,0,1,0⟩ : CliffordAlgebra Q)=e 1*e 2 ∧
      (f ⟨0,0,0,1⟩ : CliffordAlgebra Q)=b • (e 0*e 2) := by
  let Q := form a b c
  let f := (gens a b c).liftHom
  let g := even.lift Q (into a b c hb)
  have applyF (q : H) : f q = algebraMap K _ q.re + q.imI • pair a b c 0 1 +
      q.imJ • pair a b c 1 2 + q.imK • (b • pair a b c 0 2) := rfl
  have applyG (i j : Fin 3) : g (pair a b c i j)=prodCoord a b c (eps i) (eps j) := even.lift_ι ..
  have gf : g.comp f=AlgHom.id K H := by
    apply AlgHom.ext; intro q; change g (f q)=q
    have scalar : g (algebraMap K (E a b c) q.re)=algebraMap K H q.re := g.commutes _
    rw [applyF]; simp only [map_add,scalar,map_smul,applyG]
    ext <;> simp [prodCoord,eps,hb]
  have fg : f.comp g=AlgHom.id K (E a b c) := by
    apply even.algHom_ext; apply EvenHom.ext
    apply LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3))
    intro i j; simp only [Pi.basisFun_apply]
    change f (g (pair a b c i j))=pair a b c i j
    rw [applyG,applyF]; fin_cases i <;> fin_cases j <;>
      simp [prodCoord,eps,diag,smul_smul,hb,swap a b c 1 0 (by decide),
        swap a b c 2 0 (by decide),swap a b c 2 1 (by decide)]
  refine ⟨AlgEquiv.ofAlgHom f g fg gf,?_⟩
  change (f ⟨0,1,0,0⟩ : CliffordAlgebra Q)=_ ∧ (f ⟨0,0,1,0⟩ : CliffordAlgebra Q)=_ ∧ _
  have eF (r i j k : K) := applyF (⟨r,i,j,k⟩ : H)
  change (f ⟨0,1,0,0⟩).val = _ ∧ (f ⟨0,0,1,0⟩).val = _ ∧ (f ⟨0,0,0,1⟩).val = _
  simp only [eF,map_zero,zero_add,one_smul,zero_smul,add_zero]; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.NumberTheory
