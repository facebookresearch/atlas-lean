/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# Coefficients of polynomial-character L-functions

Division by a monic modulus partitions the monic polynomials of any sufficiently large
degree into equally large residue classes. For modulus the square of the indeterminate,
the constant and linear terms instead completely describe its unit group.

## References

* Keith Conrad, *L-functions for Gauss and Jacobi sums*, §2, pp. 1–3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial AdjoinRoot Finset

private abbrev MPs (F : Type*) [Field F] (n : ℕ) := {f : F[X] // f.Monic ∧ f.natDegree=n}
private noncomputable instance {F : Type*} [Field F] [Fintype F] (n : ℕ) : Fintype (MPs F n) :=
  Fintype.ofEquiv _ ((monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv).symm
private lemma low {F : Type*} [Field F] {M : F[X]} (hM : M.Monic) (u : AdjoinRoot M) :
    (modByMonicHom hM u).degree < M.degree := by
  induction u using AdjoinRoot.induction_on with | ih f => simpa using degree_modByMonic_lt f hM
private noncomputable def decomp {F : Type*} [Field F] {M : F[X]} (hM : M.Monic) (d : ℕ) :
    MPs F (M.natDegree+d) ≃ (MPs F d × AdjoinRoot M) where
  toFun f := (⟨f.val /ₘ M,by
                 apply leadingCoeff_divByMonic_of_monic hM _ |>.trans f.property.1
                 rw [degree_eq_natDegree hM.ne_zero,degree_eq_natDegree f.property.1.ne_zero,
                   f.property.2]; exact_mod_cast Nat.le_add_right _ _,by
                 rw [natDegree_divByMonic _ hM,f.property.2,Nat.add_sub_cancel_left]⟩,mk M f.val)
  invFun v := ⟨modByMonicHom hM v.2 + M*v.1.val,by
    have hlt : (modByMonicHom hM v.2).degree < (M*v.1.val).degree :=
      (low hM _).trans_le (by
        rw [degree_mul,degree_eq_natDegree hM.ne_zero,degree_eq_natDegree v.1.property.1.ne_zero]
        exact_mod_cast Nat.le_add_right _ _)
    exact ⟨(by rw [add_comm]; exact (hM.mul v.1.property.1).add_of_left hlt),by
      rw [natDegree_add_eq_right_of_degree_lt hlt,natDegree_mul hM.ne_zero v.1.property.1.ne_zero,
        v.1.property.2]⟩⟩
  left_inv f := Subtype.ext (by simp [modByMonic_add_div])
  right_inv v := Prod.ext (Subtype.ext (div_modByMonic_unique _ _ hM ⟨rfl,low hM _⟩).1)
    (by simp [AdjoinRoot.mk_leftInverse hM _])

/-- **A nonprincipal polynomial character has no coefficients at or above the modulus degree.**
For a nonconstant polynomial modulus $M$ over a finite field, extend a nonprincipal complex
character of the quotient's units by zero on nonunits. Its sum over monic polynomials of
degree $n$ is zero for $n\ge\deg M$. Here the modulus is given its monic representative.

Source: Keith Conrad, *L-functions for Gauss and Jacobi sums*, Theorem 2.1 and proof, pp. 1–2,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf>. -/
public theorem polynomial_character_cutoff {F : Type*} [Field F] [Finite F] (M : F[X])
    (hM : M.Monic) (η : MulChar (AdjoinRoot M) ℂ) (hη : η ≠ 1) (n : ℕ) (hn : M.natDegree ≤ n)
    [Fintype {f : F[X] // f.Monic ∧ f.natDegree = n}] :
    ∑ f : {f : F[X] // f.Monic ∧ f.natDegree=n}, η (AdjoinRoot.mk M f.val) = 0 := by
  classical let _ := Fintype.ofFinite F
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  have : Finite (AdjoinRoot M) := by
    have := (powerBasis hM.ne_zero).finite; exact Module.finite_of_finite F
  let _ := Fintype.ofFinite (AdjoinRoot M)
  rw [← show ∑ v : MPs F d × AdjoinRoot M, η v.2 = 0 by
          rw [Fintype.sum_prod_type]; simp [η.sum_eq_zero_of_ne_one hη]]
  exact (decomp hM d).sum_comp (fun v ↦ η v.2)

private abbrev Q (F : Type*) [Field F] := AdjoinRoot ((X:F[X])^2)
private noncomputable abbrev t {F : Type*} [Field F] : Q F := root (X^2)
private noncomputable abbrev cc {F : Type*} [Field F] := of ((X:F[X])^2)
private lemma nil {F : Type*} [Field F] : (t:Q F)^2 = 0 := by
  change (mk ((X:F[X])^2) X)^2=0; rw [← map_pow,AdjoinRoot.mk_self]
private noncomputable def form {F : Type*} [Field F] (a : Fˣ) (b : F) : Q F := cc a.val*(1+cc b*t)
private noncomputable def pairHom (F : Type*) [Field F] : Fˣ × Multiplicative F →* Q F where
  toFun v := form v.1 v.2.toAdd
  map_one' := by simp [form]
  map_mul' v w := by
    change form (v.1*w.1) (v.2.toAdd+w.2.toAdd) = _
    simp only [form,Units.val_mul,map_mul,map_add]; linear_combination
      -cc v.1.val*cc w.1.val*cc v.2.toAdd*cc w.2.toAdd*(nil (F := F))
private lemma injLow {F : Type*} [Field F] {a b c d : F}
    (h : cc a + cc b * t = cc c + cc d * t) : a=c ∧ b=d := by
  let m := (X:F[X])^2; have hm : m.Monic := monic_X_pow _
  have aux (u v : F) : modByMonicHom hm (cc u+cc v*t) = C u+C v*X := by
    have H : mk m (C u+C v*X) = cc u+cc v*t := by simp [m,cc,t]
    rw [← H,modByMonicHom_mk,modByMonic_eq_self_iff hm |>.mpr]; dsimp [m]; compute_degree!
  have E := congrArg (modByMonicHom hm) h; rw [aux,aux] at E
  exact ⟨by simpa [coeff_C_mul] using congrArg (fun f : F[X] ↦ f.coeff 0) E,
    by simpa [coeff_C_mul] using congrArg (fun f : F[X] ↦ f.coeff 1) E⟩
private lemma ontoLow {F : Type*} [Field F] (z : Q F) : ∃ a b : F, z=cc a+cc b*t := by
  let m := (X:F[X])^2; have hm : m.Monic := monic_X_pow _
  let f := modByMonicHom hm z
  refine ⟨f.coeff 0,f.coeff 1,?_⟩; have hd := low hm z
  have h1 : f.natDegree ≤ 1 := by
    by_cases H : f=0; · simp [H]
    have h2 : f.degree < (2:ℕ) := by simpa [m,f] using hd
    have := (natDegree_lt_iff_degree_lt H).mpr h2; omega
  have H := congrArg (mk m) (eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le h1))
  rw [show mk m f=z from mk_leftInverse hm z] at H
  simpa only [map_add,map_mul,mk_C,mk_X,add_comm] using H
private lemma unitPair (F : Type*) [Field F] : Function.Bijective (pairHom F).toHomUnits := by
  constructor
  · intro v w h
    have H := congrArg Units.val h
    change form v.1 v.2.toAdd = form w.1 w.2.toAdd at H
    simp only [form,mul_add,mul_one,← mul_assoc,← map_mul] at H
    obtain ⟨ha,hb⟩ := injLow H
    apply Prod.ext (Units.ext ha); change v.2.toAdd=w.2.toAdd; rw [ha] at hb
    exact mul_left_cancel₀ w.1.ne_zero hb
  · intro z; obtain ⟨a,b,h⟩ := ontoLow z.val
    have ha : a ≠ 0 := by
      intro e; subst a; simp only [map_zero,zero_add] at h
      have hz : z.val^2=0 := by rw [h,mul_pow,nil,mul_zero]
      have : Nontrivial (Q F) := AdjoinRoot.nontrivial ((X:F[X])^2) (by simp)
      exact (z.isUnit.pow 2).ne_zero hz
    refine ⟨(Units.mk0 a ha,Multiplicative.ofAdd (b/a)),Units.ext ?_⟩
    change form (Units.mk0 a ha) (b/a) = z.val; rw [h]
    simp [form,mul_add,← mul_assoc,← map_mul,mul_div_cancel₀ _ ha]

private noncomputable def line {F : Type*} [Field F] : F ≃ MPs F 1 where
  toFun c := ⟨X+C c,monic_X_add_C _,natDegree_X_add_C _⟩
  invFun f := f.val.coeff 0
  left_inv c := by simp
  right_inv f := Subtype.ext (by simpa [f.property.1.leadingCoeff,f.property.2,← coeff_natDegree]
    using (eq_X_add_C_of_degree_eq_one (show f.val.degree=1 by
      rw [degree_eq_natDegree f.property.1.ne_zero,f.property.2]; rfl)).symm)

/-- **The polynomial-character L-series of modulus T squared.**
Write a unit as $a(1+bT)$ modulo $T^2$. This identifies the unit group with the product of
the multiplicative and additive groups of the field. If its nontrivial character has value
$\chi(a)\psi(b)$ in these coordinates, its formal L-series is $1+G(\chi^{-1},\psi)u$,
where $G(\rho,\psi)=\sum_x\rho(x)\psi(x)$ uses zero extension for multiplicative characters.

Source: Keith Conrad, *L-functions for Gauss and Jacobi sums*, §2, Theorems 2.1–2.2 and
(2.1)–(2.2), pp. 1–3, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf>.
With the displayed value on $a(1+bT)$, the Gauss sum uses the inverse multiplicative character. -/
public theorem polynomial_character_gauss_series {F : Type*} [Field F] [Fintype F] :
    ∃ E : (Fˣ × Multiplicative F) ≃* (AdjoinRoot ((X:F[X])^2))ˣ,
      (∀ a b, (E (a,Multiplicative.ofAdd b)).val = of (X^2) a.val*(1+of (X^2) b*root (X^2))) ∧
      ∀ (η : MulChar (AdjoinRoot ((X:F[X])^2)) ℂ), η ≠ 1 → ∀ (χ : MulChar F ℂ) (ψ : AddChar F ℂ),
        (∀ a b, η (E (a,Multiplicative.ofAdd b)).val = χ a.val*ψ b) →
        ∀ (n : ℕ) [Fintype {f : F[X] // f.Monic ∧ f.natDegree=n}],
          ∑ f : {f : F[X] // f.Monic ∧ f.natDegree=n}, η (mk (X^2) f.val) =
            if n=0 then 1 else if n=1 then gaussSum χ⁻¹ ψ else 0 := by
  classical let E := MulEquiv.ofBijective (pairHom F).toHomUnits (unitPair F)
  refine ⟨E,fun _ _ ↦ rfl,?_⟩; intro η hη χ ψ hc n inst
  cases n with
  | zero =>
    let o : MPs F 0 := ⟨1,monic_one,natDegree_one⟩
    have hs (a : MPs F 0) : a=o := by
      apply Subtype.ext; change a.val=1
      have co : a.val.coeff 0=1 := by
        simpa only [a.property.2] using (a.val.coeff_natDegree.trans a.property.1.leadingCoeff)
      rw [eq_C_of_natDegree_eq_zero a.property.2,co,map_one]
    rw [sum_eq_single o]; · simp [o]
    · intro a _ h; exact (h (hs a)).elim
    · simp
  | succ n => cases n with
    | succ n =>
      simpa using polynomial_character_cutoff ((X:F[X])^2) (monic_X_pow _) η hη (n+2) (by simp)
    | zero =>
      simp only [Nat.reduceEqDiff,ite_false,ite_true]
      rw [← (line (F := F)).sum_comp (fun f ↦ η (mk (X^2) f.val))]
      have single (c : F) : η (mk (X^2) ((line c).val)) = χ c * ψ c⁻¹ := by
        change η (mk (X^2) (X+C c)) = _; rw [map_add,mk_X,mk_C]; by_cases h : c=0
        · subst c; simp only [map_zero,add_zero,MulChar.map_zero,zero_mul]; apply η.map_nonunit
          intro U; have N : Nontrivial (Q F) := AdjoinRoot.nontrivial ((X:F[X])^2) (by simp)
          exact (U.pow 2).ne_zero (nil (F := F))
        · have H := hc (Units.mk0 c h) c⁻¹
          change η (cc c*(1+cc c⁻¹*t)) = _ at H
          simpa [mul_add,← mul_assoc,← map_mul,h,add_comm,t,cc] using H
      simp_rw [single]; let invE : F ≃ F := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
      rw [← invE.sum_comp (fun c ↦ χ c*ψ c⁻¹)]
      simp [invE,gaussSum,MulChar.inv_apply']

end MathlibExt.NumberTheory
