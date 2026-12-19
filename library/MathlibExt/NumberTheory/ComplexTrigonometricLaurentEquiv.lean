/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Complex trigonometric polynomials as a Laurent polynomial algebra

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 1, §3, Example 2, pp. 16–17.
-/

namespace MetaMathlibExt
open LaurentPolynomial
private noncomputable abbrev z (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
private noncomputable abbrev u (t : ℝ) : ℂˣ := Units.mk0 (z t) (Complex.exp_ne_zero _)
private noncomputable abbrev cs (t : ℝ) : ℂ := Real.cos t
private noncomputable abbrev sn (t : ℝ) : ℂ := Real.sin t
private noncomputable abbrev A := Algebra.adjoin ℂ ({cs,sn} : Set (ℝ → ℂ))
private noncomputable def E : LaurentPolynomial ℂ →ₐ[ℂ] (ℝ → ℂ) :=
  AlgHom.pi fun t ↦ { (eval₂ (RingHom.id ℂ) (u t)) with commutes' := fun _ ↦ eval₂_C .. }
private lemma ET (n : ℤ) (t : ℝ) : E (T n) t=z t^n := by
  change eval₂ _ (u t) (T n)=_; rw [eval₂_T,Units.val_zpow_eq_zpow_val]; rfl
private lemma EC (a : ℂ) (t : ℝ) : E (C a) t=a := eval₂_C ..
private lemma inj : Function.Injective E := by
  rw [injective_iff_map_eq_zero]; intro p hp
  obtain ⟨n,f,he⟩ := exists_T_pow p
  have hf : f=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range z)
    · rintro _ ⟨t,rfl⟩; have h := congrFun (congrArg E he) t
      change eval₂ _ (u t) (Polynomial.toLaurent f)=E (p*T n) t at h
      rw [eval₂_toLaurent,Polynomial.eval₂_id,map_mul,hp,zero_mul] at h; exact h
    · apply Set.Infinite.of_image Complex.re
      rw [← Set.range_comp]; change (Set.range (fun t : ℝ ↦ (z t).re)).Infinite
      simp only [z,Complex.exp_ofReal_mul_I_re,Real.range_cos]; exact Set.Icc_infinite (by norm_num)
  apply (isUnit_T n).mul_right_cancel; rw [← he,hf,map_zero,zero_mul]

private lemma range_eq : E.range=A := by
  let pos := E (T 1); let neg := E (T (-1))
  let c (r : ℂ) := algebraMap ℂ (ℝ → ℂ) r
  have hp : pos=cs+sn*c Complex.I := by
    funext t; change E (T 1) t=cs t+sn t*Complex.I
    rw [ET,zpow_one]; simp [z,cs,sn,Complex.exp_mul_I]
  have hn : neg=cs-sn*c Complex.I := by
    funext t; change E (T (-1)) t=cs t-sn t*Complex.I
    rw [ET,zpow_neg_one]; change (Complex.exp _)⁻¹=_
    rw [← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    simp [cs,sn,sub_eq_add_neg]
  apply le_antisymm
  · have hc : cs ∈ A := Algebra.subset_adjoin (by simp)
    have hs : sn ∈ A := Algebra.subset_adjoin (by simp)
    have H₁ : pos ∈ A := hp ▸ A.add_mem hc (A.mul_mem hs (A.algebraMap_mem _))
    have H₂ : neg ∈ A := hn ▸ A.sub_mem hc (A.mul_mem hs (A.algebraMap_mem _))
    rintro _ ⟨p,rfl⟩; change E p ∈ A
    apply LaurentPolynomial.induction_on' (motive := fun p ↦ E p ∈ A) p
    · intro x y hx hy; simpa only [map_add] using A.add_mem hx hy
    · intro n a; rw [map_mul]
      apply A.mul_mem (by rw [C_eq_algebraMap,AlgHom.commutes]; exact A.algebraMap_mem _)
      cases n with
      | ofNat k => convert A.pow_mem H₁ k using 1; rw [← map_pow,T_pow]; simp
      | negSucc k =>
        convert A.pow_mem H₂ (k+1) using 1; rw [← map_pow,T_pow]; simp [Int.negSucc_eq]
  · apply Algebra.adjoin_le; intro f hf
    have h₁ : pos ∈ E.range := ⟨_,rfl⟩; have h₂ : neg ∈ E.range := ⟨_,rfl⟩
    rcases hf with rfl|hf
    · have h : cs=c (1/2)*(pos+neg) := by
        funext t; rw [hp,hn]
        change cs t=(1/2:ℂ)*((cs t+sn t*Complex.I)+(cs t-sn t*Complex.I)); ring
      rw [h]; exact E.range.mul_mem (E.range.algebraMap_mem _) (E.range.add_mem h₁ h₂)
    · obtain rfl := Set.mem_singleton_iff.mp hf
      have h : sn=c (-Complex.I/2)*(pos-neg) := by
        funext t; rw [hp,hn]
        change sn t=(-Complex.I/2)*((cs t+sn t*Complex.I)-(cs t-sn t*Complex.I))
        linear_combination (sn t)*Complex.I_sq
      rw [h]; exact E.range.mul_mem (E.range.algebraMap_mem _) (E.range.sub_mem h₁ h₂)

private lemma units_laurent {p : LaurentPolynomial ℂ} (h : IsUnit p) :
    ∃ c : ℂ, c≠0 ∧ ∃ n : ℤ, p=C c*T n := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨a,f,hf⟩ := exists_T_pow (u:LaurentPolynomial ℂ)
  obtain ⟨b,g,hg⟩ := exists_T_pow (↑u⁻¹ : LaurentPolynomial ℂ)
  have H : f*g=Polynomial.X^(a+b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,hf,hg,Polynomial.toLaurent_X_pow,Nat.cast_add,T_add]
    calc _ = ((u:LaurentPolynomial ℂ)*↑u⁻¹)*(T a*T b) := by ring
         _ = _ := by rw [u.mul_inv,one_mul]
  obtain ⟨j,_,w,hw⟩ := (dvd_prime_pow Polynomial.prime_X (a+b)).mp
    (show f ∣ Polynomial.X^(a+b) from ⟨g,H.symm⟩)
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp w⁻¹.isUnit
  have hF : f=Polynomial.C c*Polynomial.X^j := by rw [he,← hw]; simp [mul_comm]
  refine ⟨c,hc.ne_zero,(j:ℤ)-a,?_⟩
  apply (isUnit_T (a:ℤ)).mul_right_cancel
  rw [← hf,hF,map_mul,Polynomial.toLaurent_C,Polynomial.toLaurent_X_pow,mul_T_assoc,sub_add_cancel]

/-- **Complex trigonometric polynomials are Laurent polynomials, with monomial units.**
Let $A$ be the complex algebra of functions on $\mathbb R$ generated by $t\mapsto\cos t$ and
$t\mapsto\sin t$. Evaluation at $T=e^{it}$ is a complex algebra isomorphism from
$\mathbb C[T,T^{-1}]$ to $A$. An element of $A$ is invertible exactly when it is the function
$t\mapsto c(e^{it})^n$ for a nonzero complex constant $c$ and an integer $n$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 1, §3, Example 2, pp. 16–17. The explicit unit classification is derived here. -/
public theorem complex_trigonometric_laurent_equiv :
    let S := Algebra.adjoin ℂ
      ({fun t : ℝ ↦ (Real.cos t:ℂ),fun t : ℝ ↦ (Real.sin t:ℂ)} : Set (ℝ → ℂ))
    ∃ e : LaurentPolynomial ℂ ≃ₐ[ℂ] S,
      (∀ n : ℤ, ∀ t : ℝ, (e (T n)).val t=Complex.exp (t*Complex.I)^n) ∧
      ∀ f : S, IsUnit f ↔ ∃ c : ℂ, c≠0 ∧ ∃ n : ℤ,
        ∀ t : ℝ, f.val t=c*Complex.exp (t*Complex.I)^n := by
  let e := (AlgEquiv.ofInjective E inj).trans (Subalgebra.equivOfEq _ _ range_eq)
  have ee (p : LaurentPolynomial ℂ) : (e p).val=E p := rfl
  refine ⟨e,fun n t ↦ ET n t,?_⟩
  intro f; constructor
  · intro h; obtain ⟨c,hc,n,hn⟩ := units_laurent (h.map e.symm)
    refine ⟨c,hc,n,fun t ↦ ?_⟩
    have he := congrArg (fun p ↦ (e p).val t) hn
    rw [e.apply_symm_apply,ee,map_mul,Pi.mul_apply,EC,ET] at he; exact he
  · rintro ⟨c,hc,n,h⟩; have H : f=e (C c*T n) := by
      apply Subtype.ext; funext t; rw [ee,map_mul]; exact (h t).trans (by rw [Pi.mul_apply,EC,ET])
    exact H ▸ (((isUnit_iff_ne_zero.mpr hc).map C).mul (isUnit_T n)).map e

end MetaMathlibExt
