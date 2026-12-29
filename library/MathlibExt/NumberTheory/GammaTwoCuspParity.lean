/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Orbits of primitive integer vectors under the principal congruence subgroup of level two

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, Examples 2.23 and 4.2.
-/

namespace CongruenceSubgroup
open Matrix ModularGroup
open scoped MatrixGroups
private abbrev G := SL(2, ℤ)
private abbrev red : G →* SL(2, ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
private abbrev col (g : G) : Fin 2 → ℤ := fun i => g i 0
private abbrev same (u v : Fin 2 → ℤ) := ∃ k : G, k ∈ Gamma 2 ∧ k.val *ᵥ u = v
private abbrev par (u : Fin 2 → ℤ) : Fin 2 → ZMod 2 := fun i => u i
private lemma matcol (a g : G) : a.val *ᵥ col g = col (a*g) := by
  funext i; rfl
private lemma colT (h : G) : col (h*T)=col h := by
  funext i; change (h.val*T.val) i 0=_; simp [Matrix.mul_apply,Fin.sum_univ_two]

private lemma same_of_red {g h : G} (he : red g = red h) : same (col g) (col h) := by
  refine ⟨h*g⁻¹,?_,?_⟩
  · change red (h*g⁻¹)=1; rw [map_mul,map_inv,he,mul_inv_cancel]
  · rw [matcol]; simp [mul_assoc]

private lemma orbit (g h : G) : same (col g) (col h) ↔ par (col g) = par (col h) := by
  constructor
  · rintro ⟨k,hk,he⟩; rw [matcol] at he
    change red k=1 at hk
    have H : par (col (k*g))=par (col g) := by
      change (fun i => red (k*g) i 0) = fun i => red g i 0; rw [map_mul,hk,one_mul]
    rw [←H,he]
  · intro he
    have test : ∀ a b c d f h : ZMod 2, a*d-b*c=1 → a*h-f*c=1 →
        (b=f ∧ d=h) ∨ (b=a+f ∧ d=c+h) := by decide
    let u := red g; let v := red h
    have ha : u 0 0=v 0 0 := congrFun he 0
    have hc : u 1 0=v 1 0 := congrFun he 1
    have du := (det_fin_two u.val).symm.trans u.property
    have dv := (det_fin_two v.val).symm.trans v.property
    change u 0 0*u 1 1-u 0 1*u 1 0=1 at du; rw [ha,hc] at du
    rcases test _ _ _ _ _ _ du dv with ⟨hb,hd⟩|⟨hb,hd⟩
    · apply same_of_red; apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
        assumption
    · rw [← colT h]; apply same_of_red; rw [map_mul]
      have hT : (red T).val=!![1,1;0,1] := by decide +kernel
      apply SpecialLinearGroup.ext; intro i j
      change u i j = (v.val * (red T).val) i j; rw [hT]
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply,Fin.sum_univ_two] using ha
      · simpa [Matrix.mul_apply,Fin.sum_univ_two] using hb
      · simpa [Matrix.mul_apply,Fin.sum_univ_two] using hc
      · simpa [Matrix.mul_apply,Fin.sum_univ_two] using hd

private lemma width (g : G) (n : ℤ) : g*T^n*g⁻¹ ∈ Gamma 2 ↔ (2:ℤ) ∣ n := by
  have e : g*T^n*g⁻¹ ∈ Gamma 2 ↔ T^n ∈ Gamma 2 := by
    change red (g*T^n*g⁻¹)=1 ↔ red (T^n)=1
    rw [map_mul,map_mul,map_inv]; constructor
    · intro H
      calc red (T^n) = (red g)⁻¹ * (red g * red (T^n) * (red g)⁻¹) * red g := by group
           _ = 1 := by rw [H]; simp
    · intro H; rw [H]; simp
  rw [e,Gamma_mem]; simp [coe_T_zpow,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **$\Gamma(2)$-orbits of primitive integer vectors and conjugated translations.**
Let $\Gamma(2)\subseteq SL(2,\mathbb Z)$ act on $\mathbb Z^2$ by matrix-vector multiplication,
and call $(a,c)\in\mathbb Z^2$ primitive when $a$ and $c$ are coprime. Two primitive vectors
lie in the same $\Gamma(2)$-orbit exactly when they agree modulo $2$ in both entries. Every
primitive vector lies in the orbit of exactly one of $(1,0)$, $(0,1)$, $(1,1)$. For every
$g\in SL(2,\mathbb Z)$ and every integer $n$, with $T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$,
the element $gT^ng^{-1}$ lies in $\Gamma(2)$ exactly when $n$ is even.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31 (2017),
Remark 2.11 (p. 31) (not read; unverified) and Examples 2.23 (p. 38) and 4.2 (p. 48).
Example 4.2 gives the three inequivalent cusps $\infty,0,1$ of $\Gamma(2)$, and through
Remark 2.11, which writes the cusp $m/n$ as $\gamma(\infty)$ for $\gamma$ with $\gamma_{11}=m$
and $\gamma_{21}=n$, the second clause is this result for primitive vectors. Example 4.2 gives the
generator $\begin{pmatrix}1&2\\0&1\end{pmatrix}$ of the stabilizer of $\infty$ in $\Gamma(2)$,
and with the normality of $\Gamma(N)$ used in Example 2.23 this gives the third clause. -/
public theorem gamma_two_primitive_vector_orbits :
    let R : Fin 3 → Fin 2 → ℤ := ![![1,0],![0,1],![1,1]]
    let equiv := fun u v : Fin 2 → ℤ => ∃ k : SL(2, ℤ), k ∈ Gamma 2 ∧ k.val *ᵥ u = v
    (∀ u v : Fin 2 → ℤ, IsCoprime (u 0) (u 1) → IsCoprime (v 0) (v 1) →
      (equiv u v ↔ ∀ j, (u j : ZMod 2) = (v j : ZMod 2))) ∧
    (∀ u : Fin 2 → ℤ, IsCoprime (u 0) (u 1) → ∃! i, equiv u (R i)) ∧
    ∀ (g : SL(2, ℤ)) (n : ℤ), g*T^n*g⁻¹ ∈ Gamma 2 ↔ (2:ℤ) ∣ n := by
  intro R equiv
  have pc (u v : Fin 2 → ℤ) (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1)) :
      equiv u v ↔ par u = par v := by
    obtain ⟨g,hg0,hg1⟩ := hu.exists_SL2_col 0
    obtain ⟨h,hh0,hh1⟩ := hv.exists_SL2_col 0
    have eg : col g=u := by funext i; fin_cases i <;> assumption
    have eh : col h=v := by funext i; fin_cases i <;> assumption
    rw [←eg,←eh]; exact orbit _ _
  refine ⟨fun u v hu hv => (pc u v hu hv).trans funext_iff,?_,width⟩
  intro u hu
  have prim (i : Fin 3) : IsCoprime (R i 0) (R i 1) := by
    fin_cases i <;> first | exact ⟨1,0,by decide +kernel⟩ | exact ⟨0,1,by decide +kernel⟩
  have nz : ¬(par u 0=0 ∧ par u 1=0) := by
    obtain ⟨a,b,he⟩ := hu; intro ⟨h0,h1⟩
    change (u 0 : ZMod 2)=0 at h0; change (u 1 : ZMod 2)=0 at h1
    have H := congrArg (Int.castRingHom (ZMod 2)) he; simp [h0,h1] at H
  let Z : Fin 3 → Fin 2 → ZMod 2 := ![![1,0],![0,1],![1,1]]
  have hr (i : Fin 3) : par (R i)=Z i := by funext j; fin_cases i <;> fin_cases j <;> decide +kernel
  have test : ∀ a c : ZMod 2, ¬(a=0 ∧ c=0) → ∃! i, Z i 0=a ∧ Z i 1=c := by
    dsimp only [Z,ExistsUnique]; decide +kernel
  obtain ⟨i,hi,unique⟩ := test _ _ nz
  refine ⟨i,(pc _ _ hu (prim i)).mpr ?_,?_⟩
  · rw [hr]; funext j; fin_cases j <;> first | exact hi.1.symm | exact hi.2.symm
  · intro j hj; apply unique
    have H := (pc _ _ hu (prim j)).mp hj; rw [hr] at H
    exact ⟨(congrFun H 0).symm,(congrFun H 1).symm⟩

end CongruenceSubgroup
