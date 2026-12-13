/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TameSeven
open scoped Matrix
/-- The quadratic algebra in which the square of the second coordinate generator is minus one. -/
public abbrev K := QuadraticAlgebra (ZMod 7) (-1) 0
public local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private abbrev u : K := ⟨1,2⟩
private lemma fieldK : IsField K := by
  refine ⟨⟨0,1,by decide⟩,mul_comm,?_⟩; rintro ⟨a,b⟩ hn
  obtain ⟨x,y,h⟩ := (by decide +kernel : ∀ a b : F, (⟨a,b⟩:K)≠0 →
    ∃ x y : F,(⟨a,b⟩:K)*⟨x,y⟩=1) a b hn
  exact ⟨⟨x,y⟩,h⟩
private lemma primitive : orderOf u=48 := by
  apply (orderOf_eq_iff (by decide)).mpr; refine ⟨by decide +kernel,?_⟩
  intro i h hi; exact (by decide +kernel : ∀ j : Fin 48, 0 < j.val → u^j.val≠1) ⟨i,h⟩ hi
private lemma cover (z : K) (hz : z ≠ 0) : ∃ n : Fin 48,u^n.val=z := by
  obtain ⟨a,b⟩ := z
  exact (by decide +kernel : ∀ a b : F,(⟨a,b⟩:K)≠0 → ∃ n : Fin 48,u^n.val=⟨a,b⟩) a b hz
private lemma frob (z : K) : star z=z^7 := by
  obtain ⟨a,b⟩ := z; exact (by decide +kernel : ∀ a b : F, star (⟨a,b⟩:K)=(⟨a,b⟩:K)^7) a b
private abbrev C := Multiplicative (ZMod 2)
private abbrev s : C := Multiplicative.ofAdd 1
private lemma casesC (e : C) : e=1 ∨ e=s := (by decide +kernel : ∀ i : C, i=1 ∨ i=s) e
/-- Conjugation action of the group of order two on the multiplicative group. -/
public def action : Multiplicative (ZMod 2) →* MulAut Kˣ where
  toFun e := if e=1 then 1 else starMulAut
  map_one' := by simp
  map_mul' a b := by
    rcases casesC a with rfl|rfl <;> rcases casesC b with rfl|rfl <;>
      first | rfl |
        apply MulEquiv.ext; intro z; exact (star_star z).symm
/-- The nonsplit Cartan group extended by seventh powering. -/
public abbrev G := SemidirectProduct Kˣ (Multiplicative (ZMod 2)) action
private abbrev M := Matrix (Fin 2) (Fin 2) F
private def lin (z : K) : M := !![z.re,-z.im;z.im,z.re]
private def J : M := !![1,0;0,-1]
private def rot (e : C) : M := if e=1 then 1 else J
private lemma linOne : lin 1=1 := by decide +kernel
private lemma linMul (x y : K) : lin (x*y)=lin x*lin y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lin,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
private lemma linBar (x : K) : J*lin x=lin (star x)*J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J,lin,Matrix.mul_apply,Fin.sum_univ_two]
private lemma rotMul (a b : C) : rot (a*b)=rot a*rot b := by
  rcases casesC a with rfl|rfl <;> rcases casesC b with rfl|rfl <;> decide +kernel
private def lam (t : ℕ) (z : K) := z^44*(z*star z)^t
private lemma lamMul (t : ℕ) (z w : K) : lam t (z*w)=lam t z*lam t w := by
  simp only [lam,star_mul',mul_pow]; ring
private lemma pass (t : ℕ) (e : C) (v : Kˣ) :
    rot e * lin (lam t v)=lin (lam t (action e v)) * rot e := by
  rcases casesC e with rfl|rfl
  · simp [rot]
  · change J * lin (lam t v)=lin (lam t (star (v:K))) * J
    rw [linBar]; simp [lam,star_pow,mul_comm]
/-- The norm twist of the action by the forty-fourth powers and Frobenius. -/
public def representation (t : ℕ) : G →* Matrix (Fin 2) (Fin 2) (ZMod 7) where
  toFun h := lin (lam t h.left)*rot h.right
  map_one' := by simp [lam,rot,linOne]
  map_mul' a b := by
    rw [SemidirectProduct.mul_left,SemidirectProduct.mul_right,Units.val_mul,lamMul,linMul,rotMul]
    simp only [mul_assoc]; rw [←mul_assoc (rot a.right),pass,mul_assoc]
private def g : G := ⟨⟨u,u^47,by decide +kernel,by decide +kernel⟩,1⟩
private def j : G := ⟨1,s⟩
private lemma gA : representation 0 g=!![0,2;5,0] := by decide +kernel
private lemma jJ : representation 0 j=J := by decide +kernel
private lemma bar3 (x : K) : star (lam 0 x)=lam 3 x := by
  obtain ⟨a,b⟩ := x
  exact (by decide +kernel : ∀ a b : F, star (lam 0 (⟨a,b⟩:K))=lam 3 ⟨a,b⟩) a b
private lemma twist (t : Fin 6) :
    (∃ P : M, P.det≠0 ∧ ∀ h, P*representation 0 h=representation t.val h*P) ↔ t=0 ∨ t=3 := by
  constructor
  · rintro ⟨P,hp,e⟩; have d := congrArg Matrix.det (e g)
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ P.det] at d
    have h := mul_left_cancel₀ hp d
    exact (by decide +kernel : ∀ i : Fin 6, (representation 0 g).det=(representation i.val g).det →
      i=0 ∨ i=3) t h
  · rintro (rfl|rfl)
    · exact ⟨1,by decide,fun _ => by simp⟩
    · refine ⟨J,by decide +kernel,fun h => ?_⟩
      change J*(lin (lam 0 h.left)*rot h.right)=lin (lam 3 h.left)*rot h.right*J
      rw [←mul_assoc,linBar,bar3,mul_assoc,mul_assoc]
      rcases casesC h.right with e|e <;> rw [e] <;> simp [rot]
/-- Supersingular digit weight for the twist by the given power of the norm. -/
@[expose] public def weight (t : ℕ) :=
  let n := (44+8*t)%48
  1+7*min (n%7) (n/7)+max (n%7) (n/7)
private lemma irr {L : Type*} [Field L] [Algebra F L] (V : Submodule L (Fin 2 → L))
    (stable : ∀ h v, v ∈ V → ((representation 0 h).map (algebraMap F L)).mulVec v ∈ V) :
    V=⊥ ∨ V=⊤ := by
  have A (v : Fin 2 → L) (hv : v ∈ V) : ![2*v 1,5*v 0] ∈ V := by
    have h := stable g v hv; rw [gA] at h
    convert h using 1; funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct,Fin.sum_univ_two, Matrix.map_apply, map_ofNat]
  have B (v : Fin 2 → L) (hv : v ∈ V) : ![v 0,-v 1] ∈ V := by
    have h := stable j v hv; rw [jJ] at h
    convert h using 1; funext i; fin_cases i <;>
      simp [J,Matrix.mulVec,dotProduct,Fin.sum_univ_two, Matrix.map_apply]
  have nz (n : F) (h : n≠0) : algebraMap F L n≠0 := by
    simpa only [map_zero] using (algebraMap F L).injective.ne h
  have n2 : (2:L)≠0 := by simpa [map_ofNat] using nz 2 (by decide)
  have n5 : (5:L)≠0 := by simpa [map_ofNat] using nz 5 (by decide)
  by_cases h : V=⊥
  · exact Or.inl h
  right; obtain ⟨v,hv,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have axis (x : L) (hx : x≠0) (v₁ : ![x,0] ∈ V) : ![(1:L),0]∈V := by
    have e : x⁻¹ • ![x,(0:L)]=![1,0] := by funext i; fin_cases i <;> simp [hx]
    exact e ▸ V.smul_mem x⁻¹ v₁
  have first : ![(1:L),0]∈V := by
    by_cases h0 : v 0=0
    · have h1 : v 1≠0 := fun z => vn (by funext i; fin_cases i <;> assumption)
      apply axis (2*v 1) (mul_ne_zero n2 h1); simpa [h0] using A v hv
    · have e : v+![v 0,-v 1]=![2*v 0,0] := by funext i; fin_cases i <;> simp; ring
      exact axis _ (mul_ne_zero n2 h0) (e ▸ V.add_mem hv (B v hv))
  have second : ![(0:L),1]∈V := by
    have h5 : ![(0:L),5] ∈ V := by simpa using A _ first
    have e : (5:L)⁻¹ • ![0,(5:L)]=![0,1] := by funext i; fin_cases i <;> simp [n5]
    exact e ▸ V.smul_mem _ h5
  apply top_unique; intro w _
  have e : w 0 • ![(1:L),0]+w 1 • ![(0:L),1]=w := by funext i; fin_cases i <;> simp
  exact e ▸ V.add_mem (V.smul_mem _ first) (V.smul_mem _ second)
end TameSeven
open TameSeven
attribute [local instance] TameSeven.primeSeven

/-- **A quadratic self-twist and three Serre weights in characteristic seven.**
In the field with 49 elements take i²=−1 and u=1+2i. Let the units act on the underlying plane
by multiplication by their forty-fourth powers and let the involution act by seventh powering.
This representation stays irreducible after every scalar extension. The norm sends u to 5;
the initial inertia eigenvalues are 5i and 2i. Among norm twists modulo six, exactly the
zeroth and third are isomorphic to the original representation. For a tame inertia
representation with characters ψ⁴⁴ and ψ²⁰ for a level-two fundamental character ψ, with
ψ⁸ cyclotomic, the supersingular digit recipe gives the six weights
21, 5, 13, 21, 5, 13. Under the supersingular theta-cycle filtration law, starting at weight 5
gives 5, 13, 21, 5, 13, 21, 5. Neither global realization nor equality of forms is asserted.

Source: K. Ribet and W. Stein, *Lectures on Serre’s conjectures*,
[§2.2, pp. 22–24](https://wstein.org/papers/serre/ribet-stein.pdf#page=26) and
[§2.2.3, pp. 25–27](https://wstein.org/papers/serre/ribet-stein.pdf#page=29).
The finite group, digits and intertwiner are computed here. -/
public theorem a_quadratic_self_twist_and_three_serre_weights_in_characteristic_seven :
    let u : K := ⟨1,2⟩
    IsField K ∧ orderOf u=48 ∧ (∀ z : K,z≠0 → ∃ n : Fin 48, u^n.val=z) ∧
    (∀ z : K, star z=z^7) ∧ u*star u=⟨5,0⟩ ∧ u^44=⟨0,5⟩ ∧ u^20=⟨0,2⟩ ∧
    (∀ (L : Type) [Field L] [Algebra (ZMod 7) L] (V : Submodule L (Fin 2 → L)),
      (∀ h v, v ∈ V → ((representation 0 h).map (algebraMap (ZMod 7) L)).mulVec v ∈ V) →
        V=⊥ ∨ V=⊤) ∧
    (∀ t : Fin 6, (∃ P : Matrix (Fin 2) (Fin 2) (ZMod 7), P.det≠0 ∧
      ∀ h, P*representation 0 h=representation t.val h*P) ↔ t=0 ∨ t=3) ∧
    (∀ i : Fin 6, weight i.val=![21,5,13,21,5,13] i) ∧
    (∀ k : Fin 8, ∀ t : Fin 6, 2≤k.val →
      (({(k.val-1+8*t.val)%48,(7*(k.val-1)+8*t.val)%48}:Finset ℕ)={20,44} ↔
        k.val=5 ∧ (t.val=2 ∨ t.val=5))) ∧
    ∀ i : Fin 7,weight ((i.val+1)%6)=![5,13,21,5,13,21,5] i := by
  refine ⟨fieldK,primitive,cover,frob,by decide +kernel,by decide +kernel,by decide +kernel,
    fun _ _ _ => irr,twist,by decide +kernel,?_,by decide +kernel⟩
  decide +kernel

end MetaMathlibExt
