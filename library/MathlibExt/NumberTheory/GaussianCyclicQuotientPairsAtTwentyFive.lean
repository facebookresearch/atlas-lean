/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GaussianQuotients
open Complex
public abbrev V := ℤ×ℤ
public def u (i : Fin 30) : V := if i.val<25 then (1,i.val) else (5*((i.val:ℤ)-25),1)
public def w (i : Fin 30) : V := if i.val<25 then (0,25) else (-25,0)
public def det (a b : V) := a.1*b.2-a.2*b.1
public def gm (a b : V) : V := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
private def scale (d : ℤ) (a : V) : V := (d*a.1,d*a.2)
private def comb (i : Fin 30) (a : V) : V := (a.1*(u i).1+a.2*(w i).1,a.1*(u i).2+a.2*(w i).2)
private lemma area : ∀ i,det (u i) (w i)=25 := by decide +kernel
public def ga (v : V) : ℂ := v.1+(v.2:ℂ)*I
public def lattice (i : Fin 30) : Set ℂ := Set.range (fun a:V => ga (comb i a))
private lemma gc (i : Fin 30) (a : V) : ga (comb i a)=(a.1:ℂ)*ga (u i)+(a.2:ℂ)*ga (w i) := by
  simp [ga,comb]; ring
private lemma gmul (a b : V) : ga (gm a b)=ga a*ga b := by apply Complex.ext <;> simp [ga,gm]
private lemma inj : Function.Injective ga := by
 intro x y e; apply Prod.ext
 · exact_mod_cast (show (x.1:ℝ)=y.1 by simpa [ga] using congrArg Complex.re e)
 · exact_mod_cast (show (x.2:ℝ)=y.2 by simpa [ga] using congrArg Complex.im e)
public def into (c : ℂ) (i j : Fin 30) := ∀ z∈lattice i,c*z∈lattice j
public def similar (i j : Fin 30) := ∃ c : ℂ,c≠0 ∧ into c i j ∧ into c⁻¹ j i
private lemma bv (c : ℂ) (i j : Fin 30) : into c i j ↔ c*ga (u i)∈lattice j ∧ c*ga
    (w i)∈lattice j := by
  constructor
  · intro h; exact ⟨h _ ⟨(1,0),by simp [gc]⟩,h _ ⟨(0,1),by simp [gc]⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ _ ⟨r,rfl⟩
    refine ⟨(r.1*a.1+r.2*b.1,r.1*a.2+r.2*b.2),?_⟩; dsimp only at ha hb ⊢
    rw [gc,gc i r,mul_add,show c*((r.1:ℂ)*ga (u i))=(r.1:ℂ)*(c*ga (u i)) by ring,
      show c*((r.2:ℂ)*ga (w i))=(r.2:ℂ)*(c*ga (w i)) by ring,←ha,←hb]; simp only [gc,
        Int.cast_add,Int.cast_mul]; ring
private def wedge (x y : ℂ) := x.re*y.im-x.im*y.re
private lemma wedgeGa (a b : V) : wedge (ga a) (ga b)=(det a b:ℝ) := by simp [wedge,ga,det]
private lemma wedgeMul (c x y : ℂ) : wedge (c*x) (c*y)=c.normSq*wedge x y := by
  simp [wedge,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
private lemma detComb (i : Fin 30) (a b : V) : det (comb i a) (comb i b)=25*det a b := by
  rw [←area i]; unfold comb det; ring
private lemma integral (i j : Fin 30) (c : ℂ) (h : into c i j) : ∃ m:ℤ,c.normSq=m := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (bv ..).mp h; refine ⟨det a b,?_⟩
  have eq:=wedgeMul c (ga (u i)) (ga (w i)); rw [←ha,←hb,wedgeGa,detComb,wedgeGa,area] at eq
  push_cast at eq; linarith
private lemma normOne (i j : Fin 30) (c : ℂ) (nz : c ≠ 0) (h : into c i j) (g : into c⁻¹ j i) :
    c.normSq=1 := by
  obtain ⟨m,hm⟩:=integral _ _ _ h; obtain ⟨n,hn⟩:=integral _ _ _ g
  have e : (m:ℝ)*(n:ℝ)=1 := by rw [←hm,←hn,←map_mul,mul_inv_cancel₀ nz,map_one]
  have k : m*n=1 := by exact_mod_cast e
  have dv : m∣1 := ⟨n,k.symm⟩; have bd:=Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr dv)
  have positive : 0<m := by exact_mod_cast ((normSq_pos.mpr nz).trans_eq hm)
  have v : m=1 := by omega
  rw [hm,v]; norm_num
private lemma twentyFive (i : Fin 30) : (25:ℂ)∈lattice i := by
  refine ⟨((w i).2,-(u i).2),?_⟩; have e : comb i ((w i).2,-(u i).2)=(25,0) := by
    apply Prod.ext
    · change (w i).2*(u i).1+(-(u i).2)*(w i).1=25; rw [←area i]; unfold det; ring
    · change (w i).2*(u i).2+(-(u i).2)*(w i).2=0; ring
  dsimp only; rw [e]; simp [ga]
public def rotations : Finset V := {(-25,0),(-24,-7),(-24,7),(-20,-15),(-20,15),(-15,-20),
    (-15,20),(-7,-24),(-7,24),(0,-25),(0,25),(7,-24),(7,24),(15,-20),(15,20),(20,-15),(20,15),
      (24,-7),(24,7),(25,0)}
private lemma rotations_iff (a b : ℤ) : (a,b)∈rotations ↔ a^2+b^2=625 := by
  constructor
  · exact (by decide +kernel : ∀ z∈rotations,z.1^2+z.2^2=625) (a,b)
  · intro h; have lim (a b:ℤ) (e:a^2+b^2=625) : -25≤a ∧ a≤25 := by
      constructor <;> by_contra! bad <;> nlinarith [sq_nonneg b,sq_nonneg (a+26),sq_nonneg (a-26)]
    have ha:=lim a b h; have hb:=lim b a (by linarith)
    exact (by decide +kernel : ∀ a∈Finset.Icc (-25:ℤ) 25,∀ b∈Finset.Icc (-25:ℤ) 25,
      a^2+b^2=625 → (a,b)∈rotations) a (Finset.mem_Icc.mpr ha) b (Finset.mem_Icc.mpr hb) h
private def conjg (r : V) : V := (r.1,-r.2)
private lemma inverse (r : V)
    (h : r.1 ^ 2 + r.2 ^ 2 = 625) : ga (conjg r) / 25 = (ga r / 25)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [div_mul_div_comm,←gmul]
  have eq : gm (conjg r) r=(625,0) := by
    apply Prod.ext <;> dsimp [gm,conjg]
    · linear_combination h
    · ring
  rw [eq]; norm_num [ga]
private abbrev test (j : Fin 30) (z : V) := 625∣det z (w j) ∧ 625∣det (u j) z
private lemma test_iff (j : Fin 30) (z : V) : test j z ↔ ga z/25∈lattice j := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩; refine ⟨(a,b),?_⟩
    have h:=area j; unfold det at ha hb h
    have e : scale 25 (comb j (a,b))=z := by
      apply Prod.ext <;> dsimp [scale,comb]
      · have k : 25*(25*(a*(u j).1+b*(w j).1)-z.1)=0 := by
          linear_combination -(u j).1*ha-(w j).1*hb+z.1*h
        omega
      · have k : 25*(25*(a*(u j).2+b*(w j).2)-z.2)=0 := by
          linear_combination -(u j).2*ha-(w j).2*hb+z.2*h
        omega
    apply (eq_div_iff (by norm_num)).mpr; rw [←e]; simp [ga,scale]; ring
  · rintro ⟨a,ha⟩; have e := (eq_div_iff (by norm_num)).mp ha
    have q : scale 25 (comb j a)=z := inj (by rw [←e]; simp [scale,ga]; ring)
    rw [←q]; have h:=area j; unfold det at h
    refine ⟨⟨a.1,?_⟩,⟨a.2,?_⟩⟩ <;> dsimp [scale,comb,det]
    · linear_combination 25*a.1*h
    · linear_combination 25*a.2*h
private abbrev fits (r : V) (i j : Fin 30) := test j (gm r (u i)) ∧ test j (gm r (w i))
private lemma fit (r : V) (i j : Fin 30) : fits r i j ↔ into (ga r/25) i j := by
  rw [bv]; unfold fits; rw [test_iff,test_iff,gmul,gmul]; ring_nf
public def rep : Fin 30→Fin 30 := ![0,1,2,3,4,5,4,7,3,9,10,9,2,2,14,15,14,3,7,19,20,19,3,2,1,
    0,20,15,10,5]
private lemma sim (i j : Fin 30) : similar i j ↔ rep i=rep j := by
  have finiteTest : ∀ i j, (∃ r∈rotations,fits r i j ∧ fits (conjg r) j i) ↔ rep i=rep j := by
    decide +kernel
  rw [←finiteTest]; constructor
  · rintro ⟨c,n,h,g⟩; have one:=normOne _ _ _ n h g
    obtain ⟨a,ha⟩:=h 25 (twentyFive i); let r:=comb j a; have e : c=ga r/25 := by
      apply (eq_div_iff (by norm_num)).mpr; exact ha.symm
    have eq : r.1^2+r.2^2=625 := by
      dsimp only at ha; have hh:=congrArg Complex.normSq ha; rw [map_mul,one] at hh
      change (ga r).normSq=1*Complex.normSq 25 at hh
      have hs : (r.1:ℝ)*r.1+(r.2:ℝ)*r.2=25*25 := by simpa [Complex.normSq_apply,ga] using hh
      exact_mod_cast (show (r.1:ℝ)^2+(r.2:ℝ)^2=625 by linarith only [hs])
    refine ⟨r,(rotations_iff ..).mpr eq,(fit ..).mpr (e ▸ h),(fit ..).mpr ?_⟩
    rw [inverse _ eq,←e]; exact g
  · rintro ⟨r,hr,a,b⟩; have e: r.1^2+r.2^2=625 := (rotations_iff ..).mp hr
    have nz : ga r/25≠0 := by
      intro z; have n : ga r=0 := (div_eq_zero_iff.mp z).resolve_right (by norm_num)
      have id : r=(0,0) := inj (by simpa [ga] using n)
      rw [id] at e; norm_num at e
    exact ⟨_,nz,(fit ..).mp a,inverse r e ▸ (fit ..).mp b⟩
public def alpha : Fin 30→Fin 30 := ![21,28,22,23,0,6,25,7,13,15,16,27,17,3,5,1,29,2,18,20,11,
    26,12,8,10,19,9,24,14,4]
public def reps := Finset.univ.image rep
public def period : Fin 30→ℕ := ![20,20,4,4,20,20,20,1,4,20,20,20,4,4,20,20,20,4,1,20,20,20,4,
    4,20,20,20,20,20,20]
public def direction (i : Fin 30) : ZMod 25×ZMod 25 := ((u i).1,(u i).2)
public abbrev sameLine (x y : ZMod 25 × ZMod 25) := x.1 * y.2 = x.2 * y.1
public abbrev prim (x : ZMod 25 × ZMod 25) := x.1.val%5 ≠ 0 ∨ x.2.val%5 ≠ 0
private lemma uniqueLine (v : ZMod 25 × ZMod 25) (h : prim v) : ∃! i, sameLine v (direction i) := by
  obtain ⟨a,b⟩:=v
  let w : Fin 30 := if a.val%5≠0 then Fin.ofNat 30 ((b*a⁻¹).val) else Fin.ofNat 30
    (25+(a*b⁻¹).val/5)
  have good (a b:ZMod 25) (h : prim (a,b)) : sameLine (a,b) (direction (if a.val%5≠0 then
    Fin.ofNat 30 ((b*a⁻¹).val) else Fin.ofNat 30 (25+(a*b⁻¹).val/5))) := by
      revert b a; decide +kernel
  have uniq (a b:ZMod 25) (h : prim (a,b)) (j : Fin 30) (hj : sameLine (a,b) (direction j)) :
    j=(if a.val%5≠0 then Fin.ofNat 30 ((b*a⁻¹).val) else Fin.ofNat 30 (25+(a*b⁻¹).val/5)) := by
      revert j b a; decide +kernel
  exact ⟨w,good a b h,uniq a b h⟩
end GaussianQuotients
open GaussianQuotients

/-- **Thirteen Gaussian quotient classes and their degree-thirty-seven partners.**
For E:y²=x³−x, use its complex period lattice ℤ[i] up to homothety. For a primitive direction
v modulo 25 put Lᵥ=25ℤ[i]+ℤv. These thirty index-25 lattices represent cyclic quotients.
A complex homothety between two of them has absolute value one and is (a+bi)/25, where
a²+b²=625. The twenty possible rotations distinguish thirteen classes. Representatives
are (1,t) for t=0,1,2,3,4,5,7,9,10,14,15,19,20. Classes 2 and 3 have four directions
each; every other class has two.

Multiplication by 6+i, of norm 37, has cycles of lengths 20,4,4,1,1 on the directions.
On classes it fixes 7, exchanges 2 and 3, and cycles through 0,19,20,9,15,1,10,14,5,4.
Thus thirteen ordered pairs of quotient invariants occur, with multiplicities four on the
exchanged pairs and two otherwise. The elliptic interpretation uses complex uniformization
and the Gaussian action; the lattice comparisons are exact.

Source: Ralph Greenberg, *Introduction to Iwasawa Theory for Elliptic Curves*,
[Chapter 1, the degree-37 correspondence and its CM example, pp. 12–14](https://sites.math.washington.edu/~greenber/Park.ps#page=17). -/
public theorem thirteen_gaussian_quotient_classes_and_their_degree_thirty_seven_partners :
    (∀ i j:Fin 30,similar i j ↔ rep i=rep j) ∧ rotations.card=20 ∧ reps.card=13 ∧
    (∀ x:ZMod 25×ZMod 25,prim x → ∃! i,sameLine x (direction i)) ∧
    (∀ i,let z:=gm (6,1) (u i); sameLine (z.1,z.2) (direction (alpha i))) ∧
      Function.Bijective alpha ∧
    (∀ i,alpha^[period i] i=i ∧ ∀ j:Fin 20,0<j.val → j.val<period i → alpha^[j.val] i≠i) ∧
    (∀ i,rep (alpha i)=rep (alpha (rep i))) ∧
    (∀ j∈reps,(Finset.univ.filter (fun i => rep i=j)).card=if j=2 ∨ j=3 then 4 else 2) := by
  refine ⟨sim,by decide +kernel,by decide +kernel,?_,by decide +kernel,?_,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  · exact uniqueLine
  · exact ⟨(by decide +kernel : ∀ x y,alpha x=alpha y → x=y),(by decide +kernel : ∀ y,∃ x,
    alpha x=y)⟩
end MetaMathlibExt
