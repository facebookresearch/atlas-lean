/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OnoShadow
open Finset Complex
noncomputable section
public abbrev R := ZMod 35
public def fold (r : R) : Fin 18 := ⟨min r.val (-r).val,
  (by decide +kernel : ∀ r:R,min r.val (-r).val<18) r⟩
private lemma negFold (r : R) : fold (-r)=fold r := by unfold fold; simp [min_comm]
public abbrev W := Fin 18 → ℤ
private def chi (r : R) : ℂ := ZMod.stdAddChar r
private lemma orth (r : R) : ∑ j:R,chi (r*j)=if r=0 then 35 else 0 := by
  split <;> rename_i h
  · subst r; simp [chi,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 35 h)
private lemma shifted (r a : R) : ∑ j:R,chi (-r*j)*chi (a*j)=if r=a then 35 else 0 := by
  have eq (j:R) : chi (-r*j)*chi (a*j)=chi ((a-r)*j) := by
    rw [show (a-r)*j= -r*j+a*j by ring]; exact (AddChar.map_add_eq_mul ..).symm
  simp only [eq,orth,sub_eq_zero,eq_comm]
private def cs (a j : R) := chi (a*j)+chi (-a*j)
private lemma cosChar (a j : ℤ) : cs (a:R) (j:R)=2*(Real.cos (2*Real.pi*(a:ℝ)*j/35):ℂ) := by
  have k (b:ℤ) : chi ((b:R)*(j:R))=Complex.exp ((2*Real.pi*(b:ℝ)*j/35:ℝ)*Complex.I) := by
    rw [←Int.cast_mul]; unfold chi; rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  unfold cs; rw [k,←Int.cast_neg,k]; push_cast
  let t : ℂ := 2*(Real.pi:ℂ)*(a:ℂ)*j/35
  have E := Complex.exp_mul_I t; have E' := Complex.exp_mul_I (-t)
  have e : (2*(Real.pi:ℂ)*(-(a:ℂ))*j/35)= -t := by dsimp [t]; ring
  rw [e]; change Complex.exp (t*I)+Complex.exp ((-t)*I)=2*Complex.cos t
  rw [E,E',Complex.cos_neg,Complex.sin_neg]; ring
private def trig (j m : R) : ℂ := ((Real.sin (Real.pi*j.val/35)*Real.sin
    (Real.pi*j.val*(6*m.val+1)/35):ℝ):ℂ)
private lemma productToSum (j m : R) : 4*trig j m=cs (3*m) j-cs (3*m+1) j := by
  have c (a:ℤ) : cs (a:R) j=2*(Real.cos (2*Real.pi*(a:ℝ)*j.val/35):ℂ) := by
    simpa using cosChar a (j.val:ℤ)
  have h1 : cs (3*m) j=2*(Real.cos (2*Real.pi*(3*(m.val:ℝ))*j.val/35):ℂ) := by
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val] using c
      (3*(m.val:ℤ))
  have h2 : cs (3*m+1) j=2*(Real.cos (2*Real.pi*(3*(m.val:ℝ)+1)*j.val/35):ℂ) := by
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_add,Int.cast_one,
      ZMod.natCast_zmod_val] using c (3*(m.val:ℤ)+1)
  rw [h1,h2]; unfold trig; norm_cast
  have h:=Real.two_mul_sin_mul_sin (Real.pi*j.val/35) (Real.pi*j.val*(6*m.val+1)/35)
  rw [show Real.pi*j.val/35-Real.pi*j.val*(6*m.val+1)/35= -(2*Real.pi*(3*(m.val:ℝ))*j.val/35)
    by ring,
    Real.cos_neg,
      show Real.pi*j.val/35+Real.pi*j.val*(6*m.val+1)/35=2*Real.pi*(3*(m.val:ℝ)+1)*j.val/35
        by ring] at h
  push_cast; linear_combination 2*h
public def A (r m : R) : ℂ := (-1:ℂ)^m.val*∑ j:R,chi (-r*j)*trig j m
private def delta (a r : R) : ℂ := if r=a then 35 else 0
private lemma four (r m : R) : 4*A r m=(-1:ℂ)^m.val*(delta (3*m) r+delta (-(3*m)) r-
    (delta (3*m+1) r+delta (-(3*m+1)) r)) := by
  have step (j:R) : 4*(chi (-r*j)*trig j m)=chi (-r*j)*chi ((3*m)*j)+chi (-r*j)*chi (-(3*m)*j)-
      (chi (-r*j)*chi ((3*m+1)*j)+chi (-r*j)*chi (-(3*m+1)*j)) := by
    rw [mul_left_comm,productToSum]; unfold cs; ring
  unfold A; rw [mul_left_comm,Finset.mul_sum]
  simp only [step,Finset.sum_sub_distrib,Finset.sum_add_distrib,shifted,delta]
public def test (c : W) (m : R) := ∑ r:R,(c (fold r):ℂ)*A r m
private lemma sharp (c : W) (m : R) : 2*(-1:ℂ)^m.val*test c m=35*((c (fold (3*m)):ℂ)-c (fold
    (3*m+1))) := by
  have del (a:R) : ∑ r:R,(c (fold r):ℂ)*delta a r=35*c (fold a) := by
    simp [delta,mul_comm]
  have sq : ((-1:ℂ)^m.val)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  have d : 4*test c m=(-1:ℂ)^m.val*(35*c (fold (3*m))+35*c (fold (3*m))-
      (35*c (fold (3*m+1))+35*c (fold (3*m+1)))) := by
    unfold test; rw [Finset.mul_sum]
    simp_rw [mul_left_comm (4:ℂ),four,mul_left_comm _ ((-1:ℂ)^m.val),←Finset.mul_sum]
    simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,del,negFold]; ring
  linear_combination ((-1:ℂ)^m.val/2)*d+35*((c (fold (3*m)):ℂ)-c (fold (3*m+1)))*sq
public def sectionZero (d : R) (c : W) := ∀ m:R,(6*m+1)^2=1-24*d → test c m=0
public def edges (d : R) : Finset (Fin 17) := if d=0 then {0,14} else if d=5 then {10} else
  if d=9 then {12} else if d=13 then {11,16} else if d=14 then {7} else if d=20 then {4,9} else
  if d=23 then {1,8} else if d=28 then {6,13} else if d=30 then {5,15} else if d=33 then {3} else
  if d=34 then {2} else ∅
private lemma atZero (c : W) (m : R) : test c m=0 ↔ c (fold (3*m))=c (fold (3*m+1)) := by
  have e:=sharp c m; constructor
  · intro z; rw [z,mul_zero] at e
    exact_mod_cast (show (c (fold (3*m)):ℂ)=c (fold (3*m+1)) by linear_combination -e/35)
  · intro z; rw [z,sub_self,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
private abbrev adjacent (i : Fin 17) (a b : Fin 18) := (a=i.castSucc ∧ b=i.succ) ∨ (a=i.succ ∧
    b=i.castSucc)
private lemma classify (d : R) (c : W) : sectionZero d c ↔ ∀ i∈edges d,c i.castSucc=c i.succ := by
  constructor
  · intro h i hi
    have e:=(by decide +kernel : ∀ (d:R) (i:Fin 17),i∈edges d → ∃ m:R,(6*m+1)^2=1-24*d ∧
      adjacent i (fold (3*m)) (fold (3*m+1))) d i hi
    obtain ⟨m,hm,g⟩:=e; have z:=(atZero c m).mp (h m hm); rcases g with ⟨a,b⟩|⟨a,b⟩ <;> simp_all
  · intro h m hm; apply (atZero ..).mpr
    rcases (by decide +kernel : ∀ d m:R,(6*m+1)^2=1-24*d → fold (3*m)=fold (3*m+1) ∨
      ∃ i∈edges d,adjacent i (fold (3*m)) (fold (3*m+1))) d m hm with e|⟨i,hi,g⟩
    · rw [e]
    · have z:=h i hi; rcases g with ⟨a,b⟩|⟨a,b⟩ <;> simp_all
private lemma constant (c : W) : (∀ d,sectionZero d c) ↔ ∀ i,c i=c 0 := by
  constructor
  · intro h i; induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      obtain ⟨d,hd⟩:=(by decide +kernel : ∀ i:Fin 17,∃ d:R,i∈edges d) j
      exact ((classify _ _).mp (h d) j hd).symm.trans ih
  · intro h d; exact (classify _ _).mpr (fun i _ => (h _).trans (h _).symm)
end
end OnoShadow
open OnoShadow

/-- **Cancellation of rank shadows at modulus thirty-five.**
For a symmetric weight $c_r=c_{-r}$ modulo 35 put $b(r)=\min(r\bmod35,-r\bmod35)$
and $\zeta=e^{2\pi i/35}$. Set $A(r,m)=(-1)^m\sum_{j=1}^{34}\zeta^{-rj}
\sin(\pi j/35)\sin(\pi j(6m+1)/35)$. Then
$2(-1)^m\sum_r c_rA(r,m)=35(c_{b(3m)}-c_{b(3m+1)})$.
On the section $(6m+1)^2=1-24d\bmod35$, cancellation is equivalent to the equalities
$c_i=c_{i+1}$ for the following $i$: $d=0:\{0,14\}$, $5:\{10\}$, $9:\{12\}$,
$13:\{11,16\}$, $14:\{7\}$, $20:\{4,9\}$, $23:\{1,8\}$, $28:\{6,13\}$,
$30:\{5,15\}$, $33:\{3\}$, $34:\{2\}$. There are no restrictions for the other $d$.
Thus 24, 5 and 6 sections have respectively 18, 17 and 16 independent integer weights.
Simultaneous cancellation holds exactly for constant weights.

Source: Ken Ono, *Unearthing the visions of a master: harmonic Maass forms and number theory*,
[§9.3, equation (9.1), p. 44; §10.1, pp. 50–51](https://uva.theopenscholar.com/files/ken-ono/files/114_8.pdf#page=44). -/
public theorem cancellation_of_rank_shadows_at_modulus_thirty_five :
    (∀ (c:W) (m:R),2*(-1:ℂ)^m.val*test c m=35*((c (fold (3*m)):ℂ)-c (fold (3*m+1)))) ∧
    (∀ d c,sectionZero d c ↔ ∀ i∈edges d,c i.castSucc=c i.succ) ∧
    (∀ i:Fin 17,(Finset.univ.filter fun d:R => i∈edges d).card=1) ∧
    ((Finset.univ.filter fun d:R => (edges d).card=0).card,
      (Finset.univ.filter fun d:R => (edges d).card=1).card,
      (Finset.univ.filter fun d:R => (edges d).card=2).card)=(24,5,6) ∧
    (∀ c:W,(∀ d,sectionZero d c) ↔ ∀ i,c i=c 0) :=
  ⟨sharp,classify,by decide +kernel,by decide +kernel,constant⟩
end MetaMathlibExt
