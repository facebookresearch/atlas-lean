/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Relative norms of $1+\sqrt{2}$ and $1+\sqrt[4]{2}$ -/

namespace MetaMathlibExt
private abbrev S := Zsqrtd 2
private abbrev rad : S := Zsqrtd.sqrtd
private abbrev O := QuadraticAlgebra S rad 0
private abbrev t : O := QuadraticAlgebra.omega
private def base : Sˣ := Units.mkOfMulEqOne (1+rad) (rad-1) (by decide)
private abbrev u : Oˣ := Units.map (algebraMap S O).toMonoidHom base
private def v : Oˣ := Units.mkOfMulEqOne (1+t) (⟨-base.val,base.val⟩:O) (by decide)
private abbrev N : Oˣ →* Sˣ := Units.map QuadraticAlgebra.norm
private noncomputable abbrev tan := Real.sqrt (Real.sqrt 2)
private noncomputable abbrev e := 1+Real.sqrt 2
private noncomputable abbrev realS : S →+* ℝ := Zsqrtd.toReal (by decide)
private lemma evals : ∃ F G : O →+* ℝ, F u.val=e ∧ G u.val=e ∧ F v.val=1+tan ∧ G v.val=1-tan := by
  let _ : Algebra S ℝ := realS.toAlgebra
  have E : realS rad=Real.sqrt 2 := by rw [Zsqrtd.toReal_apply]; norm_num [rad,Zsqrtd.sqrtd]
  have T : tan*tan=Real.sqrt 2 := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have l (x : ℝ) (X : x*x=Real.sqrt 2) : ∃ F : O →+* ℝ, F u.val=e ∧ F v.val=1+x := by
    have Q : x*x=rad • (1:ℝ)+(0:S) • x := by
      rw [zero_smul,add_zero,Algebra.smul_def,mul_one]; exact X.trans E.symm
    let F := QuadraticAlgebra.lift (a:=rad) (b:=0) ⟨x,Q⟩; refine ⟨F.toRingHom,?_,?_⟩
    · change F (algebraMap S O (1+rad))=_; rw [AlgHom.commutes]; change realS (1+rad)=_
      rw [map_add,map_one,E]
    · change F (1+t)=_; rw [map_add,map_one]; change 1+(QuadraticAlgebra.lift ⟨x,Q⟩) t=_
      rw [QuadraticAlgebra.lift_apply_apply]; change 1+((0:S) • (1:ℝ)+(1:S) • x)=_; simp
  obtain ⟨F,U,V⟩ := l tan T; obtain ⟨G,Y,Z⟩ := l (-tan) (by simp)
  exact ⟨F,G,U,Y,V,by simpa [sub_eq_add_neg] using Z⟩
private def sgn {R : Type*} [Ring R] (b : Bool) : Rˣ := if b then -1 else 1
private def word (s : Bool) (m n : ℤ) : Oˣ := sgn s*u^m*v^n
private lemma flip (s b : Bool) : (sgn s:Oˣ)*sgn b=sgn (s.xor b) := by
  cases s <;> cases b <;> decide
set_option maxHeartbeats 1600000 in
-- Closure induction normalizes signed products of units in the iterated quadratic algebra.
private lemma words (z : Oˣ) : z∈Subgroup.closure ({-1,u,v}:Set Oˣ) ↔ ∃ s m n, z=word s m n := by
  let H := Subgroup.closure ({-1,u,v}:Set Oˣ)
  constructor
  · intro h; induction h using Subgroup.closure_induction with
    | mem w W =>
      rcases W with rfl|rfl|W
      · exact ⟨true,0,0,by simp [word,sgn]⟩
      · exact ⟨false,1,0,by simp [word,sgn]⟩
      · obtain rfl := Set.mem_singleton_iff.mp W; exact ⟨false,0,1,by simp [word,sgn]⟩
    | one => exact ⟨false,0,0,by simp [word,sgn]⟩
    | mul w z _ _ hw hz =>
      obtain ⟨s,m,n,rfl⟩ := hw; obtain ⟨b,i,j,rfl⟩ := hz
      exact ⟨s.xor b,m+i,n+j,by dsimp [word]; rw [zpow_add u,zpow_add v,← flip s b]; ac_rfl⟩
    | inv w _ hw =>
      obtain ⟨b,m,n,rfl⟩ := hw; refine ⟨b,-m,-n,?_⟩
      have E : (sgn b:Oˣ)⁻¹=sgn b := by cases b <;> simp [sgn]
      dsimp only [word]; simp only [mul_inv_rev,zpow_neg,E]; ac_rfl
  · rintro ⟨b,m,n,rfl⟩
    have S : (sgn b:Oˣ)∈H := by
      cases b <;> first | exact H.one_mem | apply Subgroup.subset_closure; simp [sgn]
    exact H.mul_mem (H.mul_mem S (H.zpow_mem (Subgroup.subset_closure (by simp)) _))
      (H.zpow_mem (Subgroup.subset_closure (by simp)) _)
private lemma normWord (b : Bool) (m n : ℤ) : N (word b m n)=(-1:Sˣ)^n*base^(2*m-n) := by
  have U : N u=base^2 := by decide
  have V : N v=(-1)*base⁻¹ := by decide
  have B : N (sgn b)=1 := by cases b <;> decide
  rw [word,map_mul,map_mul,B,one_mul,map_zpow,map_zpow,U,V,mul_zpow,← zpow_natCast base 2,
    ← zpow_mul,← zpow_neg_one base,← zpow_mul,zpow_sub]
  simp only [neg_one_mul,zpow_neg,Nat.cast_ofNat]; ac_rfl
private lemma absMap {K : Type*} [CommRing K] (F : K →+* ℝ) (z : Kˣ) (m : ℤ) :
    |F (z^m).val|=|F z.val|^m := by
  have H := congrArg Units.val (map_zpow (Units.map F.toMonoidHom) z m)
  rw [show F (z^m).val=(F z.val)^m from H.trans (Units.val_zpow_eq_zpow_val ..),abs_zpow]
private lemma sizes : 1<tan ∧ 1<e := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤2); have t := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have E := Real.sqrt_nonneg (Real.sqrt 2); have F := Real.sqrt_nonneg 2
  have W : 1<Real.sqrt 2 := by nlinarith
  dsimp [tan,e]; constructor
  · by_contra! z; have ex := pow_le_one₀ E z (n:=2); nlinarith
  · linarith
private lemma logs {F G : O →+* ℝ} (U : F u.val = e) (U' : G u.val = e)
    (V : F v.val = 1 + tan) (V' : G v.val = 1 - tan) (s : Bool) (m n : ℤ) :
    Real.log |F (word s m n).val| - Real.log |G (word s m n).val|=
      n*Real.log ((1+tan)/(tan-1)) := by
  have value (f : O →+* ℝ) : Real.log |f (word s m n).val|=
      m*Real.log |f u.val|+n*Real.log |f v.val| := by
    have S : |f (sgn s:Oˣ).val|=1 := by cases s <;> simp [sgn]
    dsimp only [word,Units.val_mul]; rw [map_mul,map_mul,abs_mul,abs_mul,S,one_mul,absMap,absMap,
      Real.log_mul (by exact zpow_ne_zero _ (abs_ne_zero.mpr (u.isUnit.map f).ne_zero))
        (by exact zpow_ne_zero _ (abs_ne_zero.mpr (v.isUnit.map f).ne_zero)),
      Real.log_zpow,Real.log_zpow]
  have H := sizes.1
  rw [value F,value G,U,U',V,V',abs_of_pos (by linarith : 0<1+tan),
    abs_of_neg (by linarith : 1-tan<0),
    show -(1-tan)=tan-1 by ring,Real.log_div (by linarith) (by linarith)]; ring
private lemma uniq {F G : O →+* ℝ} (U : F u.val = e) (U' : G u.val = e)
    (V : F v.val = 1 + tan) (V' : G v.val = 1 - tan) {s b : Bool} {m n i j : ℤ}
    (W : word s m n = word b i j) : s=b ∧ m=i ∧ n=j := by
  have H := sizes.1; have E := sizes.2
  have L : 0<Real.log ((1+tan)/(tan-1)) :=
    Real.log_pos ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  have X := logs U U' V V' s m n; rw [W,logs U U' V V'] at X
  have Xn : j=n := by exact_mod_cast mul_right_cancel₀ L.ne' X
  subst j; have Y : sgn s*u^m=sgn b*u^i := mul_right_cancel W
  have K := congrArg (fun z : Oˣ ↦ |F z.val|) Y
  have A (p : Bool) : |F (sgn p:Oˣ).val|=1 := by cases p <;> simp [sgn]
  simp only [Units.val_mul,map_mul,abs_mul,A,one_mul,absMap,U,abs_of_pos (by linarith : 0<e)] at K
  obtain rfl := zpow_right_injective₀ (by linarith : 0<e) E.ne' K
  have T := congrArg (fun z : Oˣ ↦ F z.val) (mul_right_cancel Y)
  cases s <;> cases b <;> simp_all [sgn]
private lemma mag (b : Bool) (m n : ℤ) : N (word b m n)=1 ↔ n=2*m := by
  constructor
  · intro h; rw [normWord] at h
    have E := congrArg (fun z : Sˣ ↦ |realS z.val|) h
    have one : |realS ((-1:Sˣ).val)|=1 := by simp
    have absbase : |realS base.val|=e := by
      have h : realS base.val=e := by
        change realS (1+rad)=_; rw [map_add,map_one,Zsqrtd.toReal_apply]
        norm_num [rad,Zsqrtd.sqrtd,e]
      rw [h,abs_of_pos (by linarith [sizes.2] : 0<e)]
    simp only [Units.val_mul,map_mul,abs_mul,absMap,one,one_zpow,one_mul,absbase,
      Units.val_one,map_one,abs_one] at E
    have Z : 2*m-n=0 := (zpow_right_strictMono₀ sizes.2).injective (E.trans (zpow_zero e).symm)
    omega
  · rintro rfl; rw [normWord,sub_self,zpow_zero,mul_one]
    exact (show Even (2*m) from ⟨m,by ring⟩).neg_one_zpow
private lemma image (s : Bool) (m n : ℤ) : N (word s m n)=(-base)^(2*m-n) := by
  rw [normWord,show -base=(-1:Sˣ)*base by simp,mul_zpow]; congr 1
  rw [zpow_sub,show 2*m=m+m by ring,zpow_add]; have e := neg_one_zpow_eq_ite (α:=Sˣ) (n:=n)
  have j := neg_one_zpow_eq_ite (α:=Sˣ) (n:=m); rw [e,j]; split_ifs <;> simp

set_option maxHeartbeats 1200000 in
-- Comparing nested quadratic units in the norm-kernel identity requires extra reductions.
/-- **The relative norm of the units generated by $1+\sqrt{2}$ and $1+\sqrt[4]{2}$.**
In the order $\mathbb Z[t]$ with $t^2=\sqrt2$ over $\mathbb Z[\sqrt2]$, let $r=\sqrt[4]2>0$,
$e=1+t^2$ and $v=1+t$. The two real evaluations send $t$ to $\pm r$, and the absolute logarithmic
determinant of $(e,v)$ is $\log(1+\sqrt2)\log((1+r)/(r-1))>0$. In the subgroup generated by
$-1$, $e$ and $v$, every unit is $\pm e^mv^n$ with a unique sign and unique integers $m,n$.
The relative norm $N$ from $\mathbb Z[t]$ to $\mathbb Z[\sqrt2]$ for $t\mapsto-t$ satisfies
$N(\pm e^mv^n)=(-1)^n(1+\sqrt2)^{2m-n}$ for all integers $m,n$. On this subgroup the image of
$N$ is generated by $-(1+\sqrt2)$, and the norm-one units are the signed powers of $ev^2$.

The real evaluations and the determinant follow the source's example. The norm computation and
its image and kernel on this subgroup are derived here.

Source: [K. Conrad, *Dirichlet's unit theorem* (Example 5.21, p. 24)][conrad2026unittheorem]. -/
public theorem the_relative_norm_on_one_plus_the_fourth_root_of_two_and_one_plus_its_square :
    let S := Zsqrtd 2; let O := QuadraticAlgebra S Zsqrtd.sqrtd 0
    let t : O := QuadraticAlgebra.omega
    let N : Oˣ →* Sˣ := Units.map QuadraticAlgebra.norm
    ∃ (c : Sˣ) (u v : Oˣ) (F G : O →+* ℝ), c.val=1+Zsqrtd.sqrtd ∧ u.val=1+t^2 ∧ v.val=1+t ∧
      let r := Real.sqrt (Real.sqrt 2); let E := 1+Real.sqrt 2
      F u.val=E ∧ G u.val=E ∧ F v.val=1+r ∧ G v.val=1-r ∧
      let d := |Matrix.det (!![Real.log |F u.val|,Real.log |G u.val|;
        Real.log |F v.val|,Real.log |G v.val|] : Matrix (Fin 2) (Fin 2) ℝ)|
      d=Real.log E*Real.log ((1+r)/(r-1)) ∧ 0<d ∧
      let H := Subgroup.closure ({-1,u,v}:Set Oˣ)
      let w (b : Bool) (i j : ℤ) := (if b then -1 else 1)*u^i*v^j
      (∀ z : Oˣ, z∈H ↔ ∃! p : Bool × ℤ × ℤ, w p.1 p.2.1 p.2.2=z) ∧
      (∀ b m n, N (w b m n)=(-1:Sˣ)^n*c^(2*m-n)) ∧ H.map N=Subgroup.zpowers (-c) ∧
      (∀ z : Oˣ, z∈H ∧ N z=1 ↔ ∃ (b : Bool) (k : ℤ), z=(if b then -1 else 1)*(u*v^2)^k) := by
  classical
  obtain ⟨F,G,U,U',V,V'⟩ := evals
  let d := |Matrix.det (!![Real.log |F u.val|,Real.log |G u.val|;
    Real.log |F v.val|,Real.log |G v.val|] : Matrix (Fin 2) (Fin 2) ℝ)|
  have E := sizes.1; have T := sizes.2
  have rat : 1<(1+tan)/(tan-1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have val : d=Real.log e*Real.log ((1+tan)/(tan-1)) := by
    dsimp only [d]; rw [Matrix.det_fin_two]
    change abs (Real.log |F u.val| * Real.log |G v.val| - Real.log |G u.val| * Real.log |F v.val|)=_
    rw [U,U',V,V',abs_of_pos (by linarith : 0<e),abs_of_pos (by linarith : 0<1+tan),
      abs_of_neg (by linarith : 1-tan<0),show -(1-tan)=tan-1 by ring,← mul_sub,abs_mul,
      abs_of_pos (Real.log_pos T),← Real.log_div (by linarith) (by linarith),
      abs_of_neg (Real.log_neg (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))),
      ← Real.log_inv,inv_div]
  have positive : 0<d := val ▸ mul_pos (Real.log_pos T) (Real.log_pos rat)
  refine ⟨base,u,v,F,G,rfl,by decide,rfl,U,U',V,V',val,positive,?_,normWord,?_,?_⟩
  · intro z; rw [words]; constructor
    · rintro ⟨s,m,n,rfl⟩; refine ⟨(s,m,n),rfl,?_⟩; rintro ⟨b,i,j⟩ H
      obtain ⟨rfl,rfl,rfl⟩ := uniq U U' V V' H; rfl
    · rintro ⟨⟨s,m,n⟩,H,_⟩; exact ⟨s,m,n,H.symm⟩
  · ext z; constructor
    · rintro ⟨w,W,rfl⟩; obtain ⟨s,m,n,rfl⟩ := (words w).mp W; exact ⟨_,(image s m n).symm⟩
    · rintro ⟨k,rfl⟩; refine ⟨word false 0 (-k),(words _).mpr ⟨_,_,_,rfl⟩,?_⟩; simp [image]
  · intro z; constructor
    · rintro ⟨W,H⟩; obtain ⟨s,m,n,rfl⟩ := (words z).mp W
      obtain rfl := (mag s m n).mp H; refine ⟨s,m,?_⟩
      change sgn s*u^m*v^(2*m)=sgn s*(u*v^2)^m
      rw [mul_zpow,← zpow_natCast v 2,← zpow_mul,mul_assoc]; rfl
    · rintro ⟨s,k,rfl⟩; have h : sgn s*(u*v^2)^k=word s k (2*k) := by
        dsimp only [word]; rw [mul_zpow,← zpow_natCast v 2,← zpow_mul,mul_assoc]; rfl
      change sgn s*(u*v^2)^k∈Subgroup.closure ({-1,u,v}:Set Oˣ) ∧ N (sgn s*(u*v^2)^k)=1
      rw [h]
      exact ⟨(words _).mpr ⟨_,_,_,rfl⟩,(mag ..).mpr rfl⟩

end MetaMathlibExt
