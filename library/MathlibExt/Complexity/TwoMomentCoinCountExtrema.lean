/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private def push (p : ℝ) (f : ℕ → ℝ) (j : ℕ) := (1-p)*f j+p*f (j+1)
private def runs {I : Type*} (p : I → ℝ) (L : List I) (f : ℕ → ℝ) := L.foldr (fun i => push (p i)) f
private lemma perm {I : Type*} (p : I → ℝ) (f : ℕ → ℝ) {L M : List I} (h : L.Perm M) :
    runs p L f=runs p M f := by
  induction h with
  | nil => rfl
  | cons i _ e => exact congrArg (push (p i)) e
  | swap a b L => funext k; dsimp [runs,push]; ring
  | trans _ _ a b => exact a.trans b

private lemma move {a b c : ℝ} (pa : 0 < a) (ab : a < b) (bc : b < c) (pc : c < 1) :
    ∃ e : ℝ,0<e ∧ ∀ d∈Set.Ioo (-e) e,∃ x∈Icc (0:ℝ) 1,∃ y∈Icc (0:ℝ) 1,∃ z∈Icc (0:ℝ) 1,
      x+y+z=a+b+c ∧ x*y+x*z+y*z=a*b+a*c+b*c ∧ x*y*z=a*b*c+d := by
  let F := fun u : ℝ => (u-a)*(u-b)*(u-c)
  let m := (a+b)/2; let n := (b+c)/2
  have am : a<m := by dsimp [m]; linarith
  have mb : m<b := by dsimp [m]; linarith
  have bn : b<n := by dsimp [n]; linarith
  have nc : n<c := by dsimp [n]; linarith
  have l : F 0<0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr pa) (sub_neg.mpr
    (pa.trans ab))) (sub_neg.mpr (pa.trans (ab.trans bc)))
  have r : 0<F 1 := mul_pos (mul_pos (sub_pos.mpr (ab.trans (bc.trans pc))) (sub_pos.mpr (bc.trans
    pc))) (sub_pos.mpr pc)
  have ml : 0<F m := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr am) (sub_neg.mpr
    mb)) (sub_neg.mpr (mb.trans bc))
  have nr : F n<0 := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (ab.trans bn)) (sub_pos.mpr bn))
    (sub_neg.mpr nc)
  let e := min (min (-F 0) (F 1)) (min (F m) (-F n))
  refine ⟨e,lt_min (lt_min (neg_pos.mpr l) r) (lt_min ml (neg_pos.mpr nr)),?_⟩; intro d hd
  have l0 := (min_le_left .. : e≤min (-F 0) (F 1))
  have r0 := (min_le_right .. : e≤min (F m) (-F n))
  have d0 : F 0<d := by linarith only [hd.1,l0.trans (min_le_left ..)]
  have d1 := hd.2.trans_le (l0.trans (min_le_right ..))
  have dm := hd.2.trans_le (r0.trans (min_le_left ..))
  have dn : F n<d := by linarith only [hd.1,r0.trans (min_le_right ..)]
  have cf : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨x,hx,fx⟩ := intermediate_value_Icc (pa.trans am).le cf.continuousOn ⟨d0.le,dm.le⟩
  obtain ⟨y,hy,fy⟩ := intermediate_value_Icc' (mb.trans bn).le cf.continuousOn ⟨dn.le,dm.le⟩
  obtain ⟨z,hz,fz⟩ := intermediate_value_Icc (nc.trans pc).le cf.continuousOn ⟨dn.le,d1.le⟩
  have xm : x<m := hx.2.lt_of_ne (fun eq => dm.ne (eq ▸ fx.symm))
  have yn : y<n := hy.2.lt_of_ne (fun eq => dn.ne (eq ▸ fy))
  have xy := xm.trans_le hy.1; have yz := yn.trans_le hz.1
  let A := a+b+c; let B := a*b+a*c+b*c
  have diff u v (ne : u≠v) (eq : F u=F v) : u^2+u*v+v^2-A*(u+v)+B=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne); dsimp only [A,B,F] at *; linear_combination eq
  have dxy := diff x y xy.ne (fx.trans fy.symm)
  have dxz := diff x z (xy.trans yz).ne (fx.trans fz.symm)
  have sum : x+y+z=A := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr yz.ne); linear_combination dxy-dxz
  have pair : x*y+x*z+y*z=B := by rw [←sum] at dxy; linarith only [dxy]
  refine ⟨x,⟨hx.1,hx.2.trans (mb.trans (bc.trans pc)).le⟩,y,⟨(pa.trans am).le.trans hy.1,
    hy.2.trans (nc.trans pc).le⟩,z,⟨(pa.trans (ab.trans bn)).le.trans hz.1,hz.2⟩,sum,pair,?_⟩
  dsimp only [A,B,F] at *; linear_combination fx-x^2*sum+x*pair

/-- **Two interior biases suffice for sharp independent-count bounds with two moments fixed.**
Given a fixed finite family of independent Bernoulli trials, keep both the sum of their biases and
the sum of their squared biases fixed. These two quantities prescribe the mean and variance of the
success count. For every real payoff of the count, the maximum and minimum of the expected payoff
are each attained by a profile with at most two distinct probabilities strictly between zero and
one. The optimizing profiles for the two endpoints need not coincide.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers Hamming-weight layers. The
two-moment extremizer reduction for independent bit counts is proved here. -/
theorem two_moment_coin_count_extrema {I : Type*} [Fintype I] (L : List I) (once : L.Nodup)
    (all : ∀ i, i ∈ L) (p : I → ℝ) (unit : ∀ i, p i ∈ Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    let ok := fun (x : I → ℝ) => (∀ i,x i∈Icc (0:ℝ) 1) ∧ (∑ i,x i)=∑ i,p i ∧ (∑ i,x i^2)=∑ i,p i^2
    let thin := fun x : I → ℝ => ∀ i j k,0<x i → x i<x j → x j<x k → x k<1 → False
    let E := fun x => L.foldr (fun i g k => (1-x i)*g k+x i*g (k+1)) f 0
    ∃ a b,ok a ∧ ok b ∧ thin a ∧ thin b ∧ ∀ x,ok x → E a≤E x ∧ E x≤E b := by
  classical
  intro ok thin E
  let S := (Icc (0:I → ℝ) (fun _ => 1)) ∩ {x | (∑ i,x i)=∑ i,p i} ∩ {x | (∑ i,x i^2)=∑ i,p i^2}
  have mem x : x∈S ↔ ok x := by
    constructor
    · rintro ⟨⟨h,a⟩,b⟩; exact ⟨fun i => ⟨h.1 i,h.2 i⟩,a,b⟩
    · rintro ⟨h,a,b⟩; exact ⟨⟨⟨fun i => (h i).1,fun i => (h i).2⟩,a⟩,b⟩
  have compact : IsCompact S := (isCompact_Icc.inter_right (isClosed_eq (by fun_prop)
    continuous_const)).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have non : S.Nonempty := ⟨p,(mem _).mpr ⟨unit,rfl,rfl⟩⟩
  have cont (U : List I) k : Continuous (fun x : I → ℝ => runs x U f k) := by
    induction U generalizing k with
    | nil => exact continuous_const
    | cons i U ih =>
      change Continuous (fun x : I → ℝ => (1-x i)*runs x U f k+x i*runs x U f (k+1))
      exact ((continuous_const.sub (continuous_apply i)).mul (ih k)).add ((continuous_apply i).mul
        (ih (k+1)))
  let R := fun x : I → ℝ => ∑ i,x i^3
  have best (s : ℝ) : ∃ x,ok x ∧ thin x ∧ ∀ y,ok y → s*E y≤s*E x := by
    have ce : Continuous (fun x => s*E x) := continuous_const.mul (cont L 0)
    obtain ⟨m,hm,max⟩ := compact.exists_isMaxOn non ce.continuousOn
    let U := S∩{x | s*E x=s*E m}
    obtain ⟨x,hx,tie⟩ := (compact.inter_right (isClosed_eq ce continuous_const)).exists_isMaxOn
      (show U.Nonempty from ⟨m,hm,rfl⟩) (show Continuous R by dsimp [R]; fun_prop).continuousOn
    have opt y (hy : ok y) : s*E y≤s*E x := (max ((mem _).mpr hy)).trans_eq hx.2.symm
    refine ⟨x,(mem _).mp hx.1,?_,opt⟩; intro i j k pi ij jk pk
    have nij : i≠j := fun e => ij.ne (e ▸ rfl); have njk : j≠k := fun e => jk.ne (e ▸ rfl)
    have nik : i≠k := fun e => (ij.trans jk).ne (e ▸ rfl)
    let T := ((L.erase i).erase j).erase k
    have mj := (List.mem_erase_of_ne nij.symm).mpr (all j)
    have mk := (List.mem_erase_of_ne njk.symm).mpr ((List.mem_erase_of_ne nik.symm).mpr (all k))
    have order : L.Perm (i::j::k::T) := (List.perm_cons_erase (all i)).trans
      (((List.perm_cons_erase mj).trans ((List.perm_cons_erase mk).cons j)).cons i)
    let g := runs x T f; let D := g 3-3*g 2+3*g 1-g 0
    obtain ⟨e,pe,choices⟩ := move pi ij jk pk
    have tryMove (d : ℝ) (hd : d∈Set.Ioo (-e) e) : ∃ y,ok y ∧ E y-E x=d*D ∧ R y-R x=3*d := by
      obtain ⟨a,ha,b,hb,c,hc,h1,h2,h3⟩ := choices d hd
      let y := fun z => if z=i then a else if z=j then b else if z=k then c else x z
      have upd (f : ℝ → ℝ) : (∑ z,f (y z))=(∑ z,
        f (x z))+(f a-f (x i))+(f b-f (x j))+(f c-f (x k)) := by
        have each z : f (y z)=f (x z)+(if i=z then f a-f (x i) else 0)+(if j=z then f b-f (x j)
          else 0)+(if k=z then f c-f (x k) else 0) := by by_cases l : z=i <;> by_cases m : z=j <;>
          by_cases n : z=k <;> simp_all [y,eq_comm]
        simp_rw [each,sum_add_distrib]; simp
      have u := (mem _).mp hx.1; have q1 := upd id; simp only [id_eq] at q1
      have q2 := upd (·^2); have q3 := upd (·^3)
      have uy z : y z ∈ Icc (0:ℝ) 1 := by
        dsimp only [y]; split_ifs <;> first | exact ha | exact hb | exact hc | exact u.1 z
      refine ⟨y,⟨uy,by linarith only [q1,u.2.1,h1],?_⟩,?_,?_⟩
      · nlinarith only [q2,u.2.2,congrArg (·^2) h1,h2]
      · have rest (U : List I) (h : ∀ z∈U,y z=x z) : runs y U f=runs x U f := by
          induction U with
          | nil => rfl
          | cons z U ih =>
            change push (y z) (runs y U f)=push (x z) (runs x U f)
            rw [h z (by simp),ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))]
        have rt : runs y T f=g := rest T (fun z hz => by
          have aa := List.mem_of_mem_erase (List.mem_of_mem_erase hz)
          have bb := List.mem_of_mem_erase hz
          have i0 : z≠i := fun eq => (List.Nodup.not_mem_erase once) (eq ▸ aa)
          have j0 : z≠j := fun eq => (List.Nodup.not_mem_erase (once.erase i)) (eq ▸ bb)
          have k0 : z≠k := fun eq => (List.Nodup.not_mem_erase ((once.erase i).erase j)) (eq ▸ hz)
          simp [y,i0,j0,k0])
        change runs y L f 0-runs x L f 0=_; rw [perm y f order,perm x f order]
        change push (y i) (push (y j) (push (y k) (runs y T f))) 0-push (x i) (push (x j) (push (x
          k) g)) 0=_
        rw [rt]
        simp only [y,ite_true,ite_eq_right nij.symm,ite_eq_right nik.symm,ite_eq_right njk.symm,
          push,D]
        linear_combination (g 1-g 0)*h1+(g 2-2*g 1+g 0)*h2+D*h3
      · dsimp only [R]
        linear_combination q3+(a+b+c)^2*h1+(x i+x j+x k)*(a+b+c)*h1+(x i+x j+x
          k)^2*h1-3*(a*b+a*c+b*c)*h1-3*(x i+x j+x k)*h2+3*h3
    obtain ⟨y,hy,ey,ry⟩ := tryMove (e/2) ⟨by linarith only [pe],by linarith only [pe]⟩
    obtain ⟨z,hz,ez,_⟩ := tryMove (-(e/2)) ⟨by linarith only [pe],by linarith only [pe]⟩
    have yy := opt y hy; have zz := opt z hz
    have equal : s*E y=s*E x := by nlinarith only [yy,zz,congrArg (s*·) ey,congrArg (s*·) ez]
    have bad := tie (show y∈U from ⟨(mem _).mpr hy,equal.trans hx.2⟩); change R y≤R x at bad
    linarith only [ry,bad,pe]
  obtain ⟨a,ha,ta,lo⟩ := best (-1); obtain ⟨b,hb,tb,hi⟩ := best 1
  exact ⟨a,b,ha,hb,ta,tb,fun y h => ⟨by linarith only [lo y h],by simpa using hi y h⟩⟩

end MathlibExt.Probability
