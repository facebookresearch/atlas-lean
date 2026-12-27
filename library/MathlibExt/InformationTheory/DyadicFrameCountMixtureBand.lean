/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset

namespace InformationTheory

private noncomputable def frameRead (r : ℝ) (n : ℕ) := (1-r^n)⁻¹
private noncomputable def frameX (r : ℝ) := r/(1+r^2)
private noncomputable def frameF (x : ℝ) := x^3/(1-2*x^2)

private theorem frame_parts {r : ℝ} (h : r ∈ Set.Ioo (0 : ℝ) 1) :
    let L := frameRead r 1-frameRead r 2
    0<L ∧ 0<frameX r ∧ frameX r<1/2 ∧
      frameRead r 2-frameRead r 4=L*frameX r ∧ frameRead r 4-frameRead r 8=L*frameF (frameX r) := by
  have p := h.1; have u := h.2
  have e (n : ℕ) (hn : n≠0) : 0<1-r^n := sub_pos.mpr (pow_lt_one₀ p.le u hn)
  have s2 := e 2 (by decide); have s4 := e 4 (by decide); have s8 := e 8 (by decide)
  have den : 0<1+r^2 := by positivity
  have low : 0<frameX r := div_pos p den
  have hi : frameX r<1/2 :=
    (div_lt_iff₀ den).mpr (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr u.ne)])
  have bot : 0<1-2*(frameX r)^2 := by nlinarith [mul_self_le_mul_self low.le hi.le]
  dsimp only; refine ⟨?_,low,hi,?_,?_⟩
  · dsimp [frameRead]; rw [pow_one,sub_pos]; exact inv_lt_inv₀ s2 (sub_pos.mpr u) |>.mpr
      (by nlinarith [mul_pos p (sub_pos.mpr u)])
  · dsimp [frameRead,frameX]; rw [pow_one]; field_simp; ring
  · dsimp [frameRead,frameF]; rw [pow_one]; field_simp [bot.ne']
    dsimp [frameX]; field_simp; ring_nf; field_simp; ring

private theorem frame_tangent {x m : ℝ} (px : 0 < x) (pm : 0 < m) (hx : x < 1 / 2)
    (hm : m < 1 / 2) :
    let k := (3*m^2-2*m^4)/(1-2*m^2)^2
    0 ≤ frameF x-frameF m-k*(x-m) ∧ (frameF x-frameF m-k*(x-m)=0 ↔ x=m) := by
  have dx : 0<1-2*x^2 := by nlinarith [mul_self_le_mul_self px.le hx.le]
  have dm : 0<1-2*m^2 := by nlinarith [mul_self_le_mul_self pm.le hm.le]
  let w := ((1+2*m^2)*x+2*m)/((1-2*x^2)*(1-2*m^2)^2)
  have wp : 0<w := by dsimp [w]; positivity
  dsimp only; rw [show frameF x-frameF m-(3*m^2-2*m^4)/(1-2*m^2)^2*(x-m)=w*(x-m)^2 by
    dsimp [frameF,w]; field_simp; ring_nf; field_simp [show 1-x^2*2≠0 by linarith]; ring]
  exact ⟨mul_nonneg wp.le (sq_nonneg _),by simp [wp.ne',sub_eq_zero]⟩

/-- **Four frame widths reveal heterogeneity of geometric runs despite an uncalibrated meter.**
A positive-length geometric run with per-step survival $r$ takes on average $1/(1-r^n)$ frames
of width $n$. Each run draws its rate from a positive finite mixture in $(0,1)$. Mean frame
counts are read with a constant offset and positive gain. A single interior rate with new gain
and offset always fits widths one, two and four. A single rate fits those widths and eight
exactly when all the mixture rates agree. Relative to the first drop, the third drop is at
least $x^3/(1-2x^2)$, where $x$ is the second drop divided by the first. Equality is precisely
the single-rate case.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.4, p. 175, for the positive-integer geometric law.
Proved here: the affine-meter test for persistent mixtures and the three-width ambiguity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dyadic_frame_count_mixture_band {I : Type} [Fintype I]
    (w r : I → ℝ) (weights : ∀ i, 0 < w i) (rates : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (unit : ∑ i, w i = 1) (b g : ℝ) (pg : 0 < g) :
    let S := fun n : ℕ => b+g*∑ i,w i/(1-(r i)^n)
    let D := fun n => S n-S (2*n)
    let x := D 2/D 1
    let fits := fun u a c (n : ℕ) => S n=a+c/(1-u^n)
    0<D 1 ∧ 0<x ∧ x<1/2 ∧ x^3/(1-2*x^2)≤D 4/D 1 ∧
      (D 4/D 1=x^3/(1-2*x^2) ↔ ∀ i j,r i=r j) ∧
      ∃ u∈Set.Ioo (0:ℝ) 1, ∃ a c : ℝ,0<c ∧ fits u a c 1 ∧ fits u a c 2 ∧ fits u a c 4 ∧
        (fits u a c 8 ↔ ∀ i j,r i=r j) ∧ ∀ v∈Set.Ioo (0:ℝ) 1, ∀ A C : ℝ, 0<C →
          fits v A C 1 → fits v A C 2 → fits v A C 4 → fits v A C 8 → ∀ i j,r i=r j := by
  have : Nonempty I := by
    by_contra no
    have : IsEmpty I := ⟨fun i => no ⟨i⟩⟩
    simp at unit
  let S := fun n => b+g*∑ i,w i/(1-(r i)^n)
  let z := fun i => g*w i*(frameRead (r i) 1-frameRead (r i) 2)
  have zp (i) : 0<z i := mul_pos (mul_pos pg (weights i)) (frame_parts (rates i)).1
  let T := ∑ i,z i; have tp : 0<T := sum_pos (fun i _ => zp i) univ_nonempty
  let x := (∑ i,z i*frameX (r i))/T
  have common (n : ℕ) : S n-S (2*n)=∑ i,g*w i*(frameRead (r i) n-frameRead (r i) (2*n)) := by
    dsimp [S,frameRead]
    simp only [div_eq_mul_inv,mul_sub,mul_assoc, sum_sub_distrib,← mul_sum]; ring
  have d1 : S 1-S 2=T := common 1
  have d2 : S 2-S 4=∑ i,z i*frameX (r i) := by
    rw [common]; apply sum_congr rfl; intro i _
    rw [(frame_parts (rates i)).2.2.2.1]; dsimp [z]; ring
  have d4 : S 4-S 8=∑ i,z i*frameF (frameX (r i)) := by
    rw [common]; apply sum_congr rfl; intro i _
    rw [(frame_parts (rates i)).2.2.2.2]; dsimp [z]; ring
  have xT : x*T=∑ i,z i*frameX (r i) := div_mul_cancel₀ _ tp.ne'
  have xp : 0<x := div_pos (sum_pos (fun i _ => mul_pos (zp i) (frame_parts (rates i)).2.1)
    univ_nonempty) tp
  have xu : x<1/2 := (div_lt_iff₀ tp).mpr (by
    rw [mul_comm, sum_mul]; exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (frame_parts (rates i)).2.2.1 (zp i))
  let k := (3*x^2-2*x^4)/(1-2*x^2)^2
  let err := fun i => frameF (frameX (r i))-frameF x-k*(frameX (r i)-x)
  have nn (i) := frame_tangent (frame_parts (rates i)).2.1 xp (frame_parts (rates i)).2.2.1 xu
  have excess : ∑ i,z i*err i=(S 4-S 8)-T*frameF x := by
    dsimp only [err]; simp_rw [show ∀ i,z i*(frameF (frameX (r i))-frameF x-k*(frameX (r i)-x))=
      z i*frameF (frameX (r i))-z i*frameF x-k*(z i*frameX (r i))+k*x*z i by intro i; ring]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,← d4,← xT];
    ring
  have upper : frameF x ≤ (S 4-S 8)/T := (le_div_iff₀ tp).mpr (by
    have p := sum_nonneg (s:=univ) fun i _ => mul_nonneg (zp i).le (nn i).1
    change 0≤∑ i,z i*err i at p; rw [excess] at p; linarith)
  have sharp : (S 4-S 8)/T=frameF x ↔ ∀ i j,r i=r j := by
    constructor
    · intro h
      have e : ∑ i,z i*err i=0 := by rw [excess]; linarith only [(div_eq_iff tp.ne').mp h]
      have same (i) : frameX (r i)=x := (nn i).2.mp ((mul_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (zp i).le (nn i).1)).mp e i
          (mem_univ i))).resolve_left (zp i).ne')
      intro i j; have q := (div_eq_div_iff (by positivity : 1+(r i)^2≠0)
        (by positivity : 1+(r j)^2≠0)).mp ((same i).trans (same j).symm)
      have eq : (r i-r j)*(1-r i*r j)=0 := by linear_combination q
      have ne : 1-r i*r j ≠ 0 := by
        nlinarith only [(rates i).2,mul_pos (rates i).1 (sub_pos.mpr (rates j).2)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ne)
    · intro h; let i := Classical.choice (inferInstance : Nonempty I); let R := r i
      have re : ∀ j,r j=R := fun j => h j i
      have eq : x=frameX R := by
        dsimp only [x]; simp_rw [re]; rw [← sum_mul]; field_simp [tp.ne']; exact mul_comm _ _
      rw [eq,d4]; simp_rw [re]; rw [← sum_mul]; field_simp [tp.ne']; exact mul_comm _ _
  have rpos : 0<1-4*x^2 := by nlinarith [mul_self_lt_mul_self xp.le xu]
  let v := Real.sqrt (1-4*x^2); have vp : 0<v := Real.sqrt_pos.mpr rpos
  have vv : v^2=1-4*x^2 := Real.sq_sqrt rpos.le
  let u := 2*x/(1+v); have up : 0<u := div_pos (by positivity) (by positivity)
  have uu : u<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have xx : frameX u=x := by
    have raw (X V : ℝ) (Vpos : 0<V) (vrel : V^2=1-4*X^2) :
        (2*X/(1+V))/(1+(2*X/(1+V))^2)=X := by
      apply (div_eq_iff (by positivity)).mpr
      field_simp [(by positivity : 1+V≠0)]; linear_combination -X*vrel
    exact raw x v vp vv
  let l := frameRead u 1-frameRead u 2; have lp : 0<l := (frame_parts ⟨up,uu⟩).1
  let c := T/l; let a := S 1-c*frameRead u 1
  have cl : c*l=T := div_mul_cancel₀ _ lp.ne'
  let f := fun n => a+c*frameRead u n
  have f1 : S 1=f 1 := by dsimp [f,a]; ring
  have f2 : S 2=f 2 := by dsimp only [f,l] at *; linarith only [d1,cl,f1]
  have f4 : S 4=f 4 := by
    have h := (frame_parts ⟨up,uu⟩).2.2.2.1; rw [xx] at h
    dsimp only [f] at *; rw [← xT] at d2; change frameRead u 2-frameRead u 4=l*x at h
    linear_combination f2-d2 + c*h+x*cl
  have f8 : S 8=f 8 ↔ (S 4-S 8)/T=frameF x := by
    have h := (frame_parts ⟨up,uu⟩).2.2.2.2; rw [xx] at h
    change frameRead u 4-frameRead u 8=l*frameF x at h
    rw [div_eq_iff tp.ne']; dsimp only [f] at *
    constructor <;> intro eq
    · linear_combination f4-eq+c*h+frameF x*cl
    · linear_combination f4-eq+c*h+frameF x*cl
  dsimp only
  change 0<S 1-S 2 ∧ 0<(S 2-S 4)/(S 1-S 2) ∧ (S 2-S 4)/(S 1-S 2)<1/2 ∧
    frameF ((S 2-S 4)/(S 1-S 2))≤(S 4-S 8)/(S 1-S 2) ∧
    ((S 4-S 8)/(S 1-S 2)=frameF ((S 2-S 4)/(S 1-S 2)) ↔ _) ∧ _
  rw [d1,d2]
  refine ⟨tp,xp,xu,upper,sharp,u,⟨up,uu⟩,a,c,div_pos tp lp,?_,?_,?_,?_,?_⟩
  · simpa only [f,S,frameRead,div_eq_mul_inv] using f1
  · simpa only [f,S,frameRead,div_eq_mul_inv] using f2
  · simpa only [f,S,frameRead,div_eq_mul_inv] using f4
  · simpa only [f,S,frameRead,div_eq_mul_inv] using f8.trans sharp
  · intro r0 hr0 A C Cp e1 e2 e4 e8
    let d0 := frameRead r0 1-frameRead r0 2
    have h1 (n : ℕ) : A+C/(1-r0^n)=A+C*frameRead r0 n := by rw [div_eq_mul_inv]; rfl
    change S 1=_ at e1; change S 2=_ at e2; change S 4=_ at e4; change S 8=_ at e8
    rw [h1] at e1 e2 e4 e8
    obtain ⟨pos,_,_,h2,h4⟩ := frame_parts hr0
    have T0 : T=C*d0 := by dsimp only [d0]; linarith only [d1,e1,e2]
    have root : x=frameX r0 := by
      apply mul_right_cancel₀ tp.ne'; rw [xT,← d2,T0]; dsimp only [d0]
      linear_combination e2-e4+C*h2
    apply sharp.mp; rw [root,div_eq_iff tp.ne',T0]; dsimp only [d0]
    linear_combination e4-e8+C*h4

end InformationTheory
