/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private noncomputable def flag (c x : ℝ) : ℝ := if c≤x ∧ x≤1-c then 1 else 0
private noncomputable def tilt (c x : ℝ) := flag c x*(2*x-1)
private noncomputable def slack (c x y : ℝ) :=
  2*(1-2*c)*(x+y-max x y-x*y)-c*(1-2*c)*flag c x*flag c y-c*tilt c x*tilt c y

private theorem pieces (c x y : ℝ) (hc : c < 1 / 2)
    (px : x ∈ Icc (0 : ℝ) 1) (py : y ∈ Icc (0 : ℝ) 1) :
    0≤slack c x y ∧ (slack c x x=0 → x=0 ∨ x=c ∨ x=1-c ∨ x=1) := by
  have z : 0<1-2*c := by linarith
  have core (a b : ℝ) (ab : a ≤ b) (pa : a∈Icc (0:ℝ) 1) (pb : b∈Icc (0:ℝ) 1) :
      slack c a b=if c≤a ∧ a≤1-c ∧ c≤b ∧ b≤1-c then 2*(a-c)*(1-c-b) else 2*(1-2*c)*a*(1-b) := by
    dsimp only [slack,tilt,flag]; rw [max_eq_right ab]
    split_ifs <;> first | (exfalso; tauto) | ring
  have nn (a b : ℝ) (ab : a ≤ b) (pa : a∈Icc (0:ℝ) 1) (pb : b∈Icc (0:ℝ) 1) : 0≤slack c a b := by
    rw [core a b ab pa pb]; split_ifs with h
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.1)) (sub_nonneg.mpr h.2.2.2)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) z.le) pa.1) (sub_nonneg.mpr pb.2)
  constructor
  · rcases le_total x y with le|le
    · exact nn x y le px py
    · have eq : slack c x y=slack c y x := by dsimp [slack]; rw [max_comm x y]; ring
      rw [eq]; exact nn y x le py px
  · rw [core x x le_rfl px px]; split_ifs <;> intro h
    all_goals simp only [mul_eq_zero,OfNat.ofNat_ne_zero,false_or,z.ne',sub_eq_zero] at h
    all_goals rcases h with h|h <;> first | exact Or.inl h | exact Or.inr (Or.inl h) |
      exact Or.inr (Or.inr (Or.inl h.symm)) | exact Or.inr (Or.inr (Or.inr h.symm))

private theorem fourZero (c x y : ℝ) (pc : 0 < c) (hc : c < 1 / 2)
    (px : x = 0 ∨ x = c ∨ x = 1 - c ∨ x = 1) (py : y = 0 ∨ y = c ∨ y = 1 - c ∨ y = 1) :
    slack c x y=0 := by
  have f0 : flag c 0=0 := ite_eq_right (fun h => pc.not_ge h.1)
  have f1 : flag c 1=0 := ite_eq_right (fun h => by linarith [h.2])
  have fl : flag c c=1 := ite_eq_left ⟨le_rfl,by linarith⟩
  have fr : flag c (1-c)=1 := ite_eq_left ⟨by linarith,le_rfl⟩
  rcases px with q|q|q|q <;> rcases py with h|h|h|h <;> rw [q,h] <;>
    simp only [slack,tilt,f0,f1,fl,fr,max_def] <;> split_ifs <;> first | (exfalso; linarith) | ring

private theorem bandCore {I : Type*} [Fintype I] (w x : I → ℝ)
    (pos : ∀ i, 0 < w i) (unit : (∑ i, w i) = 1) (box : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (c : ℝ) (pc : 0 < c) (hc : c < 1 / 2) :
    let E := fun f : I → ℝ => ∑ i,w i*f i
    let m := E x; let V := E fun i => E fun j => max (x i) (x j)
    let a := fun i => if x i∈Icc c (1-c) then (1:ℝ) else 0
    let b := E a; let z := E fun i => a i*(2*x i-1)
    let L := 2*(1-2*c)*(m*(2-m)-V)-c*(1-2*c)*b^2-c*z^2
    0≤L ∧ (L=0 ↔ ∀ i,x i=0 ∨ x i=c ∨ x i=1-c ∨ x i=1) := by
  classical
  intro E m V a b z L
  have add (f g : I → ℝ) : E (fun i => f i+g i)=E f+E g := by simp [E,mul_add,sum_add_distrib]
  have sub (f g : I → ℝ) : E (fun i => f i-g i)=E f-E g := by simp [E,mul_sub,sum_sub_distrib]
  have factor (t : ℝ) (f : I → ℝ) : E (fun i => t*f i)=t*E f := by
    dsimp only [E]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have right (f : I → ℝ) (t : ℝ) : E (fun i => f i*t)=E f*t := by
    simp only [mul_comm _ t,factor]
  have const (t : ℝ) : E (fun _ => t)=t := by dsimp only [E]; rw [←sum_mul,unit,one_mul]
  have row i : E (fun j => slack c (x i) (x j))=
      2*(1-2*c)*(x i+m-(E fun j => max (x i) (x j))-x i*m)-
        c*(1-2*c)*a i*b-c*tilt c (x i)*z := by
    unfold slack; rw [sub,sub,factor,sub,sub,add,const,factor,factor,factor]; rfl
  have id : E (fun i => E (fun j => slack c (x i) (x j)))=L := by
    simp_rw [row]; rw [sub,sub,factor,sub,sub,add,const,right];
    have ea : E (fun i => c*(1-2*c)*a i*b)=c*(1-2*c)*b*b := by rw [right,factor]
    have ez : E (fun i => c*tilt c (x i)*z)=c*z*z := by rw [right,factor]; rfl
    rw [ea,ez]; change 2*(1-2*c)*(m+m-V-m*m)-c*(1-2*c)*b*b-c*z*z=L; dsimp only [L]; ring
  have nn i j := (pieces c (x i) (x j) hc (box i) (box j)).1
  have rn i : 0≤E (fun j => slack c (x i) (x j)) :=
    sum_nonneg (fun j _ => mul_nonneg (pos j).le (nn i j))
  have non : 0≤E (fun i => E fun j => slack c (x i) (x j)) := sum_nonneg fun i _ =>
    mul_nonneg (pos i).le (rn i)
  refine ⟨id ▸ non,?_⟩
  constructor
  · intro eq i; rw [←id] at eq
    have one := single_le_sum (s:=univ) (fun j _ => mul_nonneg (pos j).le (rn j)) (mem_univ i)
    have rz : E (fun j => slack c (x i) (x j))=0 := by
      apply le_antisymm _ (rn i); by_contra! h; exact (mul_pos (pos i) h).not_ge (eq ▸ one)
    have two := single_le_sum (s:=univ) (fun j _ => mul_nonneg (pos j).le (nn i j)) (mem_univ i)
    have zz : slack c (x i) (x i)=0 := by
      apply le_antisymm _ (nn i i); by_contra! h; exact (mul_pos (pos i) h).not_ge (rz ▸ two)
    exact (pieces c (x i) (x i) hc (box i) (box i)).2 zz
  · intro support; rw [←id]; dsimp only [E]; simp [fourZero c _ _ pc hc (support _) (support _)]


/-- **Two offer readings give a sharp upper limit on the unseen middle-price mass.**
Offers are independent draws from one finite law on $[0,1]$. Suppose the mean is $1/2$
and the expected better of two offers is $3/4-cr^2/2$, for $0<c<1/2$ and $0<r<1$.
Without observing any bracket counts, the maximum possible mass in $[c,1-c]$ is exactly
$r$. A law with these readings attains that maximum precisely when every offer price is
one of $0,c,1-c,1$ and the unnormalized band tilt (the weighted sum of $2x-1$ inside the
band) vanishes. The explicit attaining law gives each band endpoint mass $r/2$ and each
outer endpoint mass $(1-r)/2$. Both an interior band and exterior prices are thus present
at the optimum, not just a single rescaled bounded bracket.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies two independent price draws. The
inverse frontier for middle-price mass and the equality criterion from two readings are proved
here. -/
theorem best_offer_middle_band_deficit (c r : ℝ) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    let data := fun {I : Type} [Fintype I] (w x : I → ℝ) =>
      let E := fun f : I → ℝ => ∑ i,w i*f i
      let a := fun i => if x i∈Icc c (1-c) then (1:ℝ) else 0
      (E x,E (fun i => E (fun j => max (x i) (x j))),E a,E (fun i => a i*(2*x i-1)))
    let target := 3/4-c*r^2/2
    let W : Fin 4 → ℝ := ![(1-r)/2,r/2,r/2,(1-r)/2]
    let X : Fin 4 → ℝ := ![0,c,1-c,1]
    ((∀ i,0<W i) ∧ (∑ i,W i)=1 ∧ data W X=(1/2,target,r,0)) ∧
      ∀ {I : Type} [Fintype I] (w x : I → ℝ),(∀ i,0<w i) → (∑ i,w i)=1 →
        (∀ i,x i∈Icc (0:ℝ) 1) → let z := data w x
        z.1=1/2 → z.2.1=target → z.2.2.1≤r ∧
          (z.2.2.1=r ↔ z.2.2.2=0 ∧ ∀ i,x i=0 ∨ x i=c ∨ x i=1-c ∨ x i=1) := by
  classical
  intro data target W X
  have pc := hc.1; have ph := hc.2; have pr := hr.1; have ur := hr.2
  have scale : 0<1-2*c := by linarith
  have prod : 0<c*(1-2*c) := mul_pos pc scale
  have cert {I : Type} [Fintype I] (w x : I → ℝ) (pos : ∀ i,0<w i) (unit : (∑ i,w i)=1)
      (box : ∀ i,x i∈Icc (0:ℝ) 1) :
      let z := data w x
      let L := 2*(1-2*c)*(z.1*(2-z.1)-z.2.1)-c*(1-2*c)*z.2.2.1^2-c*z.2.2.2^2
      0≤L ∧ (L=0 ↔ ∀ i,x i=0 ∨ x i=c ∨ x i=1-c ∨ x i=1) :=
    bandCore w x pos unit box c pc ph
  constructor
  · have pos : ∀ i,0<W i := by intro i; fin_cases i <;> norm_num [W] <;> linarith
    have unit : (∑ i,W i)=1 := by norm_num [Fin.sum_univ_succ,W]; ring
    have ordered : c≤1-c := by linarith
    have c1 : 1-c<1 := by linarith
    have lv (i : Fin 4) : X i=0 ∨ X i=c ∨ X i=1-c ∨ X i=1 := by fin_cases i <;> simp [X]
    have box (i : Fin 4) : X i∈Icc (0:ℝ) 1 := by rcases lv i with e|e|e|e <;> rw [e] <;>
                                                    constructor <;> linarith
    have bits : (data W X).1=1/2 ∧ (data W X).2.2.1=r ∧ (data W X).2.2.2=0 := by
      dsimp only [data]; norm_num [W,X,Fin.sum_univ_succ,Set.mem_Icc,ordered,pc.not_ge,c1.not_ge]
      constructor <;> ring
    have eq := (cert W X pos unit box).2.mpr lv; rw [bits.1,bits.2.1,bits.2.2] at eq
    have mx : (data W X).2.1=target := by
      apply (mul_left_cancel₀ (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) scale)))
      dsimp only [target]; nlinarith only [eq]
    exact ⟨pos,unit,Prod.ext bits.1 (Prod.ext mx (Prod.ext bits.2.1 bits.2.2))⟩
  · intro I inst w x pos unit box z mean val
    let mass := z.2.2.1; let t := z.2.2.2
    let D := c*(1-2*c)*(r^2-mass^2)-c*t^2
    have eq : 2*(1-2*c)*(z.1*(2-z.1)-z.2.1)-c*(1-2*c)*mass^2-c*t^2=D := by
      rw [mean,val]; dsimp only [D,target]; ring
    have h := cert w x pos unit box; change 0≤_ ∧ _ at h
    have hD : 0≤D := eq ▸ h.1
    have b0 : 0≤mass := by
      change 0≤∑ i,w i*(if x i∈Icc c (1-c) then (1:ℝ) else 0)
      apply sum_nonneg; intro i _; apply mul_nonneg (pos i).le; split_ifs <;> norm_num
    have mult := mul_nonneg pc.le (sq_nonneg t)
    have cap : mass≤r := by
      by_contra! greater; have big := mul_pos prod (sub_pos.mpr ((sq_lt_sq₀ pr.le b0).mpr greater))
      dsimp only [D] at hD; nlinarith only [big,hD,mult]
    refine ⟨cap,?_⟩; constructor
    · intro b; change mass=r at b; have ht : t=0 := by
        dsimp only [D] at hD; rw [b] at hD; by_contra bad
        nlinarith only [hD,mul_pos pc (sq_pos_of_ne_zero bad)]
      exact ⟨ht,h.2.mp (by rw [eq]; dsimp only [D]; rw [b,ht]; ring)⟩
    · rintro ⟨ht,hs⟩; have hz := h.2.mpr hs
      rw [eq] at hz; change t=0 at ht; dsimp only [D] at hz; rw [ht] at hz
      apply le_antisymm cap; by_contra! short
      have g := mul_pos prod (sub_pos.mpr ((sq_lt_sq₀ b0 pr.le).mpr short))
      nlinarith only [hz,g]

end MathlibExt.Probability
