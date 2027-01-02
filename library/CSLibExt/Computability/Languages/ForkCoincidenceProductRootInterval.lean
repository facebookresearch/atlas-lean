/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Products of child demands and attainable root totals -/

@[expose] public section
namespace ForkMass
open Set

/-- **Terminal demands lie in closed bands and a fork specifies the product of its two demands.**
Under the product of the leaf-demand measure with itself, the mass of ordered pairs
first separating at a fork is twice this product; the split between the two children
is not given.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary parse shapes. The product constraints are local. Defined here. -/
inductive Plan where
  | tip (lo hi : ℝ) | fork (product : ℝ) (left right : Plan)

/-- **A total is attainable if both child totals can be chosen simultaneously.**
Invalid nonpositive products and nonpositive terminal lower bounds are excluded.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks. The feasible-demand semantics is local. Defined here. -/
def feasible : Plan → ℝ → Prop
  | .tip l h,t => 0<l ∧ l≤t ∧ t≤h
  | .fork q a b,t => 0<q ∧ ∃ x y,feasible a x ∧ feasible b y ∧ x*y=q ∧ t=x+y

/-- **Propagate a possibly empty total-demand band toward the root.**
When both child bands survive, the left demand must respect its own band and
the reciprocal image of the right one. A clipped square root locates the minimum
combined demand, which need not be attained at either endpoint.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parses. The inverse band rule is local. Defined here. -/
noncomputable def band : Plan → Option (ℝ × ℝ)
  | .tip l h => if 0<l ∧ l≤h then some (l,h) else none
  | .fork q a b => do
    let (l,h) ← band a
    let (u,v) ← band b
    let A := max l (q/v); let B := min h (q/u)
    if 0<q ∧ A≤B then
      let f := fun x : ℝ => x+q/x
      return (f (max A (min B (Real.sqrt q))),max (f A) (f B))
    else none

/-- **Split coincidences determine the entire attainable demand interval, without holes.**
Every number between the returned endpoints is realized by one set of leaf
demands respecting all the fork products; numbers outside are impossible. An
empty band rules out the readings. In particular feasible left and right
subtrees may be jointly inconsistent with a measured split.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary fork structure. The root-mass inverse is local. Proved here. -/
theorem exactBand (p : Plan) : (∀ l h,band p=some (l,h) → 0<l ∧ l≤h) ∧
    ∀ t,feasible p t ↔ ∃ l h,band p=some (l,h) ∧ l≤t ∧ t≤h := by
  have image (q A B : ℝ) (qp : 0<q) (ap : 0<A) (ab : A≤B) :
      let f := fun x : ℝ => x+q/x
      let c := max A (min B (Real.sqrt q))
      f '' Icc A B=Icc (f c) (max (f A) (f B)) := by
    intro f c; have root := Real.sq_sqrt qp.le; have rp := Real.sqrt_nonneg q
    have cmp x y (xp : 0<x) (yp : 0<y) : f x≤f y ↔ 0≤(y-x)*(x*y-q) := by
      dsimp [f]; constructor <;> intro h <;> field_simp at * <;> nlinarith
    have decr x y (xp : 0<x) (xy : x≤y) (yr : y≤Real.sqrt q) : f y≤f x := by
      apply (cmp _ _ (xp.trans_le xy) xp).2
      have le : y*x≤q := by nlinarith [mul_le_mul_of_nonneg_left xy (xp.trans_le xy).le,
        mul_self_le_mul_self (xp.trans_le xy).le yr]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have incr x y (xp : 0<x) (xy : x≤y) (xr : Real.sqrt q≤x) : f x≤f y := by
      apply (cmp _ _ xp (xp.trans_le xy)).2
      have le : q≤x*y := by
        nlinarith [mul_self_le_mul_self rp xr,mul_le_mul_of_nonneg_left xy xp.le]
      exact mul_nonneg (by linarith) (by linarith)
    have bounds x (hx : x ∈ Icc A B) : f c≤f x ∧ f x≤max (f A) (f B) := by
      obtain ⟨ax,xb⟩ := hx; have x0 := ap.trans_le ax
      by_cases h : Real.sqrt q≤A
      · have eq : c=A := by dsimp [c]; order
        rw [eq]; exact ⟨incr _ _ ap ax h,(incr _ _ x0 xb (h.trans ax)).trans (le_max_right ..)⟩
      by_cases k : B≤Real.sqrt q
      · have eq : c=B := by dsimp [c]; order
        rw [eq]; exact ⟨decr _ _ x0 xb k,(decr _ _ ap ax (xb.trans k)).trans (le_max_left ..)⟩
      have eq : c=Real.sqrt q := by dsimp [c]; order
      rw [eq]; by_cases e : x≤Real.sqrt q
      · exact ⟨decr _ _ x0 e le_rfl,(decr _ _ ap ax e).trans (le_max_left ..)⟩
      · exact ⟨incr _ _ (Real.sqrt_pos.mpr qp) (le_of_not_ge e) le_rfl,
          (incr _ _ x0 xb (le_of_not_ge e)).trans (le_max_right ..)⟩
    have cont : ContinuousOn f (Icc A B) := continuousOn_id.add
      (continuousOn_const.div continuousOn_id (fun _ m => (ap.trans_le m.1).ne'))
    have inside : c ∈ Icc A B := by dsimp [c,Icc]; constructor <;> order
    have top : max (f A) (f B) ∈ f '' Icc A B := by
      rcases le_total (f A) (f B) with h|h
      · rw [max_eq_right h]; exact ⟨B,⟨ab,le_rfl⟩,rfl⟩
      · rw [max_eq_left h]; exact ⟨A,⟨le_rfl,ab⟩,rfl⟩
    exact Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; exact bounds _ h)
      ((isPreconnected_Icc.image f cont).ordConnected.out ⟨c,inside,rfl⟩ top)
  induction p with
  | tip l h => simp only [band,feasible]; split_ifs <;> simp_all; grind
  | fork q a b ia ib =>
    cases ha : band a with
    | none => simp [band,ha,feasible,ia.2]
    | some left =>
      obtain ⟨l,h⟩ := left; obtain ⟨lp,lh⟩ := ia.1 _ _ ha
      cases hb : band b with
      | none => simp [band,ha,hb,feasible,ib.2]
      | some right =>
        obtain ⟨u,v⟩ := right; obtain ⟨up,uv⟩ := ib.1 _ _ hb
        have fa x : feasible a x ↔ l≤x ∧ x≤h := by simp [ia.2,ha]
        have fb y : feasible b y ↔ u≤y ∧ y≤v := by simp [ib.2,hb]
        let A := max l (q/v); let B := min h (q/u); let f := fun x : ℝ => x+q/x
        let c := max A (min B (Real.sqrt q)); have ap : 0<A := lp.trans_le (le_max_left ..)
        have fit t : feasible (.fork q a b) t ↔ 0<q ∧ t ∈ f '' Icc A B := by
          simp only [feasible,fa,fb]; constructor
          · rintro ⟨qp,x,y,⟨lx,xh⟩,⟨uy,yv⟩,prod,rfl⟩; have xp := lp.trans_le lx
            have xv : q/v≤x := (div_le_iff₀ (up.trans_le uv)).2 (by
              nlinarith [mul_le_mul_of_nonneg_left yv xp.le])
            have xu : x≤q/u := (le_div_iff₀ up).2 (by
              nlinarith [mul_le_mul_of_nonneg_left uy xp.le])
            refine ⟨qp,x,⟨max_le lx xv,le_min xh xu⟩,?_⟩
            dsimp [f]; rw [←prod,mul_div_cancel_left₀ _ xp.ne']
          · rintro ⟨qp,x,⟨ax,xb⟩,rfl⟩; have xp := ap.trans_le ax
            have xl := (max_le_iff.mp ax).1; have xv := (max_le_iff.mp ax).2
            have xh := (le_min_iff.mp xb).1; have xu := (le_min_iff.mp xb).2
            refine ⟨qp,x,q/x,⟨xl,xh⟩,⟨(le_div_iff₀ xp).2 ?_,(div_le_iff₀ xp).2 ?_⟩,?_,rfl⟩
            · nlinarith [(le_div_iff₀ up).1 xu]
            · nlinarith [(div_le_iff₀ (up.trans_le uv)).1 xv]
            · field_simp
        have calcBand : band (.fork q a b)=
            (if 0<q ∧ A≤B then some (f c,max (f A) (f B)) else none) := by
          simp [band,ha,hb,A,B,c,f]
        rw [calcBand]; by_cases ok : 0<q ∧ A≤B
        · simp only [ok]; have equal := image q A B ok.1 ap ok.2
          have cm : c ∈ Icc A B := by dsimp [c]; constructor <;> order
          have cp : 0<f c := add_pos (ap.trans_le cm.1) (div_pos ok.1 (ap.trans_le cm.1))
          have mem : f c ∈ Icc (f c) (max (f A) (f B)) := equal ▸ ⟨c,cm,rfl⟩
          constructor
          · rintro _ _ eq; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq); exact ⟨cp,mem.2⟩
          · intro t; rw [fit]
            change f '' Icc A B=Icc (f c) (max (f A) (f B)) at equal
            simp [equal,ok.1]
        · simp only [ok,ite_false]; constructor
          · simp
          · intro t; rw [fit]; constructor
            · rintro ⟨qp,x,⟨ax,xb⟩,_⟩; exact False.elim (ok ⟨qp,ax.trans xb⟩)
            · rintro ⟨_,_,z,_,_⟩; cases z

end ForkMass
