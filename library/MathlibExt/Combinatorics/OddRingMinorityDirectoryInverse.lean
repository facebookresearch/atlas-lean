/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Odd-ring minority directory calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes static collisions. The edge-by-edge triple
occupancy experiment, odd-cycle existence and uniqueness, and even-cycle obstruction are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OddRingMinorityDirectoryInverse
open Finset

/-- **Normalized edge mass of a role-blind minority triple.** Draw three times
independently with replacement from one address law. For two distinct addresses
of masses $x,y$, the chance of seeing one once and the other twice is $3xy(x+y)$.
The known choice of minority position is divided out. A common
positive scale can be absorbed into both endpoint masses by homogeneity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses collisions among static addresses. The
edge-triple experiment on a supplied ring is defined here. -/
def edge (x y : ℝ) := x*y*(x+y)

/-- **Arbitrary positive readings on an odd ring have a unique normalized fit.**
Let $2k+1\ge3$ addresses form a ring and report one positive edge mass per adjacent
pair. There is a normalized positive labeled address law and a positive scale whose
cube multiplies all model edge masses. Every other fit agrees on the scale and all
ring positions. On four addresses an alternating pair of distinct masses and its
one-place rotation give identical readings at the same gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses collisions in static hashing. Surjectivity,
normalized uniqueness and the even-ring obstruction for the minority directory are derived here.
-/
theorem inverse (k : ℕ) (pk : 0 < k) (h : ℕ → ℝ) (pos : ∀ i, 0 < h i) :
    let n := 2*k+1
    let fit := fun (p : ℕ → ℝ) g ↦ 0<g ∧ (∀ i≤n,0<p i) ∧ p n=p 0 ∧
      (∑ i∈range n,p i)=1 ∧ ∀ i<n,g^3*edge (p i) (p (i+1))=h i
    (∃ p g,fit p g ∧ ∀ P G,fit P G → g=G ∧ ∀ i≤n,p i=P i) ∧
      (let a := fun i : ℕ ↦ if Even i then (1/6:ℝ) else 1/3
       a 0≠a 1 ∧ (∑ i∈range 4,a i)=1 ∧ ∀ i,edge (a i) (a (i+1))=edge (a (i+1)) (a (i+2))) := by
  intro n fit
  let step := fun (w x : ℝ) ↦ (Real.sqrt (x^2+4*w/x)-x)/2
  have next w x (pw : 0<w) (px : 0<x) : 0<step w x ∧ edge x (step w x)=w := by
    have sq := Real.sq_sqrt (show 0≤x^2+4*w/x by positivity)
    have nn := Real.sqrt_nonneg (x^2+4*w/x)
    dsimp [step,edge]; constructor
    · have h : x<Real.sqrt (x^2+4*w/x) := by
        nlinarith only [sq,nn,px,div_pos (by linarith : 0<4*w) px]
      linarith
    · have e := div_mul_cancel₀ (4*w) px.ne'; linear_combination x*sq/4+e/4
  have mono x y z (px : 0<x) (py : 0<y) (yz : y<z) : edge x y<edge x z := by
    dsimp [edge]; nlinarith only [mul_pos (mul_pos px (sub_pos.mpr yz)) (by linarith : 0<x+y+z)]
  have rev w x y (pw : 0<w) (px : 0<x) (xy : x<y) : step w y<step w x := by
    obtain ⟨p,ex⟩ := next w x pw px; obtain ⟨q,ey⟩ := next w y pw (px.trans xy)
    by_contra! le; have a := mono (step w x) x y p px xy
    have b : edge y (step w x)≤edge y (step w y) := by
      rcases le.eq_or_lt with l|l
      · rw [l]
      · exact (mono _ _ _ (px.trans xy) p l).le
    dsimp [edge] at *; nlinarith only [a,b,ex,ey]
  let walk := fun (i : ℕ) (x : ℝ) ↦ Nat.rec (motive := fun _ ↦ ℝ) x (fun j y ↦ step (h j) y) i
  have pW i x (px : 0<x) : 0<walk i x := by
    induction i with
    | zero => exact px
    | succ j ih => exact (next _ _ (pos j) ih).1
  have cont i x (px : 0<x) : ContinuousAt (walk i) x := by
    induction i with
    | zero => exact continuousAt_id
    | succ j ih =>
      change ContinuousAt (fun y ↦ (Real.sqrt ((walk j y)^2+4*h j/(walk j y))-walk j y)/2) x
      have ne := (pW j x px).ne'; fun_prop (disch := assumption)
  have anti j x y (px : 0<x) (xy : x<y) : walk (2*j+1) y<walk (2*j+1) x := by
    induction j with
    | zero => exact rev _ _ _ (pos _) px xy
    | succ j ih =>
      have l := rev _ (walk (2*j+1) y) (walk (2*j+1) x) (pos (2*j+1))
        (pW (2*j+1) y (px.trans xy)) ih
      exact rev _ (walk (2*j+2) x) (walk (2*j+2) y) (pos (2*j+2)) (pW (2*j+2) x px) l
  let F := walk n
  have fixed : ∃! x : ℝ,0<x ∧ F x=x := by
    let v := F 1; have pv : 0<v := pW n 1 zero_lt_one
    let l := min 1 v; let u := max 1 v
    have pl : 0<l := lt_min zero_lt_one pv; have lu : l≤u := (min_le_left ..).trans (le_max_left ..)
    have fc : ContinuousOn (fun z ↦ F z-z) (Set.Icc l u) := fun z hz ↦
      ((cont n z (pl.trans_le hz.1)).sub continuousAt_id).continuousWithinAt
    have signs : F u-u≤0 ∧ 0≤F l-l := by
      rcases lt_trichotomy v 1 with e|e|e
      · rw [show l=v from min_eq_right e.le,show u=1 from max_eq_left e.le]
        have q := anti k v 1 pv e; change F 1<F v at q
        change F 1-1≤0 ∧ 0≤F v-v; change F 1<1 at e; dsimp only [v] at *; constructor <;> linarith
      · dsimp only [l,u]; rw [e,min_self,max_self]; change F 1=1 at e; simp [e]
      · rw [show l=1 from min_eq_left e.le,show u=v from max_eq_right e.le]
        have q := anti k 1 v zero_lt_one e; change F v<F 1 at q; change 1<F 1 at e
        dsimp only [v] at *; constructor <;> linarith
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' lu fc signs
    have fx : F x=x := sub_eq_zero.mp hz
    refine ⟨x,⟨pl.trans_le hx.1,fx⟩,?_⟩; rintro y ⟨py,fy⟩
    rcases lt_trichotomy y x with e|e|e
    · have z := anti k y x py e; change F x<F y at z; linarith
    · exact e
    · have z := anti k x y (pl.trans_le hx.1) e; change F y<F x at z; linarith
  obtain ⟨x,⟨px,fx⟩,only⟩ := fixed; let g := ∑ i∈range n,walk i x
  have pg : 0<g := sum_pos (fun i _ ↦ pW i x px) (nonempty_range_iff.mpr (by dsimp [n]; omega))
  let p := fun i ↦ walk i x/g
  have stepEq i : edge (walk i x) (walk (i+1) x)=h i := (next _ _ (pos i) (pW i x px)).2
  constructor
  · refine ⟨p,g,⟨pg,fun i _ ↦ div_pos (pW i x px) pg,?_,?_,?_⟩,?_⟩
    · change F x/g=x/g; rw [fx]
    · dsimp only [p]; rw [←sum_div]; exact div_self pg.ne'
    · intro i _; dsimp only [p,edge]; dsimp only [edge] at stepEq
      field_simp; linear_combination stepEq i
    · rintro P G ⟨pG,posP,wrap,total,edges⟩
      have trace i (hi : i≤n) : G*P i=walk i (G*P 0) := by
        induction i with
        | zero => rfl
        | succ j ih =>
          have z := edges j (by omega); have a := ih (by omega)
          have b := next (h j) (walk j (G*P 0)) (pos j) (pW j _ (mul_pos pG (posP 0 (by omega))))
          have e : edge (walk j (G*P 0)) (G*P (j+1))=h j := by
            rw [←a]; dsimp [edge] at *; linear_combination z
          have vPos := pW j (G*P 0) (mul_pos pG (posP 0 (by omega)))
          rcases lt_trichotomy (G*P (j+1)) (step (h j) (walk j (G*P 0))) with l|l|l
          · have q := mono _ _ _ vPos (mul_pos pG (posP _ hi)) l; linarith only [e,b.2,q]
          · exact l
          · have q := mono _ _ _ vPos b.1 l; linarith only [e,b.2,q]
      have same := only (G*P 0) ⟨mul_pos pG (posP 0 (by omega)),by
        change walk n _=_; rw [←trace n le_rfl,wrap]⟩
      have scale : G=g := by
        calc G = ∑ i∈range n,(G*P i) := by rw [←mul_sum,total,mul_one]
             _ = g := sum_congr rfl (fun i hi ↦ by rw [trace i (mem_range.mp hi).le,same])
      refine ⟨scale.symm,?_⟩; intro i hi; dsimp only [p]; apply (div_eq_iff pg.ne').mpr
      rw [←same,←trace i hi,←scale,mul_comm]
  · intro a; refine ⟨by norm_num [a],by norm_num [sum_range_succ,a],?_⟩; intro i
    have eq : a (i+2)=a i := by simp [a,Nat.even_add]
    rw [eq]; dsimp [edge]; ring

end MathlibExt.Combinatorics.OddRingMinorityDirectoryInverse
