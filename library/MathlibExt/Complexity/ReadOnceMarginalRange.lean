/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Read-once AND/OR tree with prescribed leaf probabilities.**
Each leaf is a separate bit. A true branch flag denotes AND; a false flag denotes OR.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.2, p. 44, for the two gates. -/
inductive MarginalGate where
  | leaf (p : Set.Icc (0:ℝ) 1)
  | join (both : Bool) (left right : MarginalGate)

namespace MarginalGate
/-- **Leaf assignments for a read-once tree.**
An assignment selects one bit at every leaf.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.2, p. 44, for the two gates. -/
def Input : MarginalGate → Type
  | .leaf _ => Bool
  | .join _ l r => l.Input × r.Input

instance finiteInput : (t : MarginalGate) → Fintype t.Input
  | .leaf _ => inferInstanceAs (Fintype Bool)
  | .join _ l r => @instFintypeProd _ _ (finiteInput l) (finiteInput r)

/-- **Root value of a read-once tree.**
Combine the two child values at each branch by its specified gate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.2, p. 44, for the two gates. -/
def bit : (t : MarginalGate) → t.Input → Bool
  | .leaf _,x => x
  | .join b l r,(x,y) => if b then l.bit x && r.bit y else l.bit x || r.bit y

/-- **Joint mass tables with specified leaf marginals.**
The table is nonnegative and its one-bit marginals are the probabilities specified at the leaves.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.2, p. 44, for the two gates. -/
def fits : (t : MarginalGate) → (t.Input → ℝ) → Prop
  | .leaf p,w => w true=p ∧ w false=1-p
  | .join _ l r,w => (∀ x,0≤w x) ∧ l.fits (fun x => ∑ y : r.Input,w (x,y)) ∧
        r.fits (fun y => ∑ x : l.Input,w (x,y))

/-- **Interval endpoints for a tree of conjunctions and disjunctions.**
AND uses the lower sum-minus-one bound and the smaller upper bound. OR uses the larger lower
bound and the upper sum bound, with all values clipped to the unit interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.2, p. 44, for the two gates. -/
def bounds : MarginalGate → ℝ × ℝ
  | .leaf p => (p,p)
  | .join true l r => (max 0 (l.bounds.1+r.bounds.1-1),min l.bounds.2 r.bounds.2)
  | .join false l r => (max l.bounds.1 r.bounds.1,min 1 (l.bounds.2+r.bounds.2))

private def prob (t : MarginalGate) (w : t.Input → ℝ) := ∑ x,if t.bit x then w x else 0

private lemma law (t : MarginalGate) (w : t.Input → ℝ) (h : t.fits w)
    : (∀ x,0≤w x) ∧ (∑ x,w x)=1 := by
  induction t with
  | leaf p =>
    change w true=(p:ℝ) ∧ w false=1-p at h
    exact ⟨by intro x; cases x <;> simp_all [p.2.1,p.2.2,sub_nonneg],
      by
        have e := Fintype.sum_bool (fun x : Bool => w x)
        rw [h.1,h.2] at e; exact e.trans (by ring)⟩
  | join b l r il _ =>
    refine ⟨h.1,?_⟩; change (∑ x : l.Input × r.Input,w x)=1
    exact (Fintype.sum_prod_type (fun z : l.Input × r.Input => w z)).trans (il _ h.2.1).2

private lemma mix (t : MarginalGate) (w v : t.Input → ℝ) (hw : t.fits w) (hv : t.fits v)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : t.fits (fun x => (1-a) * w x + a * v x) := by
  induction t with
  | leaf p =>
    obtain ⟨l,r⟩ := hw; obtain ⟨g,h⟩ := hv
    constructor <;> dsimp only <;> first | (rw [l,g]; ring) | (rw [r,h]; ring)
  | join b l r il ir =>
    refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hw.1 x))
      (mul_nonneg ha.1 (hv.1 x)),?_,?_⟩
    · simp only [sum_add_distrib,←mul_sum]; exact il _ _ hw.2.1 hv.2.1
    · simp only [sum_add_distrib,←mul_sum]; exact ir _ _ hw.2.2 hv.2.2

private lemma merge {A B : Type} [Fintype A] [Fintype B] (P : A → ℝ) (Q : B → ℝ)
    (p₀ : ∀ x, 0 ≤ P x) (q₀ : ∀ y, 0 ≤ Q y) (p₁ : ∑ x, P x = 1) (q₁ : ∑ y, Q y = 1)
    (g : A → Bool) (h : B → Bool) (t : ℝ) :
    let a := ∑ x,if g x then P x else 0; let b := ∑ y,if h y then Q y else 0
    max 0 (a+b-1)≤t → t≤min a b → ∃ w : A × B → ℝ,(∀ z,0≤w z) ∧
      (∀ x,(∑ y,w (x,y))=P x) ∧ (∀ y,(∑ x,w (x,y))=Q y) ∧
      (∑ z,if g z.1 && h z.2 then w z else 0)=t := by
  classical
  intro a b lo hi
  let mass {K : Type} [Fintype K] (p : K → ℝ) (f : K → Bool) (i : Bool) :=
    ∑ x,if f x=i then p x else 0
  have total {K : Type} [Fintype K] (p : K → ℝ) (f : K → Bool) (one : (∑ x,p x)=1) :
      mass p f false=1-mass p f true := by
    have each x : (if f x=false then p x else 0)+(if f x=true then p x else 0)=p x := by
      cases f x <;> simp
    dsimp only [mass]; apply eq_sub_of_add_eq; rw [←sum_add_distrib]; simpa only [each] using one
  let D := fun i j : Bool => if i then (if j then t else a-t) else (if j then b-t else 1-a-b+t)
  have nn i j : 0≤D i j := by
    cases i <;> cases j <;> dsimp [D] <;>
      linarith only [(max_le_iff.mp lo).1,(max_le_iff.mp lo).2,
        (le_min_iff.mp hi).1,(le_min_iff.mp hi).2]
  have row i : (∑ j,D i j)=mass P g i := by
    cases i <;> simp [D,total P g p₁] <;> dsimp [mass,a,b]
  have col j : (∑ i,D i j)=mass Q h j := by
    cases j <;> simp [D,total Q h q₁] <;> dsimp [mass,a,b]; ring
  let w := fun z : A × B => D (g z.1) (h z.2)*(P z.1/mass P g (g z.1))*(Q z.2/mass Q h (h z.2))
  have prob₀ {K : Type} [Fintype K] (p : K → ℝ) (f : K → Bool) (pos : ∀ x,0≤p x) i : 0≤mass p f i :=
    sum_nonneg fun x _ => by split_ifs <;> first | exact pos x | exact le_rfl
  have reduce {K : Type} [Fintype K] (p : K → ℝ) (f : K → Bool) (pos : ∀ x,0≤p x) (v : Bool → ℝ)
      (small : ∀ i,mass p f i=0 → v i=0) : (∑ x,v (f x)*(p x/mass p f (f x)))=∑ i,v i := by
    rw [←sum_fiberwise_of_maps_to (fun x (_ : x∈univ) => mem_univ (f x))]
    apply sum_congr rfl; intro i _
    have row0 : (∑ x∈univ.filter (fun x => f x=i),p x)=mass p f i := by simp [mass,sum_filter]
    have e := sum_congr (s₁ := univ.filter (fun x => f x=i)) rfl (fun x hx =>
      show v (f x)*(p x/mass p f (f x))=v i*(p x/mass p f i) by rw [(mem_filter.mp hx).2])
    rw [e,←mul_sum,←sum_div,row0]; by_cases z : mass p f i=0
    · simp [z,small i z]
    · simp [z]
  have atom {K : Type} [Fintype K] (p : K → ℝ) (f : K → Bool) (pos : ∀ x,0≤p x) x :
      mass p f (f x)*(p x/mass p f (f x))=p x := by
    by_cases h : mass p f (f x)=0
    · have le := single_le_sum (s := univ) (f := fun y => if f y=f x then p y else 0)
        (fun y _ => by split_ifs <;> first | exact pos y | exact le_rfl) (mem_univ x)
      change (if f x=f x then p x else 0)≤mass p f (f x) at le
      simp [h] at le ⊢; linarith only [le,pos x]
    · field_simp
  have zr i j (z : mass P g i=0) : D i j=0 :=
    le_antisymm ((single_le_sum (fun j _ => nn i j) (mem_univ j)).trans_eq
      ((row i).trans z)) (nn i j)
  have zc i j (z : mass Q h j=0) : D i j=0 :=
    le_antisymm ((single_le_sum (fun i _ => nn i j) (mem_univ i)).trans_eq
      ((col j).trans z)) (nn i j)
  have inner x (V : Bool → ℝ) : (∑ y,V (h y)*w (x,y))=(P x/mass P g (g x))*(∑ j,V j*D (g x) j) := by
    have e y : V (h y)*w (x,y)=(P x/mass P g (g x))*
        ((V (h y)*D (g x) (h y))*(Q y/mass Q h (h y))) := by dsimp only [w]; ring
    simp_rw [e,←mul_sum]
    rw [reduce Q h q₀ (fun j => V j*D (g x) j) (fun j z => by rw [zc _ _ z,mul_zero])]
  refine ⟨w,fun z => mul_nonneg (mul_nonneg (nn ..) (div_nonneg (p₀ _) (prob₀ P g p₀ _)))
    (div_nonneg (q₀ _) (prob₀ Q h q₀ _)),?_,?_,?_⟩
  · intro x; have v := inner x (fun _ => 1); simp only [one_mul,row] at v
    rw [v,mul_comm,atom P g p₀]
  · intro y; dsimp only [w]; rw [←sum_mul,reduce P g p₀ (fun i => D i (h y)) (fun i h => zr i _ h),
      col,atom Q h q₀]
  · rw [Fintype.sum_prod_type]; let V := fun i : Bool => if i then (1:ℝ) else 0
    have eq x y : (if g x && h y then w (x,y) else 0)=V (g x)*(V (h y)*w (x,y)) := by
      cases g x <;> cases h y <;> simp [V]
    simp_rw [eq,←mul_sum,inner]
    have e x : V (g x)*(P x/mass P g (g x)*(∑ j,V j*D (g x) j))=
        (V (g x)*D (g x) true)*(P x/mass P g (g x)) := by simp [V]; ring
    simp_rw [e]; rw [reduce P g p₀ (fun i => V i*D i true) (fun i z => by rw [zr _ _ z,mul_zero])]
    simp [V,D]

/-- **A read-once AND/OR tree has an exact interval from leaf marginals alone.**
The leaves have given probabilities of one and may be arbitrarily dependent. For an AND
gate combine lower endpoints by $\max(0,l_1+l_2-1)$ and upper endpoints by $\min(u_1,u_2)$.
For OR use $\max(l_1,l_2)$ and $\min(1,u_1+u_2)$. Every probability in the resulting
closed interval is realized by a joint table of all leaf bits; none outside it is possible.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definitions 2.1–2.2, pp. 43–44, give examples of Boolean gates. The
attainable probability interval for AND/OR trees with prescribed leaf marginals is proved here. -/
theorem read_once_marginal_range (t : MarginalGate) : ∀ z : ℝ,
    (∃ w : t.Input → ℝ,t.fits w ∧ (∑ x,if t.bit x then w x else 0)=z) ↔
      z∈Set.Icc t.bounds.1 t.bounds.2 := by
  classical
  suffices h : (∀ w,t.fits w → prob t w∈Set.Icc t.bounds.1 t.bounds.2) ∧
      (∃ L,t.fits L ∧ prob t L=t.bounds.1) ∧ (∃ U,t.fits U ∧ prob t U=t.bounds.2) by
    intro z; constructor
    · rintro ⟨w,hw,rfl⟩; exact h.1 w hw
    · intro hz; obtain ⟨L,l,lo⟩ := h.2.1; obtain ⟨U,u,up⟩ := h.2.2
      by_cases e : t.bounds.1=t.bounds.2
      · exact ⟨L,l,lo.trans (le_antisymm hz.1 (hz.2.trans_eq e.symm))⟩
      let a := (z-t.bounds.1)/(t.bounds.2-t.bounds.1)
      have pos := sub_pos.mpr ((hz.1.trans hz.2).lt_of_ne e)
      have valid : a∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hz.1) pos.le,
        (div_le_one pos).mpr (sub_le_sub_right hz.2 _)⟩
      refine ⟨_,mix t L U l u a valid,?_⟩
      have eq x : (if t.bit x then (1-a)*L x+a*U x else 0)=
          (1-a)*(if t.bit x then L x else 0)+a*(if t.bit x then U x else 0) := by split_ifs <;> ring
      simp_rw [eq,sum_add_distrib,←mul_sum]; change (1-a)*prob t L+a*prob t U=z; rw [lo,up]
      have v := div_mul_cancel₀ (z-t.bounds.1) pos.ne'; dsimp only [a]
      linarith only [v]
  induction t with
  | leaf p =>
    let w := fun b : Bool => if b then (p:ℝ) else 1-p
    refine ⟨fun v h => ?_,⟨w,⟨rfl,rfl⟩,?_⟩,w,⟨rfl,rfl⟩,?_⟩
    · change (∑ x : Bool,if x then v x else 0)∈Set.Icc (p:ℝ) p; simp [h.1]
    all_goals change (∑ b : Bool,if b then w b else 0)=_; simp [w,bounds]
  | join op l r il ir =>
    have descr (w : l.Input × r.Input → ℝ) (hw : (join op l r).fits w) :
        let a := prob l (fun x => ∑ y,w (x,y)); let b := prob r (fun y => ∑ x,w (x,y))
        let t := ∑ z : l.Input × r.Input,if l.bit z.1 && r.bit z.2 then w z else 0
        0≤t ∧ t≤a ∧ t≤b ∧ a+b-1≤t ∧ prob (join op l r) w=(if op then t else a+b-t) := by
      intro a b t; let E := fun (f : l.Input × r.Input → ℝ) => ∑ z,f z*w z
      let L := fun z : l.Input × r.Input => if l.bit z.1 then (1:ℝ) else 0
      let R := fun z : l.Input × r.Input => if r.bit z.2 then (1:ℝ) else 0
      have al : E L=a := by
        dsimp only [E,L,a,prob]; rw [Fintype.sum_prod_type]; apply sum_congr rfl
        intro i _; cases v : l.bit i <;> simp [v]
      have br : E R=b := by
        dsimp only [E,R,b,prob]; rw [Fintype.sum_prod_type,sum_comm]; apply sum_congr rfl
        intro i _; cases v : r.bit i <;> simp [v]
      have tot : (∑ z : l.Input × r.Input,w z)=1 :=
        (Fintype.sum_prod_type _).trans (law _ _ hw.2.1).2
      have pt (z : l.Input × r.Input) : (if l.bit z.1 && r.bit z.2 then w z else 0)≤L z*w z ∧
          (if l.bit z.1 && r.bit z.2 then w z else 0)≤R z*w z ∧
          L z*w z+R z*w z-w z≤(if l.bit z.1 && r.bit z.2 then w z else 0) := by
        cases a : l.bit z.1 <;> cases b : r.bit z.2 <;> simp [L,R,a,b,hw.1 z]
      refine ⟨sum_nonneg (fun z _ => by split_ifs <;> first | exact hw.1 z | exact le_rfl),
        al ▸ sum_le_sum (fun z _ => (pt z).1),
        br ▸ sum_le_sum (fun z _ => (pt z).2.1),?_,?_⟩
      · have e := sum_le_sum (s := univ) (fun z _ => (pt z).2.2)
        rw [sum_sub_distrib,sum_add_distrib,tot] at e; exact al ▸ br ▸ e
      · cases op
        · change _=a+b-t; rw [←al,←br]; dsimp only [E,t,prob,bit]
          rw [←sum_add_distrib,←sum_sub_distrib]; apply sum_congr rfl; rintro ⟨x,y⟩ _
          cases u : l.bit x <;> cases v : r.bit y <;> simp [bit,L,R,u,v]
        · rfl
    have ends (P Q) (lp : l.fits P) (rq : r.fits Q) (t : ℝ)
        (lo : max 0 (prob l P+prob r Q-1)≤t) (hi : t≤min (prob l P) (prob r Q)) :
        ∃ w,(join op l r).fits w ∧ prob (join op l r) w=if op then t else prob l P+prob r Q-t := by
      obtain ⟨w,nn,row,col,pair⟩ := merge P Q (law _ _ lp).1 (law _ _ rq).1
        (law _ _ lp).2 (law _ _ rq).2 l.bit r.bit t lo hi
      have valid : (join op l r).fits w := ⟨nn,(funext row) ▸ lp,(funext col) ▸ rq⟩
      have v := (descr w valid).2.2.2.2; simp only [funext row,funext col,pair] at v
      exact ⟨w,valid,v⟩
    have ran (T : MarginalGate) (v : T.Input → ℝ) (h : T.fits v) : 0≤prob T v ∧ prob T v≤1 := by
      constructor
      · apply sum_nonneg; intro i _; split_ifs <;> first | exact (law _ _ h).1 i | exact le_rfl
      · rw [←(law _ _ h).2]; apply sum_le_sum; intro i _
        split_ifs <;> first | exact le_rfl | exact (law _ _ h).1 i
    obtain ⟨L,lp,ll⟩ := il.2.1; obtain ⟨R,rp,rr⟩ := ir.2.1
    obtain ⟨U,up,uu⟩ := il.2.2; obtain ⟨V,vp,vv⟩ := ir.2.2
    refine ⟨?_,?_,?_⟩
    · intro w hw; have l0 := il.1 _ hw.2.1; have r0 := ir.1 _ hw.2.2; have d := descr w hw
      rw [d.2.2.2.2]; cases op <;> simp only [bounds,Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;> grind
    · have a := ran _ L lp; have b := ran _ R rp; cases op
      · obtain ⟨w,h,e⟩ := ends L R lp rp (min (prob l L) (prob r R)) (by grind) (by rfl)
        exact ⟨w,h,by rw [e,ll,rr]; dsimp [bounds]; grind⟩
      · obtain ⟨w,h,e⟩ := ends L R lp rp (max 0 (prob l L+prob r R-1)) le_rfl (by grind)
        exact ⟨w,h,by simpa [bounds,ll,rr] using e⟩
    · have a := ran _ U up; have b := ran _ V vp; cases op
      · obtain ⟨w,h,e⟩ := ends U V up vp (max 0 (prob l U+prob r V-1)) le_rfl (by grind)
        exact ⟨w,h,by rw [e,uu,vv]; dsimp [bounds]; grind⟩
      · obtain ⟨w,h,e⟩ := ends U V up vp (min (prob l U) (prob r V)) (by grind) le_rfl
        exact ⟨w,h,by simpa [bounds,uu,vv] using e⟩

end MarginalGate
end MathlibExt.Probability
