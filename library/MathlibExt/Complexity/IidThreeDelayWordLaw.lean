/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def spin (i : Bool) : ℝ := if i then 1 else -1
private noncomputable def advance (a b c : ℝ) (s : Bool) (w : Bool → Bool → ℝ) (j i : Bool) :=
  ∑ k,w i k*(1+spin s*(a*spin j+b*spin i+c*spin k))/4
private def features (b c : ℝ) (w : Bool → Bool → ℝ) :=
  let m := ∑ i,∑ j,w i j; let t := ∑ i,∑ j,w i j*spin i; let u := ∑ i,∑ j,w i j*spin j
  let v := ∑ i,∑ j,w i j*spin i*spin j
  (m,b*t+c*u,c*t,c^2*v)
private noncomputable def update (u v : ℝ) (s : Bool) (f : ℝ × ℝ × ℝ × ℝ) :=
  let ⟨m,l,k,h⟩ := f; let t := spin s
  ((m+t*l)/2,(k+t*(u*m+h))/2,t*v*m/2,t*v*k/2)
private theorem follows (a b c : ℝ) (s : Bool) (w : Bool → Bool → ℝ) :
    features b c (advance a b c s w)=update (b*(a+c)) (a*c) s (features b c w) := by
  cases s <;> simp only [features,advance,update,spin,Fintype.sum_bool,Prod.mk.injEq]
  all_goals refine ⟨?_,?_,?_,?_⟩ <;> norm_num <;> ring

/-- **Every finite word of a three-delay unbiased reader sees only two collision rates.**
Draw iid delays independently of the entire iid fair sign stream, including the two past
signs. Read the current sign, its predecessor or the sign two steps back according to the
delay, with fixed positive probabilities $a,b,c$ summing to one. Knowing the entire
output-word law at every finite length is exactly equivalent to knowing $b(1-b)$ and $ac$.
Already the probabilities of the words $++$ and $+-+$ distinguish these two readings.
The endpoints may always exchange places. A *different* middle mass can fit exactly when
$b\ne1/2$ and $4ac\le b^2$, including equality; it must be $1-b$, and its two endpoint
masses are the positive roots of $t^2-bt+ac$. No additional observation of the unmodified
output stream alone can distinguish these fits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite coordinates. The
full three-delay word-law equivalence and complement boundary are derived here. -/
theorem iid_three_delay_word_law (a b c : ℝ) (pos : 0 < a ∧ 0 < b ∧ 0 < c) (unit : a + b + c = 1) :
    let law := fun (a b c : ℝ) (l : List Bool) =>
      let f := fun (s : Bool) (w : Bool → Bool → ℝ) (j i : Bool) =>
        let sign := fun b : Bool => if b then (1:ℝ) else -1
        ∑ k,w i k*(1+sign s*(a*sign j+b*sign i+c*sign k))/4
      let w := l.foldl (fun w s => f s w) (fun _ _ => (1/4:ℝ))
      ∑ i,∑ j,w i j
    let ok := fun A B C : ℝ => 0<A ∧ 0<B ∧ 0<C ∧ A+B+C=1
    let same := fun A B C => ∀ l,law a b c l=law A B C l
    (∀ A B C,ok A B C → (same A B C ↔ b*(1-b)=B*(1-B) ∧ a*c=A*C)) ∧
      (∀ A B C,ok A B C → (same A B C ↔ law a b c [true,true]=law A B C [true,true] ∧
        law a b c [true,false,true]=law A B C [true,false,true])) ∧
      ((∃ A B C,ok A B C ∧ same A B C ∧ B≠b) ↔ b≠1/2 ∧ 4*a*c≤b^2) := by
  intro law ok same
  have evo (l : List Bool) x y z (w : Bool → Bool → ℝ) :
      features y z (l.foldl (fun w s => advance x y z s w) w)=
        l.foldl (fun f s => update (y*(x+z)) (x*z) s f) (features y z w) := by
    induction l generalizing w with
    | nil => rfl
    | cons s l ih => simp only [List.foldl_cons,ih,follows]
  have key x y z l : law x y z l=(l.foldl (fun f s => update (y*(x+z)) (x*z) s f)
      ((1,0,0,0) : ℝ × ℝ × ℝ × ℝ)).1 := by
    have h := congrArg Prod.fst (evo l x y z (fun _ _ => 1/4)); change law x y z l=_ at h
    have zero : features y z (fun _ _ => 1/4)=(1,0,0,0) := by
      simp [features,spin]; norm_num
    rw [zero] at h; exact h
  have read2 x y z : law x y z [true,true]=(1+y*(x+z))/4 := by rw [key]; dsimp [update,spin]; ring
  have read3 x y z : law x y z [true,false,true]=(1-2*y*(x+z)+x*z)/8 := by
    rw [key]; dsimp [update,spin]; ring
  have two A B C (good : ok A B C) (p : law a b c [true,true]=law A B C [true,true])
      (q : law a b c [true,false,true]=law A B C [true,false,true]) :
      b*(1-b)=B*(1-B) ∧ a*c=A*C := by
    rw [read2 a b c,read2 A B C] at p; rw [read3 a b c,read3 A B C] at q
    exact ⟨by linear_combination 4*p-b*unit+B*good.2.2.2,by linear_combination 8*q+8*p⟩
  have rule A B C (good : ok A B C) : same A B C ↔ b*(1-b)=B*(1-B) ∧ a*c=A*C := by
    constructor
    · intro h; exact two A B C good (h _) (h _)
    · rintro ⟨x,y⟩ l; rw [key a b c,key A B C,show a+c=1-b by linarith only [unit],
        show A+C=1-B by linarith only [good.2.2.2],x,y]
  refine ⟨rule,fun A B C good => ⟨fun h => ⟨h _,h _⟩,
    fun ⟨p,q⟩ => (rule A B C good).mpr (two A B C good p q)⟩,?_⟩
  constructor
  · rintro ⟨A,B,C,good,h,ne⟩; obtain ⟨s,p⟩ := (rule A B C good).mp h
    have e : (B-b)*(B+b-1)=0 := by linear_combination s
    have z := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
    have t : A+C=b := by linarith only [good.2.2.2,z]
    refine ⟨fun bad => ne (by linarith only [bad,z]),?_⟩
    have ep : 4*(a*c)≤b^2 := by rw [p,←t]; nlinarith only [sq_nonneg (A-C)]
    linarith only [ep]
  · rintro ⟨ne,room⟩; let d := Real.sqrt (b^2-4*a*c)
    have dd : d^2=b^2-4*a*c := Real.sq_sqrt (sub_nonneg.mpr room)
    have dp : 0≤d := Real.sqrt_nonneg _
    have small : d<b := by
      by_contra! h; have z := mul_nonneg (sub_nonneg.mpr h) (add_nonneg dp pos.2.1.le)
      nlinarith only [z,dd,mul_pos pos.1 pos.2.2]
    let A := (b-d)/2; let C := (b+d)/2
    have good : ok A (1-b) C := ⟨by dsimp only [A]; linarith only [small],
      by linarith only [unit,pos.1,pos.2.2],by dsimp only [C]; linarith only [dp,pos.2.1],
      by dsimp only [A,C]; ring⟩
    exact ⟨A,1-b,C,good,(rule _ _ _ good).mpr
      ⟨by ring,by dsimp only [A,C]; linear_combination dd/4⟩,
      fun bad => ne (by linarith only [bad])⟩

end MathlibExt.Probability
