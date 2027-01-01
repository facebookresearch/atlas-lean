/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Feasible bias in extremal rank records

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan samples and aggregates oracle values. This inverse compares
two separately reported extrema of independent heterogeneous draws.
-/

@[expose] public section
namespace MathlibExt.Probability.BiasedExtremeRankFeasibleScale

/-- **Fits to two possibly interchanged extreme-rank cumulative readings.** At an ordered cut
let $x,y$ be the cumulative probabilities of two independent draws. The maximum has cumulative
probability $xy$, the minimum $x+y-xy$. The two reports are swapped independently of the two
draws, with the same probability $0\le e<1/2$ at every cut. The reported midpoint $m$ is unchanged
by this swap. Let $d=(F_{\min}-F_{\max})/2$, where $F_{\min}$ and $F_{\max}$ are the reported
cumulative probabilities of the minimum and of the maximum. Then $m-xy=t d$, where $t=1/(1-2e)$.
The named cuts may omit the outer tails.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan considers sequences of sampled oracle values. This
experiment on unpaired extrema and its common recording bias are defined here. -/
def fits {I : Type*} [Preorder I] (m d : I → ℝ) (t : ℝ) (x y : I → ℝ) :=
  1≤t ∧ Monotone x ∧ Monotone y ∧ ∀ i,x i∈Set.Icc (0:ℝ) 1 ∧ y i∈Set.Icc (0:ℝ) 1 ∧
    x i+y i=2*m i ∧ m i-x i*y i=t*d i

/-- **The full set of feasible bias scales is an interval, with sorted witnesses.**
Take midpoints in $[0,1]$ that are monotone along the ordered cuts. At each cut the discriminant
fixes the unsigned half-gap. The linear comparison inequalities below use auxiliary nonnegative
lower bounds on its square root. They are necessary and sufficient simultaneously over all cuts.
This description is convex even in the presence of ties: mixing two witnesses $(t,v)$, a scale
with its lower bounds and not the raw fits $x,y$, preserves feasibility. Whenever a scale passes
the test the two monotone sorted roots supply a fit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan treats a sampler as producing a sequence of values. The
discriminant, cross-cut restrictions and interval of recording biases are derived here. -/
theorem scales {I : Type*} [Preorder I] (m d : I → ℝ) (box : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1)
    (up : Monotone m) :
    let D := fun t i ↦ (m i)^2-m i+t*d i
    let good := fun t : ℝ ↦ 1≤t ∧ ∃ v : I → ℝ,(∀ i,0≤v i ∧ (v i)^2≤D t i ∧
        D t i≤(m i)^2 ∧ D t i≤(1-m i)^2) ∧ ∀ i j,i≤j →
      let h := m j-m i
      D t i≤D t j+h^2+2*h*v j ∧ D t j≤D t i+h^2+2*h*v i
    (∀ t,(∃ x y,fits m d t x y) ↔ good t) ∧
      (∀ t,good t → fits m d t (fun i ↦ m i-Real.sqrt (D t i)) (fun i ↦ m i+Real.sqrt (D t i))) ∧
      ∀ l r α : ℝ,good l → good r → α∈Set.Icc (0:ℝ) 1 → good ((1-α)*l+α*r) := by
  intro D good
  have build t (g : good t) : fits m d t (fun i ↦ m i-Real.sqrt (D t i))
      (fun i ↦ m i+Real.sqrt (D t i)) := by
    obtain ⟨pt,v,ok,cmp⟩ := g
    let z := fun i ↦ Real.sqrt (D t i)
    have sq i : (z i)^2=D t i := Real.sq_sqrt ((sq_nonneg _).trans (ok i).2.1)
    have pz i : 0≤z i := Real.sqrt_nonneg _
    have vz i : v i≤z i := by nlinarith only [(ok i).2.1,sq i,pz i,sq_nonneg (v i+z i)]
    have near i j (h : i≤j) : z i≤z j+(m j-m i) ∧ z j≤z i+(m j-m i) := by
      have ph := sub_nonneg.mpr (up h); obtain ⟨a,b⟩ := cmp i j h
      have bound (a b m : ℝ) (pb : 0≤b) (pm : 0≤m) (e : a^2≤b^2+m^2+2*m*b) : a≤b+m := by
        by_contra! n
        nlinarith only [e,mul_pos (sub_pos.mpr n) (by linarith only [n,pb,pm] : 0<a+(b+m))]
      constructor
      · apply bound _ _ _ (pz j) ph
        nlinarith only [a,sq i,sq j,mul_nonneg ph (sub_nonneg.mpr (vz j))]
      · apply bound _ _ _ (pz i) ph
        nlinarith only [b,sq i,sq j,mul_nonneg ph (sub_nonneg.mpr (vz i))]
    refine ⟨pt,fun i j h ↦ by linarith only [(near i j h).2],
      fun i j h ↦ by linarith only [(near i j h).1],?_⟩
    intro i; have low : z i≤m i := by nlinarith only [sq i,(ok i).2.2.1,(box i).1,pz i]
    have hi : z i≤1-m i := by nlinarith only [sq i,(ok i).2.2.2,(box i).2,pz i]
    change _∈_ ∧ _∈_ ∧ _ ∧ m i-(m i-z i)*(m i+z i)=t*d i
    refine ⟨⟨by linarith only [low],by linarith only [(box i).2,pz i]⟩,
      ⟨by linarith only [(box i).1,pz i],by linarith only [hi]⟩,by ring,?_⟩
    have e := sq i; dsimp only [D] at e; linear_combination e
  refine ⟨?_,build,?_⟩
  · intro t; constructor
    · rintro ⟨x,y,pt,mx,my,xy⟩; let v := fun i ↦ max (x i) (y i)-m i
      have bounds i : 0≤v i ∧ v i≤m i ∧ v i≤1-m i ∧ (v i)^2=D t i ∧ min (x i) (y i)=m i-v i := by
        obtain ⟨hx,hy,sum,prod⟩ := xy i; dsimp only [D,v]
        rcases le_total (x i) (y i) with h|h <;>
          simp only [max_eq_right h,max_eq_left h,min_eq_right h,min_eq_left h] <;>
          refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [sum,prod,hx.1,hx.2,hy.1,hy.2]
      refine ⟨pt,v,fun i ↦ ⟨(bounds i).1,(bounds i).2.2.2.1.le,?_,?_⟩,?_⟩
      · rw [←(bounds i).2.2.2.1]; exact pow_le_pow_left₀ (bounds i).1 (bounds i).2.1 2
      · rw [←(bounds i).2.2.2.1]; exact pow_le_pow_left₀ (bounds i).1 (bounds i).2.2.1 2
      · intro i j h; have a := max_le_max (mx h) (my h); have b := min_le_min (mx h) (my h)
        rw [(bounds i).2.2.2.2,(bounds j).2.2.2.2] at b
        have eq k : max (x k) (y k)=v k+m k := by dsimp only [v]; ring
        rw [eq,eq] at a; rw [←(bounds i).2.2.2.1,←(bounds j).2.2.2.1]; dsimp only
        constructor
        · nlinarith only [pow_le_pow_left₀ (bounds i).1
            (by linarith only [a] : v i≤v j+(m j-m i)) 2]
        · nlinarith only [pow_le_pow_left₀ (bounds j).1
            (by linarith only [b] : v j≤v i+(m j-m i)) 2]
    · intro h; exact ⟨_,_,build t h⟩
  · rintro l r α ⟨pl,v,hv,cv⟩ ⟨pr,w,hw,cw⟩ ⟨na,ha⟩
    let mix := fun x y : ℝ ↦ (1-α)*x+α*y
    have le {a b c d : ℝ} (h : a≤b) (k : c≤d) : mix a c≤mix b d :=
      add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha)) (mul_le_mul_of_nonneg_left k na)
    have e i : D ((1-α)*l+α*r) i=mix (D l i) (D r i) := by dsimp [D,mix]; ring
    have same a : mix a a=a := by dsimp only [mix]; ring
    refine ⟨by simpa only [same] using le pl pr,fun i ↦ mix (v i) (w i),?_,?_⟩
    · intro i; rw [e]
      refine ⟨by simpa only [same] using le (hv i).1 (hw i).1,?_,
        by simpa only [same] using le (hv i).2.2.1 (hw i).2.2.1,
        by simpa only [same] using le (hv i).2.2.2 (hw i).2.2.2⟩
      apply le_trans _ (le (hv i).2.1 (hw i).2.1); dsimp only [mix]
      nlinarith only [mul_nonneg (mul_nonneg na (sub_nonneg.mpr ha)) (sq_nonneg (v i-w i))]
    · intro i j h; dsimp only; rw [e,e]; constructor
      · have a := le (cv i j h).1 (cw i j h).1; dsimp only [mix] at a ⊢; linarith only [a]
      · have b := le (cv i j h).2 (cw i j h).2; dsimp only [mix] at b ⊢; linarith only [b]

end MathlibExt.Probability.BiasedExtremeRankFeasibleScale
