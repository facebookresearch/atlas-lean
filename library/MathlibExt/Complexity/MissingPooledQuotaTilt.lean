/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **A missing folded quota identifies the ticket bias even when its location is unknown.**
Six iid tickets go to two collectors with unknown interior odds $t$ of favoring the first.
The collectors draw positive integer quotas adding to six. With positive probability they
pool all tickets; otherwise both quotas must be met. The joint choice of quotas and pooling
status is independent of the tickets.
Report the smaller of the two ticket counts on completed trials, losing the completion
rate. Divide the inner bins $1,2,3$ by their binomial coefficients and by the outer bin.
Write $s=t+1/t\ge2$. In these readings unpooled completions contribute unknown nonnegative
excesses: all choices of excesses are allowed in the algebraic model. If at least one of
the three folded quotas never contributes in each candidate, the observations determine
$s$ and every excess without knowing the missing indices. They do not orient $t$.
Even against unrestricted rivals, that $s$ is the least possible: every strictly larger
imbalance fits, with all three excesses strictly positive. The regression enumerates an
actual sparse quota lottery and a rival with all three folded quotas represented that gives
the same completed-trial bins.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent product draws. The
missing-quota tilt calibration and its set of unrestricted rivals are derived here. -/
theorem missing_pooled_quota_tilt (s : ℝ) (hs : 2 ≤ s) (a : Fin 3 → ℝ)
    (pos : ∀ i, 0 ≤ a i) (vacant : ∃ i, a i = 0) :
    let clean := fun (s : ℝ) => fun i : Fin 3 => (![s^2-2,s,1] : Fin 3 → ℝ) i/(s^3-3*s)
    let fit := fun t (v : Fin 3 → ℝ) => ∀ i,clean t i+v i=clean s i+a i
    (∀ t≥2,∀ v : Fin 3 → ℝ,(∀ i,0≤v i) → (∃ i,v i=0) → (fit t v ↔ t=s ∧ v=a)) ∧
      (∀ t≥2, (∃ v : Fin 3 → ℝ,(∀ i,0≤v i) ∧ fit t v) ↔ s≤t) ∧
      (∀ t>s,∃! v : Fin 3 → ℝ,(∀ i,0<v i) ∧ fit t v) := by
  intro clean fit
  have den (x : ℝ) (hx : 2≤x) : 0<x^3-3*x := by
    have h : 0<x := by linarith only [hx]
    nlinarith only [mul_pos h (show 0<x^2-3 by nlinarith only [sq_nonneg (x-2),hx])]
  have anti (x y : ℝ) (hx : 2≤x) (xy : x<y) (i : Fin 3) : clean y i<clean x i := by
    have hy := hx.trans xy.le; have u : 0≤x-2 := sub_nonneg.mpr hx; have v := sub_pos.mpr xy
    have h : 0<x := by linarith only [hx]
    dsimp only [clean]; apply (div_lt_div_iff₀ (den y hy) (den x hx)).mpr
    let U := x-2; let V := y-x
    have ex : x=U+2 := by dsimp only [U]; ring
    have ey : y=U+2+V := by dsimp only [U,V]; ring
    have pU : 0≤U := u; have pV : 0<V := v
    have go (U V : ℝ) (u : 0≤U) (v : 0<V) :
        let a := U+2; let b := U+2+V
        (b^2-2)*(a^3-3*a)<(a^2-2)*(b^3-3*b) ∧
        b*(a^3-3*a)<a*(b^3-3*b) ∧ a^3-3*a<b^3-3*b := by
      dsimp only; refine ⟨?_,?_,?_⟩ <;> apply sub_pos.mp <;> ring_nf <;> positivity
    have result := go U V pU pV; dsimp only at result
    rw [←ey,←ex] at result
    fin_cases i
    · exact result.1
    · exact result.2.1
    · change 1*(x^3-3*x)<1*(y^3-3*y); simpa only [one_mul] using result.2.2
  have lower t v (ht : 2≤t) (pv : ∀ i,0≤v i) (h : fit t v) : s≤t := by
    by_contra! lt; obtain ⟨i,zero⟩ := vacant; have eq := h i; rw [zero,add_zero] at eq
    linarith only [anti t s ht lt i,pv i,eq]
  have unique t (v V : Fin 3 → ℝ) (h : fit t v) (H : fit t V) : v=V := by
    funext i; linarith only [h i,H i]
  let more := fun t i => clean s i+a i-clean t i
  have existsFit t : fit t (more t) := by intro i; dsimp only [more]; ring
  have live t (lt : s<t) i : 0<more t i := by
    dsimp only [more]; linarith only [anti s t hs lt i,pos i]
  refine ⟨?_,?_,?_⟩
  · intro t ht v pv miss; constructor
    · intro h; have le := lower t v ht pv h; obtain ⟨j,zero⟩ := miss
      have rev : t≤s := by
        by_contra! lt; have eq := h j; rw [zero,add_zero] at eq
        linarith only [anti s t hs lt j,pos j,eq]
      obtain rfl := le_antisymm rev le; exact ⟨rfl,unique _ _ _ h (fun _ => rfl)⟩
    · rintro ⟨rfl,rfl⟩ _; rfl
  · intro t ht; constructor
    · rintro ⟨v,pv,h⟩; exact lower _ _ ht pv h
    · intro st; rcases st.eq_or_lt with rfl|lt
      · exact ⟨a,pos,fun _ => rfl⟩
      · exact ⟨more t,fun i => (live _ lt i).le,existsFit t⟩
  · intro t lt; exact ⟨more t,⟨live _ lt,existsFit t⟩,fun v hv => unique _ _ _ hv.2 (existsFit t)⟩

end MathlibExt.Probability
