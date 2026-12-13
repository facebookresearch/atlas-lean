/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem crossingNames (r s a b d : ℝ) (pr : 0 < r) (ps : 0 < s)
    (dd : 0 ≤ d) (ad : a < d) (bd : b < d)
    (h : (r * (a + b - d) + a * b) / (r + d) = (s * (a + b - d) + a * b) / (s + d)) : r=s := by
  have eq := (div_eq_div_iff (add_pos_of_pos_of_nonneg pr dd).ne'
    (add_pos_of_pos_of_nonneg ps dd).ne').mp h
  have z : (r-s)*((d-a)*(d-b))=0 := by linear_combination -eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (mul_ne_zero
    (sub_ne_zero.mpr ad.ne') (sub_ne_zero.mpr bd.ne')))

/-- **Crossing mask survival events calibrate repeat persistence despite unknown probe gains.**
Each named parity probe is visible if its support survives a coordinate mask. Each tested pair
also has a probe for the union of its supports; all survival probabilities are positive.
Independently of the first mask, reuse it with probability $0<r\le1$; otherwise draw a fresh
independent mask of the same law. For outputs $X,Y$ read $E[XY]/(E[X]E[Y])-1$, so positive
private multiplicative gains cancel. Use self repeats on the named probes and their unions,
and cross repeats for each tested pair. The persistence and all measured survival probabilities are
identified if one tested pair can survive separately in *both* directions. If every tested
pair is nested up to null sets, every persistence in $(0,1]$ admits the same readings in the
algebraic test, not necessarily for a mask on fixed supports. The individual and joint failure
odds are rescaled together. The index set may be arbitrary.
The algebraic test uses nonnegative failure odds $x_i=1/p_i-1$ and joint failure odds
$z_{ij}\ge\max(x_i,x_j)$; for the full pair table the nested alternatives are realized by
thresholding one uniform variable. No assertion is made about unmeasured higher intersections.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, describes parity attenuation under coordinate
noise. The persistent mask and normalized cross-read calibration are derived here. -/
theorem parity_mask_crossing_calibration {I : Type*} (x : I → ℝ) (z : I → I → ℝ)
    (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (px : ∀ i, 0 ≤ x i)
    (edges : I → I → Prop) (cap : ∀ i j, edges i j → max (x i) (x j) ≤ z i j) :
    let cross := fun r a b d : ℝ => r*((1+a)*(1+b)/(1+d)-1)
    let fits := fun s (y : I → ℝ) (v : I → I → ℝ) => s∈Ioc (0:ℝ) 1 ∧ (∀ i,0≤y i) ∧
      (∀ i,r*x i=s*y i) ∧ ∀ i j,edges i j → max (y i) (y j)≤v i j ∧ r*z i j=s*v i j ∧
        cross r (x i) (x j) (z i j)=cross s (y i) (y j) (v i j)
    ((∀ s y v,fits s y v → s=r) ↔ ∃ i j,edges i j ∧ max (x i) (x j)<z i j) ∧
      (∀ s y v,fits s y v → (s=r → y=x ∧ ∀ i j,edges i j → v i j=z i j)) ∧
      ( (∀ i j,edges i j → z i j=max (x i) (x j)) →
        ∀ s∈Ioc (0:ℝ) 1, fits s (fun i => r*x i/s) (fun i j => r*z i j/s)) := by
  intro cross fits
  have proj (s a b d : ℝ) (hs : 0<s) (hd : 0≤d) :
      cross s a b d=(s*(s*a+s*b-s*d)+(s*a)*(s*b))/(s+s*d) := by
    dsimp only [cross]; have ne : s+s*d≠0 := (add_pos_of_pos_of_nonneg hs (mul_nonneg hs.le hd)).ne'
    field_simp [ne,show 1+d≠0 by linarith]; ring
  have nested (flat : ∀ i j,edges i j → z i j=max (x i) (x j)) s (hs : s∈Ioc (0:ℝ) 1) :
      fits s (fun i => r*x i/s) (fun i j => r*z i j/s) := by
    have mult (a : ℝ) : s*(r*a/s)=r*a := mul_div_cancel₀ _ hs.1.ne'
    have order a b (h : a≤b) : r*a/s≤r*b/s := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hr.1.le) hs.1.le
    refine ⟨hs,fun i => div_nonneg (mul_nonneg hr.1.le (px i)) hs.1.le,
      fun i => (mult _).symm,?_⟩
    intro i j edge; dsimp only; rw [flat i j edge]
    have low (s a b : ℝ) (p : 0≤b) : cross s a b b=s*a := by
      dsimp only [cross]; field_simp [show 1+b≠0 by linarith]; ring
    rcases le_total (x i) (x j) with e|e
    · rw [max_eq_right e,max_eq_right (order _ _ e),low _ _ _ (px j),
        low _ _ _ (by positivity [px j,hs.1,hr.1]),mult,mult]
      exact ⟨le_rfl,rfl,rfl⟩
    · have symm (s a b d : ℝ) : cross s a b d=cross s b a d := by
        dsimp only [cross]; rw [mul_comm (1+a)]
      rw [max_eq_left e,max_eq_left (order _ _ e),symm r,symm s,low _ _ _ (px i),
        low _ _ _ (by positivity [px i,hs.1,hr.1]),mult,mult]; exact ⟨le_rfl,rfl,rfl⟩
  refine ⟨?_,?_,nested⟩
  · constructor
    · intro ident; by_contra! none
      have flat i j (e : edges i j) := le_antisymm (none i j e) (cap i j e)
      have half : r/2∈Ioc (0:ℝ) 1 := ⟨half_pos hr.1,by linarith only [hr.2,hr.1]⟩
      have z := ident _ _ _ (nested flat _ half); linarith only [z,hr.1]
    · rintro ⟨i,j,edge,gt⟩ s y v ⟨hs,py,ind,all⟩
      obtain ⟨lb,jnt,cc⟩ := all i j edge
      have pz := (px i).trans ((le_max_left ..).trans (cap i j edge))
      have pv := (py i).trans ((le_max_left ..).trans lb)
      rw [proj _ _ _ _ hr.1 pz,proj _ _ _ _ hs.1 pv,←ind,←ind,←jnt] at cc
      exact (crossingNames r s _ _ _ hr.1 hs.1 (mul_nonneg hr.1.le pz)
        (mul_lt_mul_of_pos_left ((le_max_left ..).trans_lt gt) hr.1)
        (mul_lt_mul_of_pos_left ((le_max_right ..).trans_lt gt) hr.1) cc).symm
  · rintro s y v ⟨_,_,ind,all⟩ rfl
    exact ⟨funext fun i => mul_left_cancel₀ hr.1.ne' (ind i).symm,
      fun i j e => mul_left_cancel₀ hr.1.ne' (all i j e).2.1.symm⟩

end MathlibExt.Probability
