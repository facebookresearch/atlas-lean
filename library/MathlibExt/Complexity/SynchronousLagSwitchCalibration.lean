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
open Set

/-- **Heterogeneity calibrates a common unknown observation lag from unduplicated channels.**
Independent symmetric sign chains have interior positive one-step retentions. A
single hidden coin selects lag one or two for the whole observation. Mean return
signs and products on *distinct* channels recover all retentions and the lag mixture
as soon as two retentions differ and there is a third channel. With equal retentions
even a continuum of channels gives no extra pair information: two distinct interior
lag probabilities can produce identical one- and two-channel readings. For two
homogeneous fits with the same single reading the exceptional curve is explicit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies conditional product sampling across
coordinates. The unlabelled common-lag calibration is proved here. -/
theorem synchronous_lag_switch_calibration {I : Type*} (x : I → ℝ)
    (box : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (p : ℝ) (pp : p ∈ Ioo (0 : ℝ) 1)
    (l h : I) (order : x l < x h) (third : ∀ i j : I, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j) :
    let M := fun p z : ℝ => p*z+(1-p)*z^2
    let B := fun p z w : ℝ => p*z*w+(1-p)*z^2*w^2
    (∀ P∈Ioo (0:ℝ) 1,∀ y : I → ℝ,(∀ i,y i∈Ioo (0:ℝ) 1) →
      ((∀ i,M P (y i)=M p (x i)) ∧ (∀ i j,i≠j → B P (y i) (y j)=B p (x i) (x j)) ↔ P=p ∧ y=x)) ∧
      (∀ u v q Q : ℝ,M q u=M Q v → (B q u u=B Q v v ↔
        u=v ∨ M q u*(1+u+v)=u^2+u*v+v^2)) ∧
      (M (35/39) (1/2)=M (7/52) (2/3) ∧ B (35/39) (1/2) (1/2)=B (7/52) (2/3) (2/3)) := by
  intro M B
  have gap q u : B q u u-(M q u)^2=(u-M q u)*(M q u-u^2) := by dsimp only [M,B]; ring
  refine ⟨?_,?_,by norm_num⟩
  rotate_left
  · intro u v q Q share; have l := gap q u; have r := gap Q v; rw [←share] at r
    have diff : B q u u-B Q v v=(u-v)*(M q u*(1+u+v)-(u^2+u*v+v^2)) := by
      linear_combination l-r
    rw [←sub_eq_zero,diff,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  intro P pP y byy; constructor
  · rintro ⟨single,pair⟩
    let d := fun u : ℝ => u*(1-u)
    have live (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) : 0<d z := mul_pos hz.1 (sub_pos.mpr hz.2)
    have cov q a b : B q a b-M q a*M q b=q*(1-q)*d a*d b := by dsimp only [B,M,d]; ring
    have factor i j (ne : i≠j) : P*(1-P)*d (y i)*d (y j)=p*(1-p)*d (x i)*d (x j) := by
      rw [←cov,←cov,pair _ _ ne,single,single]
    let g := d (y l)/d (x l)
    have same i : d (y i)=g*d (x i) := by
      by_cases eq : i=l
      · subst i; exact (div_mul_cancel₀ _ (live _ (box l)).ne').symm
      obtain ⟨k,ki,kl⟩ := third i l eq; have a := factor i k ki.symm; have b := factor l k kl.symm
      have cross : (P*(1-P)*d (y k))*(d (y i)*d (x l)-d (y l)*d (x i))=0 := by
        linear_combination d (x l)*a-d (x i)*b
      have z := (mul_eq_zero.mp cross).resolve_left
        (mul_pos (mul_pos pP.1 (sub_pos.mpr pP.2)) (live _ (byy k))).ne'
      dsimp only [g]; field_simp [(live _ (box l)).ne']; linarith only [z]
    let C := (1-P)*g-(1-p); let D := p-P*g
    have lin i : y i-x i=C*d (x i) := by
      have a := single i; dsimp only [M] at a; dsimp only [C];
      linear_combination a+(1-P)*(same i)
    have sq i : (y i)^2-(x i)^2=D*d (x i) := by
      have a := single i; dsimp only [M] at a; dsimp only [D]; linear_combination a-P*(same i)
    have mono q (pos : q∈Ioo (0:ℝ) 1) : StrictMonoOn (M q) (Ioo 0 1) := by
      intro u hu v hv uv; dsimp only [M]; exact add_lt_add (mul_lt_mul_of_pos_left uv pos.1)
        (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hu.1.le hv.1.le).mpr uv) (sub_pos.mpr pos.2))
    have ordered : y l<y h := by
      apply (mono P pP).lt_iff_lt (byy l) (byy h) |>.mp
      rw [single,single]; exact mono p pp (box l) (box h) order
    have const i : C*(y i+x i)=D := by
      apply (mul_right_cancel₀ (live _ (box i)).ne'); linear_combination sq i-(y i+x i)*(lin i)
    have zero : C=0 := (mul_eq_zero.mp (show C*((y h+x h)-(y l+x l))=0 by
      linear_combination const h-const l)).resolve_right
      (sub_ne_zero.mpr (add_lt_add ordered order).ne')
    have eq : y=x := funext fun i => sub_eq_zero.mp (by simpa [zero] using lin i)
    subst y; refine ⟨?_,rfl⟩; have s := single l; dsimp only [M] at s
    have e : (P-p)*d (x l)=0 := by dsimp only [d]; linear_combination s
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (live _ (box l)).ne')
  · rintro ⟨rfl,rfl⟩; exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩

end MathlibExt.Probability
