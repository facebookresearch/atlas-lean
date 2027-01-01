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

/-- **Two unknown extreme selectors can be calibrated without ever increasing the pair size.**
For each pair of iid parent draws, independently of their values choose its minimum
with probability $(1+a)/2$ and its maximum otherwise, where $-1≤a≤1$. If $x$ is the
parent probability below a cut, the reported value is below it with probability
$x+a x(1-x)$. Use two named selectors with different
biases. If the parent attains two distinct interior cut probabilities, the two reported
profiles identify both biases and the parent. No frequency for triples or labeled
minimum-versus-maximum choices is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. Self-calibration of two different unknown maximum-versus-minimum selectors
using pairs alone is proved here. -/
theorem two_pair_selector_rates {I : Type*} (F G : I → ℝ) (hg : ∀ i, G i ∈ Set.Icc (0 : ℝ) 1)
    (a b c d : ℝ) (different : a ≠ b) (i j : I) (pi : F i ∈ Set.Ioo (0 : ℝ) 1)
    (pj : F j ∈ Set.Ioo (0 : ℝ) 1) (varies : F i ≠ F j) :
    let V := fun x : ℝ => x*(1-x); let R := fun s x => x+s*V x
    ((∀ k,R a (F k)=R c (G k) ∧ R b (F k)=R d (G k)) ↔ F=G ∧ a=c ∧ b=d) := by
  intro V R; constructor
  · intro data
    have contrast k : (a-b)*V (F k)=(c-d)*V (G k) := by
      dsimp only [R] at data; linear_combination (data k).1-(data k).2
    have vi : 0<V (F i) := mul_pos pi.1 (sub_pos.mpr pi.2)
    have cd : c-d≠0 := by
      intro eq; have z := contrast i; rw [eq,zero_mul] at z
      exact mul_ne_zero (sub_ne_zero.mpr different) vi.ne' z
    let s := (a-b)/(c-d); let t := a-c*s
    have scale k : V (G k)=s*V (F k) := by
      dsimp only [s]; field_simp [cd]; linear_combination -(contrast k)
    have move k : G k=F k+t*V (F k) := by
      have z := (data k).1; dsimp only [R,t] at z ⊢; rw [scale] at z; linear_combination -z
    have ratio k (v : V (F k)≠0) : s=1+t*(1-2*F k)-t^2*V (F k) := by
      apply mul_right_cancel₀ v; have z := scale k; rw [move] at z; dsimp only [V] at z ⊢
      linear_combination -z
    have vj : 0<V (F j) := mul_pos pj.1 (sub_pos.mpr pj.2)
    have factor : t*(F j-F i)*(2-t*(F i+F j-1))=0 := by
      have v := ratio i vi.ne'; have w := ratio j vj.ne'; dsimp only [V] at v w
      linear_combination w-v
    have z : t=0 := by
      have y := move j; dsimp only [V] at y
      have upper : t*F j≤1 := by
        apply le_of_not_gt; intro h
        have bad := mul_pos (sub_pos.mpr pj.2) (sub_pos.mpr h); nlinarith only [bad,y,(hg j).2]
      have lower : t*(F j-1)≤1 := by
        apply le_of_not_gt; intro h
        have bad := mul_pos pj.1 (sub_pos.mpr h); nlinarith only [bad,y,(hg j).1]
      have less : t*(F i+F j-1)<2 := by
        rcases le_or_gt 0 t with pos|neg
        · nlinarith only [upper,mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr pi.2.le)]
        · nlinarith only [lower,mul_nonpos_of_nonpos_of_nonneg neg.le pi.1.le]
      have cancel := (mul_eq_zero.mp factor).resolve_right (sub_pos.mpr less).ne'
      exact (mul_eq_zero.mp cancel).resolve_right
        (sub_ne_zero.mpr varies.symm)
    have eq k : G k=F k := by rw [move,z,zero_mul,add_zero]
    have u := data i; rw [eq i] at u; dsimp only [R] at u
    refine ⟨(funext eq).symm,mul_right_cancel₀ vi.ne' (by linarith only [u.1]),
      mul_right_cancel₀ vi.ne' (by linarith only [u.2])⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact fun _ => ⟨rfl,rfl⟩

end MathlibExt.Probability
