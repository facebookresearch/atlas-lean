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

/-- **Four exclusive-hit odds identify two unequal positive arrival rates and the reporting ratio.**
Run two independent Poisson streams for $n$ unit exposures and record which stream
hits when exactly one does. The reporting odds are tilted by a fixed positive factor
$e$. Writing $x,y$ for exponentiated unit rates, the odds are $e(x^n-1)/(y^n-1)$.
The first four exposure lengths determine $x,y,e$ for unequal positive rates. The first
three can fail even if the first rate is known to exceed the second.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, treats product bits with different marginal
biases. Recovery of two independent arrival rates and a relative reporting efficiency from
exclusive-hit odds is proved here. -/
theorem exclusive_hit_four_exposures (x y e X Y E : ℝ) (px : 1 < x) (py : 1 < y)
    (pX : 1 < X) (pY : 1 < Y) (pe : 0 < e) (pE : 0 < E) (ne : x ≠ y) :
    let R := fun (x y e : ℝ) (n : ℕ) => e*(x^n-1)/(y^n-1)
    ((∀ n : ℕ,1≤n → n≤4 → R x y e n=R X Y E n) ↔ x=X ∧ y=Y ∧ e=E) ∧
      (∀ n : ℕ,1≤n → n≤3 → R 4 (3/2) 1 n=R (11/2) (9/4) (5/3) n) ∧
      R 4 (3/2) 1 4≠R (11/2) (9/4) (5/3) 4 := by
  intro R
  have ratios x y e (px : 1<x) (py : 1<y) (pe : 0<e) :
      R x y e 2/R x y e 1=(x+1)/(y+1) ∧
      R x y e 3/R x y e 1=(x^2+x+1)/(y^2+y+1) ∧
      R x y e 4/R x y e 2=(x^2+1)/(y^2+1) := by
    have hx := sub_pos.mpr px; have hy := sub_pos.mpr py
    have pos {x : ℝ} (p : 1<x) {n : ℕ} (h : n≠0) : 0<x^n-1 := sub_pos.mpr (one_lt_pow₀ p h)
    have p2 := pos px (by decide : 2≠0); have q2 := pos py (by decide : 2≠0)
    have q3 := pos py (by decide : 3≠0); have q4 := pos py (by decide : 4≠0)
    dsimp only [R]; simp only [pow_one]; repeat' constructor
    all_goals field_simp [hx.ne',hy.ne',q2.ne',p2.ne',q3.ne',q4.ne',pe.ne']; ring
  refine ⟨⟨?_,?_⟩,by intro n l h; interval_cases n <;> norm_num [R],by norm_num [R]⟩
  · intro h
    obtain ⟨a,b,c⟩ := ratios x y e px py pe; obtain ⟨A,B,C⟩ := ratios X Y E pX pY pE
    rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide)] at a
    rw [h 1 (by decide) (by decide),h 3 (by decide) (by decide)] at b
    rw [h 2 (by decide) (by decide),h 4 (by decide) (by decide)] at c
    let t := (x+1)/(y+1); let u := y+1; let v := Y+1
    have posY : 0<y+1 := by linarith only [py]
    have posV : 0<Y+1 := by linarith only [pY]
    have p : x=t*u-1 := by dsimp only [t,u]; rw [div_mul_cancel₀ _ posY.ne']; ring
    have q : X=t*v-1 := by
      have z : t=(X+1)/(Y+1) := a.symm.trans A; rw [z]; dsimp only [v]; field_simp; ring
    have diff : t≠1 := by
      intro z; rw [z,one_mul] at p; apply ne; dsimp only [u] at p; linarith only [p]
    have b' := (div_eq_div_iff (by nlinarith only [py,sq_nonneg y] : y^2+y+1≠0)
      (by nlinarith only [pY,sq_nonneg Y] : Y^2+Y+1≠0)).mp (b.symm.trans B)
    have c' := (div_eq_div_iff (by positivity : y^2+1≠0) (by positivity : Y^2+1≠0)).mp
      (c.symm.trans C)
    have d : y=u-1 := by dsimp [u]; ring
    have D : Y=v-1 := by dsimp [v]; ring
    rw [p,q,d,D] at b' c'
    have z : (t-1)*(u-v)=0 := by linear_combination b'-c'/2
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr diff))
    have yy : y=Y := by rw [d,D,eq]
    have xx : x=X := by rw [p,q,eq]
    have z := h 1 (by decide) (by decide); rw [←xx,←yy] at z; dsimp only [R] at z
    simp only [pow_one] at z; have v := (div_left_inj₀ (sub_pos.mpr py).ne').mp z
    exact ⟨xx,yy,mul_right_cancel₀ (sub_pos.mpr px).ne' v⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact fun _ _ _ => rfl

end MathlibExt.Probability
