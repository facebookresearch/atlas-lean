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

private theorem coarseMagnitudes (q l r x y : ℝ) (pq : 0 < q) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (same : l * x = r * y) (quad : q * l ^ 2 - x ^ 2 = q * r ^ 2 - y ^ 2) : l=r := by
  have ordered (l r x y : ℝ) (pl : 0≤l) (lt : l<r) (s : l*x=r*y)
      (z : q*l^2-x^2=q*r^2-y^2) : False := by
    have rr := mul_self_lt_mul_self pl lt
    have gap : x^2<y^2 := by nlinarith only [z,mul_pos pq (sub_pos.mpr rr)]
    have e := congrArg (fun t : ℝ => t^2) s
    have pos : 0<r^2 := sq_pos_of_pos (pl.trans_lt lt)
    nlinarith only [e,mul_nonneg (sub_pos.mpr rr).le (sq_nonneg x),mul_pos pos (sub_pos.mpr gap)]
  rcases lt_trichotomy l r with h|h|h
  · exact (ordered _ _ _ _ pl h same quad).elim
  · exact h
  · exact (ordered _ _ _ _ pr h same.symm quad.symm).elim

/-- **Three agreement gains recover an unlabelled hierarchy of two binary groups.**
Four positive label masses sum to one. Partition the labels into two pairs; neither pair
names nor label names are observed. For each batch of two, three or four independent draws,
record the gain in the probability of complete agreement when only group membership counts.
These three gains identify both group totals and both within-group unordered splits. Use the
lighter group first; if totals tie, use the group with the smaller product of label masses
first. The coordinate $s$ is the first group total, and $x,y$ are the two within-pair
products, so each group's masses are the roots with its known sum and product. In these
coordinates the proof allows any $0<s\le1/2$ and arbitrary positive products, even before
imposing the quadratic tests for a physical split. The gain at size four cannot in general
be inferred from just the first two, as witnessed by the separate count regression.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes sampling from a finite product. The
two-pair hierarchy inverse is derived here. -/
theorem binary_group_agreement_gains (s x y S X Y : ℝ)
    (ps : 0 < s ∧ s ≤ 1 / 2) (pS : 0 < S ∧ S ≤ 1 / 2)
    (px : 0 < x ∧ 0 < y) (pX : 0 < X ∧ 0 < Y)
    (tie : s = 1 / 2 → x ≤ y) (Tie : S = 1 / 2 → X ≤ Y) :
    let gain := fun s x y : ℝ => (2*(x+y),3*(s*x+(1-s)*y),
      4*(s^2*x+(1-s)^2*y)-2*(x^2+y^2))
    gain s x y=gain S X Y ↔ s=S ∧ x=X ∧ y=Y := by
  intro gain; constructor
  · intro eq; dsimp only [gain] at eq; simp only [Prod.mk.injEq] at eq
    obtain ⟨a,b,c⟩ := eq; have q : x+y=X+Y := by linarith only [a]
    have m : (1-2*s)*(y-x)=(1-2*S)*(Y-X) := by linear_combination 2*b/3-q
    have z : (x+y)*(1-2*s)^2-(y-x)^2=(x+y)*(1-2*S)^2-(Y-X)^2 := by
      linear_combination c-2*m-((1-2*S)^2+1-(x+y+X+Y))*q
    have t := coarseMagnitudes (x+y) _ _ _ _ (add_pos px.1 px.2)
      (by linarith only [ps.2]) (by linarith only [pS.2]) m z
    have ss : s=S := by linarith only [t]
    subst S
    have e : y-x=Y-X := by
      by_cases bal : s=1/2
      · have p := sub_nonneg.mpr (tie bal); have v := sub_nonneg.mpr (Tie bal)
        exact (pow_left_inj₀ p v (by decide : 2≠0)).mp (by linarith only [z])
      · exact mul_left_cancel₀ (by intro h; exact bal (by linarith only [h]) : 1-2*s≠0) m
    exact ⟨rfl,by linarith only [e,q],by linarith only [e,q]⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
