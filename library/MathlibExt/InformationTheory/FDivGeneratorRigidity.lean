/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence

namespace InformationTheory

open Finset Set MathlibExt.InformationTheory.FDivergence

/-- **Identifiability of a divergence generator.** Two real generators agree as divergences
in every binary experiment with a positive reference precisely when their difference at each
nonnegative argument $t$ is a fixed multiple of $t-1$. In that case they also agree on every
finite probability alphabet with a positive reference.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1, Proposition 7.2(3),(6), pp. 117–118, for affine changes of generator
and the characterization of vanishing divergence. The binary criterion here is proved without
a convexity requirement. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fDiv_generator_rigidity {A : Type*} [Fintype A] (f g : ℝ → ℝ) :
    let B := fun (h : ℝ → ℝ) (p q : ℝ) => q*h (p/q) + (1-q)*h ((1-p)/(1-q))
    let same := ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Ioo (0:ℝ) 1, B f p q = B g p q
    (same ↔ ∃ c : ℝ, ∀ t, 0 ≤ t → f t = g t + c*(t-1)) ∧
    (same → ∀ P Q : A → ℝ, (∀ a, 0 ≤ P a) → (∀ a, 0 < Q a) →
      ∑ a, P a = 1 → ∑ a, Q a = 1 → fDiv f P Q = fDiv g P Q) := by
  dsimp only
  let d := fun x => f x-g x
  have recover (h : ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Ioo (0:ℝ) 1,
      q*f (p/q) + (1-q)*f ((1-p)/(1-q)) = q*g (p/q) + (1-q)*g ((1-p)/(1-q))) :
      ∀ t, 0 ≤ t → f t = g t + (-d 0)*(t-1) := by
    have line (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < w) (hw' : w < 1)
        (hm : w*u + (1-w)*v = 1) : w*d u + (1-w)*d v = 0 := by
      have hx := h (w*u) ⟨mul_nonneg hw.le hu, by nlinarith [mul_nonneg (sub_pos.mpr hw').le hv]⟩
        w ⟨hw,hw'⟩
      rw [show w*u/w = u by field_simp, show 1-w*u = (1-w)*v by linarith,
        show (1-w)*v/(1-w) = v by field_simp [(sub_pos.mpr hw').ne']] at hx
      dsimp [d]; linarith
    have high (t : ℝ) (ht : 1 < t) : d t = (-d 0)*(t-1) := by
      have t0 : 0 < t := by linarith
      have e := line 0 t (1-1/t) le_rfl t0.le (by have := (div_lt_one t0).mpr ht; linarith)
        (by have := one_div_pos.mpr t0; linarith) (by field_simp; ring)
      field_simp at e; linarith
    intro t ht
    suffices he : d t = (-d 0)*(t-1) by dsimp [d] at he ⊢; linarith
    rcases lt_trichotomy t 1 with hlow | rfl | hhigh
    · have pos : 0 < 2-t := by linarith
      have e := line t 2 (1/(2-t)) ht (by norm_num) (one_div_pos.mpr pos)
        ((div_lt_one pos).mpr (by linarith)) (by field_simp; ring)
      have d2 := high 2 (by norm_num); norm_num at d2
      rw [d2] at e; field_simp at e; linarith
    · have e := line 1 1 (1/2) zero_le_one zero_le_one (by norm_num) (by norm_num) (by ring)
      linarith
    · exact high _ hhigh
  refine ⟨⟨fun h => ⟨-d 0,recover h⟩, ?_⟩, ?_⟩
  · rintro ⟨c,h⟩ p hp q hq
    rw [h _ (div_nonneg hp.1 hq.1.le), h _ (div_nonneg (sub_nonneg.mpr hp.2) (sub_pos.mpr hq.2).le)]
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']; ring
  · intro h P Q hp hq hp1 hq1
    have eq (x) : Q x*f (P x/Q x) = Q x*g (P x/Q x) + (-d 0)*(P x-Q x) := by
      rw [recover h _ (div_nonneg (hp _) (hq _).le)]; field_simp [(hq x).ne']
    simp only [fDiv,eq,sum_add_distrib,← mul_sum,sum_sub_distrib,hp1,hq1,sub_self,mul_zero,add_zero]

end InformationTheory
