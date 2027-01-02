/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two nested assay pairs leave a reflected calibration invisible on a whole line.**
A positive test has probability $l$ on a negative subject and $h$ on a positive one,
with $0\le l<h\le1$.
Use conditionally independent tests with the same two reporting levels on nested events.
For marginal positive-report rates $x<y$ the report covariance is $(x-l)(h-y)$.
Observe it for two pairs with $x<u<v<y$, so the readout intervals lie one inside the other.
Besides the actual calibration there is just one algebraic candidate: exchange the lower
and upper clearances after rescaling by $k=(y-v)/(u-x)$. It is an admissible rival exactly
when it is distinct and its levels remain physical. If distinct, this candidate continues
to fit an additional covariance precisely on one line of rate pairs, even if arbitrarily many
pairs from this line are measured. Off the line a single measurement separates the fits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.26, p. 179, poses a conditional product-channel criterion.
Proved here: the two-level calibration reflection and the line of uninformative follow-ups.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem nested_assay_pairing_orientation (x u v y : ℝ) (xu : x < u) (vy : v < y)
    (l h : ℝ) :
    let k := (y-v)/(u-x); let a := x-(h-y)/k; let b := y+k*(x-l)
    let C := fun (s t i j : ℝ) => (i-s)*(t-j)
    (∀ s t : ℝ,(C s t x y=C l h x y ∧ C s t u v=C l h u v) ↔
      (s=l ∧ t=h) ∨ (s=a ∧ t=b)) ∧
      ∀ i j : ℝ,a≠l → (C a b i j=C l h i j ↔ k*(i-x)+(j-y)=0) := by
  intro k a b C
  have kp : 0<k := div_pos (sub_pos.mpr vy) (sub_pos.mpr xu)
  have ke : k*(u-x)=y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr xu.ne')
  have ac : k*(x-a)=h-y := by dsimp only [a]; field_simp; ring
  have bc : b-y=k*(x-l) := by dsimp only [b]; ring
  have shift : b-h=k*(a-l) := by linarith only [ac,bc]
  have same : C a b x y=C l h x y := by
    dsimp only [C]; linear_combination (x-a)*bc+(x-l)*ac
  have extra i j : C a b i j-C l h i j=(a-l)*(k*(i-x)+(j-y)) := by
    dsimp only [C] at same ⊢; linear_combination same+(i-x)*shift
  refine ⟨?_,?_⟩
  · intro s t; constructor
    · rintro ⟨c₁,c₂⟩; dsimp only [C] at c₁ c₂
      have rel : t-h=k*(s-l) := by
        apply mul_right_cancel₀ (sub_pos.mpr xu).ne'
        linear_combination c₂-c₁-(s-l)*ke
      have roots : k*(s-l)*(s-a)=0 := by
        linear_combination -c₁+(x-s)*rel+(s-l)*ac
      rcases mul_eq_zero.mp roots with first|second
      · have eq := sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left kp.ne')
        exact Or.inl ⟨eq,by rw [eq,sub_self,mul_zero] at rel; linarith only [rel]⟩
      · have eq := sub_eq_zero.mp second; rw [eq] at rel
        exact Or.inr ⟨eq,by linarith only [rel,shift]⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨rfl,rfl⟩
      · refine ⟨same,sub_eq_zero.mp ?_⟩; rw [extra]; linear_combination (a-l)*ke
  · intro i j ne; rw [←sub_eq_zero,extra,mul_eq_zero]
    exact or_iff_right (sub_ne_zero.mpr ne)

end InformationTheory
