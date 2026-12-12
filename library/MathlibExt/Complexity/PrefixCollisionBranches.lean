/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Range and branch ambiguities of collision probabilities on nested prefixes.**
Start with a single label of mass one. On adding a new label give it a conditional
share $s_j\in(0,1)$ and scale the older shares by $1-s_j$. If the old collision
probability is $a$ then the new one is $a(1-s_j)^2+s_j^2$. For a proposed positive
profile starting at one, the next reading $b$ is feasible exactly when
$a/(1+a)\le b<1$. For a profile satisfying these bounds at every step, the
larger quadratic root always fits. A distinct smaller root
also fits precisely when $a/(1+a)<b<a$. Choices at different ambiguous positions
are independent, so a feasible profile determines all shares uniquely exactly when
no such position occurs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, works with strictly positive finite laws. The
range and branch ambiguities of successive prefix-conditioned collision readings are proved
here. -/
theorem prefix_collision_branches (q : ℕ → ℝ) (q0 : q 0 = 1) (pq : ∀ j, 0 < q j) :
    let F := fun a s : ℝ => a*(1-s)^2+s^2
    let floor := fun a : ℝ => a/(1+a)
    let sep := fun a b : ℝ => sqrt ((1+a)*b-a)
    let hi := fun a b => (a+sep a b)/(1+a)
    let lo := fun a b => (a-sep a b)/(1+a)
    let H := fun j => hi (q j) (q (j+1)); let L := fun j => lo (q j) (q (j+1))
    let amb := fun j => floor (q j)<q (j+1) ∧ q (j+1)<q j
    let fit := fun s : ℕ → ℝ => (∀ j,s j∈Ioo (0:ℝ) 1) ∧
      Nat.rec (motive := fun _ => ℝ) 1 (fun j a => F a (s j))=q
    let ok := ∀ j,floor (q j)≤q (j+1) ∧ q (j+1)<1
    ((∃ s,fit s) ↔ ok) ∧ (ok → ∀ s,fit s ↔ ∀ j,s j=H j ∨ (amb j ∧ s j=L j)) ∧
      (ok → ((∃! s,fit s) ↔ ∀ j,¬amb j)) := by
  intro F floor sep hi lo H L amb fit ok
  have localFit s : fit s ↔ ∀ j,s j∈Ioo (0:ℝ) 1 ∧ F (q j) (s j)=q (j+1) := by
    constructor
    · rintro ⟨shares,e⟩ j; refine ⟨shares j,?_⟩
      have z := congrFun e (j+1); change F _ (s j)=q (j+1) at z; rw [e] at z; exact z
    · intro f; refine ⟨fun j => (f j).1,funext (fun j => ?_)⟩
      induction j with
      | zero => exact q0.symm
      | succ j ih => change F _ _=_; rw [ih]; exact (f j).2
  have lower a s (pa : 0<a) : floor a≤F a s := by
    apply (div_le_iff₀ (by linarith : 0<1+a)).mpr; dsimp only [F]
    nlinarith only [sq_nonneg ((1+a)*s-a)]
  have upper a s (pa : a≤1) (ps : s∈Ioo (0:ℝ) 1) : F a s<1 := by
    dsimp only [F]
    nlinarith only [mul_le_mul_of_nonneg_right pa (sq_nonneg (1-s)),mul_pos ps.1 (sub_pos.mpr ps.2)]
  have roots a b (pa : 0<a) (l : floor a≤b) (u : b<1) :
      (hi a b∈Ioo (0:ℝ) 1 ∧ F a (hi a b)=b) ∧
      ((floor a<b ∧ b<a) → lo a b∈Ioo (0:ℝ) 1 ∧ F a (lo a b)=b ∧ lo a b≠hi a b) ∧
      ∀ s,s∈Ioo (0:ℝ) 1 → F a s=b → s=hi a b ∨ (floor a<b ∧ b<a) ∧ s=lo a b := by
    have den : 0<1+a := by linarith
    let d := sep a b
    have dd : d^2=(1+a)*b-a := sq_sqrt (by nlinarith only [(div_le_iff₀ den).mp l])
    have pd : 0≤d := sqrt_nonneg _
    have du : d<1 := by nlinarith only [dd,pd,mul_lt_mul_of_pos_left u den]
    have plus : hi a b*(1+a)=a+d := div_mul_cancel₀ _ den.ne'
    have minus : lo a b*(1+a)=a-d := div_mul_cancel₀ _ den.ne'
    have char s : F a s=b ↔ ((1+a)*s-a)^2=d^2 := by
      have e : ((1+a)*s-a)^2-d^2=(1+a)*(F a s-b) := by dsimp only [F]; linear_combination -dd
      constructor
      · intro h; rw [h,sub_self,mul_zero] at e; linarith only [e]
      · intro h; rw [h,sub_self] at e
        exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left den.ne')
    refine ⟨⟨⟨div_pos (by linarith only [pa,pd]) den,(div_lt_one den).mpr (by linarith only [du])⟩,
      (char _).mpr (by rw [show (1+a)*hi a b-a=d by linarith only [plus]])⟩,?_,?_⟩
    · rintro ⟨g,ba⟩; have dp : 0<d := by nlinarith only [dd,pd,(div_lt_iff₀ den).mp g]
      have lt : d<a := by nlinarith only [dd,pa,pd,mul_lt_mul_of_pos_left ba den]
      refine ⟨⟨div_pos (sub_pos.mpr lt) den,(div_lt_one den).mpr (by linarith only [pd])⟩,
        (char _).mpr (by rw [show (1+a)*lo a b-a= -d by linarith only [minus]]; ring),?_⟩
      intro e; rw [e] at minus; linarith only [minus,plus,dp]
    · intro s hs eq; rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((char _).mp eq) with h|h
      · left; apply (eq_div_iff den.ne').mpr; linarith only [h]
      · by_cases zero : d=0
        · left; apply (eq_div_iff den.ne').mpr; linarith only [h,zero]
        · right; have pos := pd.lt_of_ne (Ne.symm zero)
          have lt : d<a := by nlinarith only [h,mul_pos den hs.1]
          refine ⟨⟨(div_lt_iff₀ den).mpr (by nlinarith only [dd,sq_pos_of_pos pos]),?_⟩,?_⟩
          · apply (mul_lt_mul_iff_right₀ den).mp; nlinarith only [dd,(sq_lt_sq₀ pd pa.le).mpr lt]
          · apply (eq_div_iff den.ne').mpr; linarith only [h]
  have form (h : ok) s : fit s ↔ ∀ j,s j=H j ∨ (amb j ∧ s j=L j) := by
    rw [localFit]; constructor
    · intro f j; exact (roots _ _ (pq j) (h j).1 (h j).2).2.2 _ (f j).1 (f j).2
    · intro f j; obtain ⟨a,b,_⟩ := roots _ _ (pq j) (h j).1 (h j).2
      rcases f j with e|⟨v,e⟩
      · rw [e]; exact a
      · rw [e]; exact ⟨(b v).1,(b v).2.1⟩
  refine ⟨⟨fun ⟨s,f⟩ => ?_,fun h => ⟨H,(form h H).mpr (fun _ => Or.inl rfl)⟩⟩,form,?_⟩
  · have f := (localFit s).mp f; have le j : q j≤1 := by induction j with
      | zero => exact q0.le
      | succ j ih => rw [←(f j).2]; exact (upper _ _ ih (f j).1).le
    intro j; rw [←(f j).2]; exact ⟨lower _ _ (pq j),upper _ _ (le j) (f j).1⟩
  · intro h; have high := (form h H).mpr (fun _ => Or.inl rfl); constructor
    · rintro ⟨s,_,uniq⟩ j am; let t := Function.update H j (L j)
      have alt : fit t := by
        apply (form h t).mpr; intro i; by_cases e : i=j
        · subst i; exact Or.inr ⟨am,by simp [t]⟩
        · exact Or.inl (by simp [t,e])
      have eq := congrFun ((uniq t alt).trans (uniq H high).symm) j
      exact ((roots _ _ (pq j) (h j).1 (h j).2).2.1 am).2.2 (by simpa [t] using eq)
    · intro no; refine ⟨H,high,fun s f => funext (fun j => ?_)⟩
      exact ((form h s).mp f j).resolve_right (fun e => no j e.1)

end MathlibExt.Probability
