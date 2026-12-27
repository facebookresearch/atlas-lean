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

/-- **Two next-cap bins resolve a hidden equality convention in renewal overshoots.**
Take iid strictly positive integer jumps with positive masses at one and two. The walk
stops on passing its cap. On hitting it exactly, an independent convention coin either
stops immediately or, with fixed probability $c$ in the closed unit interval, takes one
more jump. Observe the entire overshoot law at cap one. At cap two, additionally observe
the zero and one bins only. These data determine the convention probability and every
jump mass, with no finite support bound. The cap-two zero bin already determines $c$;
when $c<1$ it is the only extra bin needed to recover the jump law as well. At certain
continuation two different positive two-size jump laws can agree at cap one and in the
next zero bin. In the formulas $p_i$ is the mass at jump $i+1$. Normalization is not
needed for the algebraic implication; the two specified atoms must be strictly positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite choices. The
overshoot convention calibration and its two-bin boundary are derived here. -/
theorem equality_coin_overshoot_inverse (p q : ℕ → ℝ) (c C : ℝ)
    (pos : 0 < p 0 ∧ 0 < p 1 ∧ 0 < q 0 ∧ 0 < q 1)
    (pc : c ∈ Icc (0 : ℝ) 1) (pC : C ∈ Icc (0 : ℝ) 1) :
    let first := fun (p : ℕ → ℝ) c (n : ℕ) =>
      if n=0 then (1-c)*p 0 else p n+c*p 0*p (n-1)
    let zero := fun (p : ℕ → ℝ) c => (1-c)*(p 1+(p 0)^2)
    let one := fun (p : ℕ → ℝ) c => p 2+p 0*p 1+c*(p 1+(p 0)^2)*p 0
    let fit := (∀ n,first p c n=first q C n) ∧ zero p c=zero q C
    (c=(first p c 1+(first p c 0)^2-zero p c)/first p c 1) ∧ (fit → c=C) ∧
      (c<1 → (fit ↔ c=C ∧ p=q)) ∧ ((fit ∧ one p c=one q C) ↔ c=C ∧ p=q) := by
  intro first zero one fit
  have positive (z : ℕ → ℝ) t (p0 : 0<z 0) (p1 : 0<z 1) (pt : 0≤t) : 0<first z t 1 := by
    change 0<z 1+t*z 0*z 0
    exact add_pos_of_pos_of_nonneg p1 (mul_nonneg (mul_nonneg pt p0.le) p0.le)
  have inv (z : ℕ → ℝ) t (nz : 0<first z t 1) :
      t=(first z t 1+(first z t 0)^2-zero z t)/first z t 1 := by
    apply (eq_div_iff nz.ne').mpr; dsimp [first,zero]; ring
  have a := inv p c (positive p c pos.1 pos.2.1 pc.1)
  have b := inv q C (positive q C pos.2.2.1 pos.2.2.2 pC.1)
  have id (h : fit) : c=C := by
    have s := a; rw [h.1 1,h.1 0,h.2] at s; exact s.trans b.symm
  have baseStep (z Z : ℕ → ℝ) t (low : z 0=Z 0) (e : ∀ n,first z t n=first Z t n) : z=Z := by
    funext n; induction n with
    | zero => exact low
    | succ n ih =>
      have eq := e (n+1); change z (n+1)+t*z 0*z n=Z (n+1)+t*Z 0*Z n at eq
      rw [low,ih] at eq; exact add_right_cancel eq
  have fair (h : fit) (lt : c<1) : p=q := by
    have e := h.1 0; have eq := id h
    change (1-c)*p 0=(1-C)*q 0 at e; rw [←eq] at e
    apply baseStep p q c (mul_left_cancel₀ (sub_pos.mpr lt).ne' e)
    intro n; rw [eq]; exact eq ▸ h.1 n
  have recover (z : ℕ → ℝ) t : one z t-first z t 2-first z t 0*first z t 1=t*first z t 1*z 0 := by
    dsimp [one,first]; ring
  refine ⟨a,id,?_,?_⟩
  · intro lt; constructor
    · intro h; exact ⟨id h,fair h lt⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨fun _ => rfl,rfl⟩
  · constructor
    · rintro ⟨h,m⟩; have eq := id h; refine ⟨eq,?_⟩
      by_cases lt : c<1
      · exact fair h lt
      have unit := le_antisymm pc.2 (not_lt.mp lt); have u := recover p c; have v := recover q C
      have p0 : p 0=q 0 := by
        rw [←m,←h.1 1,←h.1 2,←h.1 0,←eq] at v
        apply mul_left_cancel₀ (mul_ne_zero (unit ▸ one_ne_zero)
          (positive p c pos.1 pos.2.1 pc.1).ne')
        linear_combination v-u
      apply baseStep p q c p0; intro n; rw [eq]; exact eq ▸ h.1 n
    · rintro ⟨rfl,rfl⟩; exact ⟨⟨fun _ => rfl,rfl⟩,rfl⟩

end MathlibExt.Probability
