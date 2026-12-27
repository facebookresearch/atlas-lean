/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem stripPrefix (f g : ℕ → ℝ) (k : ℕ)
    (h : ∀ i ≤ k, (∑ a ∈ range (i + 1), f a) = ∑ a ∈ range (i + 1), g a) : f k = g k := by
  cases k with
  | zero => simpa using h 0 le_rfl
  | succ k =>
    have e := h (k+1) le_rfl
    rw [sum_range_succ (f:=f) (k+1),sum_range_succ (f:=g) (k+1),h k (by omega)] at e
    exact add_left_cancel e

private theorem rectPrefix (f g : ℕ → ℕ → ℝ) (n : ℕ) :
    (∀ i j,i+j<n → (∑ a ∈ range (i+1),∑ b ∈ range (j+1),f a b)=
      ∑ a ∈ range (i+1),∑ b ∈ range (j+1),g a b) ↔ ∀ i j,i+j<n → f i j=g i j := by
  constructor
  · intro h i j room; apply stripPrefix _ _ j; intro b bj; apply stripPrefix _ _ i
    intro a ai; exact h _ _ (by omega)
  · intro h i j room; apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
    exact h _ _ (by have v := mem_range.mp ha; have w := mem_range.mp hb; omega)

/-- **A repeated endpoint distinguishes interval reuse from independent bracket draws.**
A hidden integer interval lies in the $n>0$ sites numbered from zero. Conditional on the
interval, each point is uniform there. In each pair or triple reuse the interval throughout
with probability $r\in(0,1]$; otherwise redraw independently. The one-point law $p$ is
known, positive and normalized. Index intervals by the numbers $a,b$ of omitted sites at
the two ends; $w(a,b)$ denotes their mass divided by squared length. Read the pair table
and the triple contrast between repeating the left endpoint and repeating the right one
of each ordered pair. If $p$ is nonconstant the two readings identify $r$ and every valid
interval mass. Under a uniform $p$ they identify exactly the effective weights formed by
scaling $w$ by $r$ and putting the remaining independent term on the full interval.
The comparison permits signed scaled interval weights algebraically and ignores invalid
indices. The regression shows why the extra contrast matters even away from uniformity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The repeated-endpoint interval-reuse calibration is derived here. -/
theorem repeated_endpoint_bracket_reuse (n : ℕ) (hn : 0 < n) (p : ℕ → ℝ)
    (pp : ∀ i < n, 0 < p i) (mass : (∑ i ∈ range n, p i) = 1)
    (w W : ℕ → ℕ → ℝ) (r R : ℝ) (pr : r ∈ Ioc (0 : ℝ) 1) (pR : R ∈ Ioc (0 : ℝ) 1) :
    let pre := fun (w : ℕ → ℕ → ℝ) i j => ∑ a ∈ range (i+1),∑ b ∈ range (j+1),w a b
    let pair := fun w r i j => r*pre w i j+(1-r)*p i*p (n-1-j)
    let contrast := fun (r : ℝ) i j => (1-r)*p i*p j*(p i-p j)
    let eff := fun (w : ℕ → ℕ → ℝ) r a b => r*w a b+(if a=0 ∧ b=0 then (1-r)/(n:ℝ)^2 else 0)
    let flat := ∀ i<n,p i=1/(n:ℝ)
    ((∀ i j,i+j<n → pair w r i j=pair W R i j) ∧
      (∀ i<n,∀ j<n,contrast r i j=contrast R i j)) ↔
      ((r=R ∧ ∀ a b,a+b<n → w a b=W a b) ∨
        (flat ∧ ∀ a b,a+b<n → eff w r a b=eff W R a b)) := by
  classical
  intro pre pair contrast eff flat
  have corner (x : ℝ) (i j : ℕ) :
      (∑ a ∈ range (i+1),∑ b ∈ range (j+1),if a=0 ∧ b=0 then x else 0)=x := by
    rw [sum_eq_single 0]
    · simp
    · intro a _ ne; simp [ne]
    · simp
  have sumEff (z : ℕ → ℕ → ℝ) s i j : pre (eff z s) i j=s*pre z i j+(1-s)/(n:ℝ)^2 := by
    dsimp only [pre,eff]; simp only [sum_add_distrib,←mul_sum,corner]
  have atFlat (z : ℕ → ℕ → ℝ) s i j (room : i+j<n) (f : flat) :
      pair z s i j=pre (eff z s) i j := by
    rw [sumEff]; dsimp only [pair]; rw [f i (by omega),f (n-1-j) (by omega)]; ring
  have samePref (f g : ℕ → ℕ → ℝ) : (∀ i j,i+j<n → pre f i j=pre g i j) ↔
      ∀ i j,i+j<n → f i j=g i j := rectPrefix f g n
  constructor
  · rintro ⟨h,q⟩; by_cases eq : r=R
    · subst R; refine Or.inl ⟨rfl,(samePref ..).mp ?_⟩; intro i j room
      apply mul_left_cancel₀ pr.1.ne'; have e := h i j room
      dsimp only [pair] at e; linear_combination e
    · have const (i j : ℕ) (hi : i<n) (hj : j<n) : p i=p j := by
        have e := q i hi j hj; dsimp only [contrast] at e
        apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr eq) (mul_pos (pp i hi) (pp j hj)).ne')
        linear_combination -e
      have f : flat := by
        intro i hi; have a := sum_congr (s₁:=range n) rfl fun x hx => const x i (mem_range.mp hx) hi
        rw [mass,sum_const,card_range,nsmul_eq_mul] at a
        exact (eq_div_iff (by exact_mod_cast hn.ne' : (n:ℝ)≠0)).mpr (by linear_combination -a)
      exact Or.inr ⟨f,(samePref ..).mp (fun i j room => (atFlat _ _ _ _ room f).symm.trans
        ((h i j room).trans (atFlat _ _ _ _ room f)))⟩
  · rintro (⟨rfl,h⟩|⟨f,h⟩)
    · exact ⟨fun i j room => by dsimp only [pair]; rw [(samePref ..).mpr h i j room],
        fun _ _ _ _ => rfl⟩
    · refine ⟨fun i j room => ?_,?_⟩
      · rw [atFlat _ _ _ _ room f,atFlat _ _ _ _ room f,(samePref ..).mpr h i j room]
      · intro i hi j hj; dsimp only [contrast]; rw [f _ hi,f _ hj]; ring

end MathlibExt.Probability
