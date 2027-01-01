/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Blind inverse of a common random permutation tick -/

@[expose] public section
namespace LazyRoute
open Finset

/-- **One randomized tick retains mass or takes it from the site's fixed predecessor.**
The hold probability is one minus the move probability. The predecessor map is
a permutation of the named sites; it need not consist of a single cycle.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite randomized
choices. The histogram convention is local. Defined here. -/
def hist {I : Type*} (f : Equiv.Perm I) (s : ℚ) (p : I → ℚ) : Nat → I → ℚ
  | 0 => p | k+1 => fun i => (1-s)*hist f s p k i+s*hist f s p k (f i)

/-- **One changed snapshot fixes the move rate; mass itineraries classify all route aliases.**
On a finite set of sites, observe a known initial histogram through $k+1$ updates with a
common strictly positive move chance. An observed change after one update pins this chance even
when the permutation is unknown. Two routes then agree at all those clocks if
and only if their incoming labels have the same initial-mass itineraries of
length $k+1$. The whole route is unique exactly when those itineraries distinguish
all sites. Any unresolved pair yields a second route by exchanging two incoming
names. The statements also apply to rational signed histograms.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
steps. The blind rate and routing identification are local. Proved here. -/
theorem snapshots {I : Type*} [Finite I] (f : Equiv.Perm I) (s : ℚ)
    (positive : 0 < s) (p : I → ℚ) (change : ∃ i, hist f s p 1 i ≠ p i) (k : Nat) :
    let same := fun (g : Equiv.Perm I) t => ∀ n≤k+1,hist f s p n=hist g t p n
    let trace := fun i (n : Nat) => p ((f^[n]) i)
    (∀ g t,0 < t → (same g t ↔ t=s ∧ ∀ i,∀ n≤k,trace (g i) n=trace (f i) n)) ∧
      ((∀ g,same g s → g=f) ↔ ∀ x y,(∀ n≤k,trace x n=trace y n) → x=y) := by
  classical
  let := Fintype.ofFinite I
  intro same trace
  let d := fun i => hist f s p 1 i-p i
  let E := ∑ i,d i^2; let C := ∑ i,p i*d i
  have energy (g : Equiv.Perm I) t (eq : hist g t p 1=hist f s p 1) : E+2*t*C=0 := by
    have term i : d i^2+2*t*(p i*d i) = t^2*(p (g i)^2-p i^2) := by
      have e := congrFun eq i; change (1-t)*p i+t*p (g i)=_ at e; dsimp [d]; rw [←e]; ring
    have sum := sum_congr (s₁:=univ) rfl (fun i _ => term i)
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,Equiv.sum_comp g (fun i => p i^2)] at sum
    simpa [E,C] using sum
  have nz : E≠0 := by
    obtain ⟨i,m⟩ := change; exact (sum_pos' (fun j _ => sq_nonneg (d j))
      ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr m)⟩).ne'
  have Cs : C≠0 := by
    intro z; have e := energy f s rfl; rw [z,mul_zero,add_zero] at e; contradiction
  have route (g : Equiv.Perm I) : same g s ↔ ∀ i,∀ n≤k,trace (g i) n=trace (f i) n := by
    have visible j x y : (∀ n≤j,hist f s p n x=hist f s p n y) ↔ ∀ n≤j,trace x n=trace y n := by
      induction j generalizing x y with
      | zero => simp [hist,trace]
      | succ j ih =>
        constructor
        · intro eq n hn; cases n with
          | zero => exact eq 0 (by omega)
          | succ n =>
            have shifted m (hm : m≤j) : hist f s p m (f x)=hist f s p m (f y) := by
              have a := eq (m+1) (by omega); have b := eq m (by omega)
              simp only [hist,b] at a; exact mul_left_cancel₀ positive.ne' (add_left_cancel a)
            simpa only [trace,Function.iterate_succ_apply] using
              (ih (f x) (f y)).1 shifted n (by omega)
        · intro tr n hn; cases n with
          | zero => exact tr 0 (by omega)
          | succ n =>
            have pre := (ih x y).2 (fun m hm => tr m (by omega)) n (by omega)
            have sh := (ih (f x) (f y)).2 (fun m hm => tr (m+1) (by omega)) n (by omega)
            simp only [hist,pre,sh]
    constructor
    · intro h i; apply (visible k _ _).1; intro n hn
      have next := congrFun (h (n+1) (by omega)) i; have prev := h n (by omega)
      simp only [hist,←prev] at next
      exact (mul_left_cancel₀ positive.ne' (add_left_cancel next)).symm
    · intro t n hn; induction n with
      | zero => rfl
      | succ n ih =>
        funext i; have next := (visible k (g i) (f i)).2 (t i) n (by omega)
        simp only [hist,←ih (by omega),next]
  have all g t (pos : 0 < t) : same g t ↔ t=s ∧ ∀ i,∀ n≤k,trace (g i) n=trace (f i) n := by
    constructor
    · intro h; have q := energy g t (h 1 (by omega)).symm; have v := energy f s rfl
      have z : (t-s)*C=0 := by linarith
      have eq := (mul_eq_zero.mp z).resolve_right Cs
      have eq' := sub_eq_zero.mp eq; subst t; exact ⟨rfl,(route g).1 h⟩
    · rintro ⟨rfl,obs⟩; exact (route _).2 obs
  refine ⟨all,?_⟩; constructor
  · intro unique x y match'; by_contra ne
    let g := f.trans (Equiv.swap x y)
    have ok : same g s := (route g).2 (by
      intro i n hn; by_cases a : f i=x <;> by_cases b : f i=y <;> simp_all [g,Equiv.swap_apply_def])
    have e := Equiv.congr_fun (unique _ ok) (f.symm x); exact ne (by simpa [g] using e.symm)
  · intro sep g ok; ext i; exact sep _ _ ((route g).1 ok i)

end LazyRoute
