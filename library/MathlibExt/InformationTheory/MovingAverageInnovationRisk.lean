/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Finite-history recovery of the final innovation of a moving average.**
Observe $n$ consecutive sums of the form $e_t+ce_{t-1}$ with centered, uncorrelated
unit-variance innovations. The least squared linear estimation error for the final innovation is
$c^{2n}/\sum_{j=0}^n c^{2j}$. Coefficients are listed from newest to oldest. The squared error
is the sum of squared residual innovation coefficients. At the unit-root boundary $c=1$ the risk
is exactly $1/(n+1)$ rather than exponentially small.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 457 (linear estimation by orthogonality).
Proved here: the moving-average finite-history minimum and the newest optimal coefficient.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem moving_average_innovation_risk (c : ℝ) :
    let L : List ℝ → ℝ → ℝ := List.rec (fun z => z^2)
      (fun a _ tail z => (z-a)^2+tail (-c*a))
    let S := fun n : ℕ => ∑ j ∈ range (n+1),(c^2)^j
    let R := fun n => (c^2)^n/S n
    (∀ (n : ℕ) (z : ℝ),IsLeast {v | ∃ l : List ℝ,l.length=n ∧ L l z=v} (R n*z^2)) ∧
      (∀ (n : ℕ) (z a : ℝ) (l : List ℝ),l.length=n → L (a::l) z=R (n+1)*z^2 →
        a=z/(1+c^2*R n)) ∧ (c=1 → ∀ n : ℕ,R n=1/(n+1:ℕ)) := by
  intro L S R
  have sp n : 0<S n := by
    dsimp only [S]; refine sum_pos' (fun i _ => pow_nonneg (sq_nonneg _) _) ?_
    exact ⟨0,by simp,by norm_num⟩
  have rp n : 0≤R n := div_nonneg (pow_nonneg (sq_nonneg _) _) (sp n).le
  have den n : 0<1+c^2*R n := by linarith only [mul_nonneg (sq_nonneg c) (rp n)]
  have recur n : R (n+1)=c^2*R n/(1+c^2*R n) := by
    have sh : S (n+1)=S n+(c^2)^(n+1) := sum_range_succ ..
    dsimp only [R]; rw [sh,pow_succ]; field_simp [(sp n).ne', (den n).ne']
  have split n (z a : ℝ) : (z-a)^2+R n*(-c*a)^2-R (n+1)*z^2=
      (1+c^2*R n)*(a-z/(1+c^2*R n))^2 := by
    rw [recur]; generalize hq : c^2*R n=q at *
    have t : R n*(-c*a)^2=q*a^2 := by rw [←hq]; ring
    rw [t]; have pos : 0<1+q := hq ▸ den n
    field_simp [pos.ne']; ring
  have opt n z : IsLeast {v | ∃ l : List ℝ,l.length=n ∧ L l z=v} (R n*z^2) := by
    induction n generalizing z with
    | zero =>
      have base : R 0=1 := by simp [R,S]
      rw [base,one_mul]; refine ⟨⟨[],rfl,rfl⟩,?_⟩; rintro v ⟨l,len,rfl⟩
      have h := List.length_eq_zero_iff.mp len; subst l; exact le_rfl
    | succ n ih =>
      let a := z/(1+c^2*R n); obtain ⟨l,len,h⟩ := (ih (-c*a)).1
      refine ⟨⟨a::l,by simp [len],?_⟩,?_⟩
      · change (z-a)^2+L l (-c*a)=_; rw [h]; have id := split n z a
        change _=(1+c^2*R n)*(a-a)^2 at id; simpa using sub_eq_zero.mp (by simpa using id)
      · rintro v ⟨l,len,rfl⟩; cases l with
        | nil => simp at len
        | cons b rest =>
          have rlen := Nat.succ.inj len
          have lower := (ih (-c*b)).2 ⟨rest,rlen,rfl⟩
          change _≤(z-b)^2+L rest (-c*b)
          have nn := mul_nonneg (den n).le (sq_nonneg (b-z/(1+c^2*R n)))
          linarith only [split n z b,lower,nn]
  refine ⟨opt,?_,?_⟩
  · intro n z a l len e; have lower := (opt n (-c*a)).2 ⟨l,len,rfl⟩
    change (z-a)^2+L l (-c*a)=_ at e
    have zero : (1+c^2*R n)*(a-z/(1+c^2*R n))^2=0 := by
      linarith only [e,lower,split n z a,mul_nonneg (den n).le (sq_nonneg (a-z/(1+c^2*R n)))]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (den n).ne'))
  · rintro rfl n; simp [R,S]

end InformationTheory
