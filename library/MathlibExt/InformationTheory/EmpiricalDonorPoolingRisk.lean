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

/-- **Resampling observed donors cannot remove the risk of their common mean.**
A panel contains $n>0$ observed values and $m$ missing ones. Conditional on the observed
panel, each missing entry of each of $b>0$ completed panels draws a donor index independently
and uniformly with replacement from the $n$ observed indices. Average the completed means. The
conditional mean is $A$, the empirical donor mean. The squared risk for a target $t$ is
$(A-t)^2+mV/(b(n+m)^2)$, with $V$ the empirical
variance using divisor $n$. Over random panels only the second term is divided by the
number of imputations; the risk of the shared donor mean remains unchanged.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (quadratic prediction error).
Proved here: the exact finite-panel pooling law for empirical-donor imputation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_donor_pooling_risk (n₀ m b₀ : ℕ) :
    let n := n₀+1; let b := b₀+1
    let A := fun y : Fin n → ℝ => (∑ i,y i)/n
    let V := fun y : Fin n → ℝ => (∑ i,(y i-A y)^2)/n
    let E : (Fin n → ℝ) → ℕ → (ℝ → ℝ) → ℝ := fun y j => Nat.rec (fun g : ℝ → ℝ => g 0)
      (fun _ prev g => (∑ i,prev (fun x => g (x+(y i-A y)/(b*(n+m:ℝ)))))/n) j
    (∀ y t,E y (b*m) (fun x => A y+x)=A y ∧ E y (b*m) (fun x => (A y+x-t)^2)=
      (A y-t)^2+m*V y/(b*(n+m:ℝ)^2)) ∧ ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
      (y : Ω → Fin n → ℝ) (t : ℝ),(∑ w,p w*E (y w) (b*m) (fun x => (A (y w)+x-t)^2))=
      (∑ w,p w*(A (y w)-t)^2)+m/(b*(n+m:ℝ)^2)*(∑ w,p w*V (y w)) := by
  intro n b A V E
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  have bp : 0<(b:ℝ) := by dsimp [b]; positivity
  let M : ℝ := b*(n+m:ℝ); have mp : 0<M := by dsimp only [M]; positivity
  have moments (y : Fin n → ℝ) (j : ℕ) (a : ℝ) :
      E y j (fun x => x+a)=a ∧ E y j (fun x => (x+a)^2)=a^2+j*(V y/M^2) := by
    let z := fun i => (y i-A y)/M
    have sz : (∑ i,z i)=0 := by
      dsimp only [z,A]; rw [←sum_div,sum_sub_distrib]; simp; field_simp [np.ne']; simp
    have ss : (∑ i,z i^2)=(n:ℝ)*(V y/M^2) := by
      dsimp only [z,V]; simp_rw [div_pow,←sum_div]; field_simp [np.ne']
    induction j generalizing a with
    | zero => simp [E]
    | succ j ih =>
      have one i : E y j (fun x => x+z i+a)=z i+a := by simpa only [add_assoc] using (ih (z i+a)).1
      have two i : E y j (fun x => (x+z i+a)^2)=(z i+a)^2+j*(V y/M^2) := by
        simpa only [add_assoc] using (ih (z i+a)).2
      change (∑ i,E y j (fun x => x+z i+a))/n=_ ∧ (∑ i,E y j (fun x => (x+z i+a)^2))/n=_
      simp_rw [one,two,add_sq,sum_add_distrib,←sum_mul,←mul_sum,sz,ss]
      simp; field_simp [np.ne']; ring
  have risk (y : Fin n → ℝ) t : E y (b*m) (fun x => (A y+x-t)^2)=
      (A y-t)^2+m*V y/(b*(n+m:ℝ)^2) := by
    have h := (moments y (b*m) (A y-t)).2
    simp_rw [show ∀ x : ℝ,A y+x-t=x+(A y-t) by intro; ring]; rw [h]; dsimp only [M]
    push_cast; field_simp [bp.ne']
  refine ⟨fun y t => ⟨?_,risk y t⟩,?_⟩
  · simpa only [add_comm (A y)] using (moments y (b*m) (A y)).1
  · intro Ω _ p y t; simp_rw [risk,mul_add,sum_add_distrib]; rw [mul_sum]; congr 1
    exact sum_congr rfl fun i _ => by ring

end InformationTheory
