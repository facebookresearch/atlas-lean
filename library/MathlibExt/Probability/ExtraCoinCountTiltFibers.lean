/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Blind extra-coin interventions on count histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repeated trials, pp. 68–69. Vadhan uses
independent repetitions. The count-dependent recording model, exponential ambiguity and
sufficiency for every horizon are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ExtraCoinCountTiltFibers

/-- **Unnormalized count profile after adding independent coins of given odds.**
At each addition omit the common probability of a tail. The new mass at a positive count
is its old mass plus the odds times its predecessor's mass. Counts above the observation
cutoff never feed back down into the recorded cells.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repeated trials, pp. 68–69. Vadhan uses repeated
independent trials. The odds-scaled count profile for this recording experiment is defined here.
-/
def spread (x : ℝ) (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,k => p k
  | n+1,0 => spread x p n 0
  | n+1,k+1 => spread x p n (k+1)+x*spread x p n k

/-- **Two retained count histograms identify exactly a coupled exponential tilt.**
Fix a finite count cutoff, positive latent masses and positive count-specific reporting
weights in both models. Before and after adding a coin of unknown positive odds, observe
histograms only up to a positive scale. Matching both shapes forces a geometric tilt of
the latent masses by the odds ratio and its inverse tilt of the reporting weights. Those
same tilts preserve the shapes at every number of added coins; no normalization above
the cutoff or knowledge of the total number retained is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repeated trials, pp. 68–69. Vadhan studies
independent sampling and repeated trials. The count-specific reporting fibers and their
persistence with more trials are proved here. -/
theorem classify (N : ℕ) (x y : ℝ) (px : 0 < x) (py : 0 < y) (p q e f : ℕ → ℝ)
    (pos : ∀ k, k ≤ N → 0 < p k ∧ 0 < q k ∧ 0 < e k ∧ 0 < f k) :
    let fit := fun n ↦ ∃ c : ℝ,0 < c ∧ ∀ k,k ≤ N → f k*spread y q n k=c*(e k*spread x p n k)
    let T := y/x
    let tilt := ∃ u v : ℝ,0 < u ∧ 0 < v ∧ ∀ k,k ≤ N →
      q k=u*T^k*p k ∧ f k=v*e k/T^k
    (fit 0 ∧ fit 1 ↔ tilt) ∧ (tilt ↔ ∀ n,fit n) := by
  intro fit T tilt
  have pt : 0 < T := div_pos py px; have tx : T*x=y := div_mul_cancel₀ _ px.ne'
  have forward (a : fit 0) (b : fit 1) : tilt := by
    obtain ⟨c,pc,raw⟩ := a; obtain ⟨d,pd,add⟩ := b
    have base k (hk : k ≤ N) : f k*q k=c*(e k*p k) := raw k hk
    have same : d=c := by
      apply mul_right_cancel₀ (mul_ne_zero (pos 0 (by omega)).2.2.1.ne' (pos 0 (by omega)).1.ne')
      exact (add 0 (by omega)).symm.trans (raw 0 (by omega))
    subst d; let u := q 0/p 0
    have pu : 0 < u := div_pos (pos _ (by omega)).2.1 (pos _ (by omega)).1
    have law k (hk : k ≤ N) : q k=u*T^k*p k := by
      induction k with
      | zero => dsimp only [u]; rw [pow_zero,mul_one,div_mul_cancel₀ _ (pos 0 hk).1.ne']
      | succ k ih =>
        have h := add (k+1) hk; change f (k+1)*(q (k+1)+y*q k)=c*(e (k+1)*(p (k+1)+x*p k)) at h
        have raw' := base (k+1) hk
        have v : f (k+1)*y*q k=c*e (k+1)*x*p k := by linear_combination h-raw'
        have nz := mul_ne_zero (pos (k+1) hk).2.2.2.ne' (mul_pos px (pos k (by omega)).1).ne'
        apply mul_left_cancel₀ nz
        have old := ih (by omega); rw [pow_succ]
        linear_combination (x*p k)*raw' - (p (k+1))*v + f (k+1)*p (k+1)*y*old -
          f (k+1)*p (k+1)*u*T^k* p k*tx
    refine ⟨u,c/u,pu,div_pos pc pu,?_⟩; intro k hk; refine ⟨law k hk,?_⟩
    apply (eq_div_iff (pow_ne_zero _ pt.ne')).mpr
    have eq := base k hk; rw [law k hk] at eq
    rw [div_mul_eq_mul_div]; apply (eq_div_iff pu.ne').mpr
    apply mul_right_cancel₀ (pos k hk).1.ne'; linear_combination eq
  have all (ok : tilt) n : fit n := by
    obtain ⟨u,v,pu,pv,h⟩ := ok
    have step (n k : ℕ) (hk : k ≤ N) : spread y q n k=u*T^k*spread x p n k := by
      induction n generalizing k with
      | zero => exact (h k hk).1
      | succ n ih => cases k with
        | zero => exact ih 0 hk
        | succ k => simp only [spread,ih _ hk,ih k (by omega),pow_succ]; rw [← tx]; ring
    refine ⟨u*v,mul_pos pu pv,?_⟩; intro k hk; rw [(h k hk).2,step n k hk]
    field_simp [pow_ne_zero k pt.ne']
  exact ⟨⟨fun v ↦ forward v.1 v.2,fun h ↦ ⟨all h 0,all h 1⟩⟩,⟨all,fun h ↦ forward (h 0) (h 1)⟩⟩

end MathlibExt.Probability.ExtraCoinCountTiltFibers
