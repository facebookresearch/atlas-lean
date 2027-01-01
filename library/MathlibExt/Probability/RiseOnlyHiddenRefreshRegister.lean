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
# Rise-only probes of random coordinate refresh

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan considers one-step updates of a walk. This walk updates one bit and may fail
to log an upward change.
-/

@[expose] public section
namespace MathlibExt.Probability.RiseOnlyHiddenRefreshRegister

/-- **Two single-rise readings and two ordered rise-pair readings.**
Write $n$ for the register length and $z$ for its initial zero count. At every tick,
independently of the past, choose a uniform coordinate and replace its bit by an independent
fresh Bernoulli bit of parameter $q$. Log rises with independent coins of success probability
$g$, never reporting a false rise. The four entries are the single readings on ticks one
and two, then joint readings on ticks one and two, and on ticks one and three. The middle
tick in the last experiment runs normally.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan represents a walk by repeated transitions. The state statistic here is the
number of zeros before a uniformly chosen coordinate is refreshed. -/
noncomputable def scan (n z q g : ℝ) :=
  let c := g*q/n
  let next := fun x ↦ x+(1-q)-x/n
  (c*z,c*next z,c*z*(c*(z-1)),c*z*(c*next (z-1)))

/-- **A skipped pair separates register length from rise sensitivity at flat or drifting means.**
All eight parameters are strictly positive reals. For the register interpretation
length and zero count are integers, the count is at most the length, and bias
and sensitivity are at most one. Agreement at all
four readings is equivalent to identical parameters. With just the first
three readings, two different integer lengths can fit even with strictly
interior biases and sensitivities. The reconstruction does not divide by a
change in the mean number of zeros.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan follows walk statistics across time. Here the effect of a logged rise one
tick later identifies a hidden register size without a nonstationary starting mean. -/
theorem recover (n z q g N Z Q G : ℝ)
    (pos : 0 < n ∧ 0 < z ∧ 0 < q ∧ 0 < g ∧ 0 < N ∧ 0 < Z ∧ 0 < Q ∧ 0 < G) :
    (scan n z q g = scan N Z Q G ↔ n=N ∧ z=Z ∧ q=Q ∧ g=G) ∧
    (let x := scan 4 2 (1/2) (1/4); let y := scan 8 2 (3/4) (1/3)
     x.1=y.1 ∧ x.2.1=y.2.1 ∧ x.2.2.1=y.2.2.1 ∧ x.2.2.2≠y.2.2.2) := by
  refine ⟨⟨?_,?_⟩,by norm_num [scan]⟩
  · intro eq; rcases pos with ⟨pn,pz,pq,pg,pN,pZ,pQ,pG⟩
    let c := g*q/n; let C := G*Q/N
    have pc : 0<c := div_pos (mul_pos pg pq) pn
    have a : c*z=C*Z := congrArg Prod.fst eq
    have b : c*(z+(1-q)-z/n)=C*(Z+(1-Q)-Z/N) := congrArg (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.1) eq
    have u : c*z*(c*(z-1))=C*Z*(C*(Z-1)) := congrArg (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1) eq
    have v : c*z*(c*((z-1)+(1-q)-(z-1)/n))=C*Z*(C*((Z-1)+(1-Q)-(Z-1)/N)) := congrArg (fun w : ℝ
        × ℝ × ℝ × ℝ ↦ w.2.2.2) eq
    rw [←a] at u v; have t := mul_left_cancel₀ (mul_pos pc pz).ne' u
    have w := mul_left_cancel₀ (mul_pos pc pz).ne' v
    have gain : c=C := by linear_combination a-t
    rw [←gain] at a b w; have zz := mul_left_cancel₀ pc.ne' a; subst Z
    have b' := mul_left_cancel₀ pc.ne' b; have w' := mul_left_cancel₀ pc.ne' w
    field_simp [pn.ne',pN.ne'] at b' w'
    have nn : n=N := by linear_combination b'-w'
    subst N; have qq : q=Q := by apply mul_right_cancel₀ (mul_pos pn pn).ne'; linear_combination -b'
    subst Q; dsimp [c,C] at gain
    exact ⟨rfl,rfl,rfl,mul_right_cancel₀ pq.ne' ((div_left_inj₀ pn.ne').mp gain)⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability.RiseOnlyHiddenRefreshRegister
