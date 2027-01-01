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
# Duration-blind comparisons of one-sided attempt batches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided error reduction, p. 19. Vadhan reduces one-sided error using independent attempts.
The pre-batch joint blackout, exchange-only readouts and exact equal-rate obstruction are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.BlackoutExchangeRunFibers

/-- **Miss reading when a single attempt is moved between two banks.** Conditional on
the fixed live-bank set, all live attempts are mutually independent within and across
banks with miss rates $x,y$ respectively; dead-bank attempts always miss. The weights
$u,v,w$ correspond to only the first, only the second, or both being live throughout
the batch. A term depending only on batch length can include both-bank failure as well as
a duration-dependent reporting bias. The two allocations in an exchange have equal total
length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided error reduction, p. 19. Vadhan reduces one-sided error by repeated independent
attempts. These within-duration exchanges under persistent bank blackouts are defined here. -/
def exchange (x y u v w : ℝ) (f : ℕ → ℝ) (s t : ℕ) :=
  let miss := fun i j ↦ f (i+j)+u*x^i+v*y^j+w*x^i*y^j
  miss (s+1) t-miss s (t+1)

private theorem expand (x y u v w : ℝ) (f : ℕ → ℝ) (s t : ℕ) :
    exchange x y u v w f s t = u*(x-1)*x^s+v*(1-y)*y^t+w*(x-y)*x^s*y^t := by
  dsimp only [exchange]; rw [show s+1+t=s+(t+1) by omega]; ring

/-- **Nine exchanges identify the live-bank rates and isolate the precise hidden weight.**
The rates are interior and the first-only and both-live weights in both fits are
positive. Probe the nine adjacent exchanges indexed by $s,t=0,1,2$. Equal readings
force equality of the two labeled rates and the two single-live weights. When the
rates differ, the double-live weights must agree too. When the rates coincide they
are completely invisible, even if every allocation length is used. The two fits
may have entirely different reporting floors at each length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided error reduction, p. 19. Vadhan uses independent repetitions of a one-sided trial.
The two-bank identifiability threshold with equal-duration reporting floors is derived here. -/
theorem classify (x y u v w X Y U V W : ℝ) (f F : ℕ → ℝ)
    (rates : x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1)
    (other : X ∈ Set.Ioo (0 : ℝ) 1 ∧ Y ∈ Set.Ioo (0 : ℝ) 1)
    (weights : 0 < u ∧ 0 < w ∧ 0 < U ∧ 0 < W) :
    (∀ s≤2,∀ t≤2,exchange x y u v w f s t=exchange X Y U V W F s t) ↔
      x=X ∧ y=Y ∧ u=U ∧ v=V ∧ (x=y ∨ w=W) := by
  let a := u*(x-1); let b := v*(1-y); let c := w*(x-y)
  let A := U*(X-1); let B := V*(1-Y); let C := W*(X-Y)
  let E := fun (a b c x y : ℝ) (s t : ℕ) ↦ a*x^s+b*y^t+c*x^s*y^t
  have mixed (a b c x y : ℝ) s t : E a b c x y (s+1) (t+1)-E a b c x y (s+1) t-
      E a b c x y s (t+1)+E a b c x y s t=c*(x-1)*(y-1)*x^s*y^t := by dsimp [E]; ring
  simp only [expand]; constructor
  · intro obs
    have data s (hs : s≤2) t (ht : t≤2) : E a b c x y s t=E A B C X Y s t := obs s hs t ht
    have eq s (hs : s≤1) t (ht : t≤1) : c*(x-1)*(y-1)*x^s*y^t=C*(X-1)*(Y-1)*X^s*Y^t := by
      rw [←mixed a b,←mixed A B]; simp only [data s (by omega) t (by omega),
        data (s+1) (by omega) t (by omega),data s (by omega) (t+1) (by omega),
        data (s+1) (by omega) (t+1) (by omega)]
    have amp := eq 0 (by decide) 0 (by decide); simp only [pow_zero,mul_one] at amp
    have nx := sub_ne_zero.mpr rates.1.2.ne; have ny := sub_ne_zero.mpr rates.2.2.ne
    have nX := sub_ne_zero.mpr other.1.2.ne; have nY := sub_ne_zero.mpr other.2.2.ne
    have slopes : x=X ∧ y=Y := by
      by_cases z : x=y
      · have cz : c=0 := by dsimp only [c]; rw [z,sub_self,mul_zero]
        have zero : C=0 := by
          rw [cz,zero_mul,zero_mul] at amp
          exact (mul_eq_zero.mp ((mul_eq_zero.mp amp.symm).resolve_right nY)).resolve_right nX
        have eqXY := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left weights.2.2.2.ne')
        have p := data 0 (by decide) 0 (by decide); have q := data 1 (by decide) 0 (by decide)
        have r := data 2 (by decide) 0 (by decide); dsimp only [E] at p q r
        rw [cz,zero] at p q r; simp only [zero_mul,add_zero,pow_zero,pow_one,mul_one] at p q r
        have step : a*(x-1)=A*(X-1) := by linear_combination q-p
        have nxt : a*(x-1)*x=A*(X-1)*X := by linear_combination r-q
        rw [←step] at nxt
        have ex := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero weights.1.ne' nx) nx) nxt
        exact ⟨ex,z.symm.trans (ex.trans eqXY)⟩
      · have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero weights.2.1.ne' (sub_ne_zero.mpr z)) nx) ny
        have h := eq 1 (by decide) 0 (by decide); have k := eq 0 (by decide) 1 (by decide)
        simp only [pow_zero,pow_one,mul_one,←amp] at h k
        exact ⟨mul_left_cancel₀ nz h,mul_left_cancel₀ nz k⟩
    obtain ⟨rfl,rfl⟩ := slopes
    have cc := mul_right_cancel₀ nx (mul_right_cancel₀ ny amp)
    have p := data 0 (by decide) 0 (by decide); have q := data 1 (by decide) 0 (by decide)
    have r := data 0 (by decide) 1 (by decide); dsimp only [E] at p q r
    rw [cc] at p q r; simp only [pow_zero,pow_one,mul_one] at p q r
    have aa : a=A := by apply mul_right_cancel₀ nx; linear_combination q-p
    have bb : b=B := by apply mul_right_cancel₀ ny; linear_combination r-p
    exact ⟨rfl,rfl,mul_right_cancel₀ nx aa,mul_right_cancel₀ (sub_ne_zero.mpr rates.2.2.ne') bb,
      or_iff_not_imp_left.mpr (fun ne ↦ mul_right_cancel₀ (sub_ne_zero.mpr ne) cc)⟩
  · rintro ⟨rfl,rfl,rfl,rfl,h⟩ s _ t _; rcases h with rfl|rfl <;> ring

end MathlibExt.Probability.BlackoutExchangeRunFibers
