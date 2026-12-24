/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reserving a failure payment when completion dates may be mislabeled -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NoisyRetryPayroll

/-- **Contract value when a worker can try again after the first failure.** On each
opportunity an effort in the unit interval is its success probability and costs
half its square. Success ends the job. A completed job is entered against the
correct attempt with probability $s$ and against the other with probability $1-s$.
Pay $A,B$ for the two recorded dates, and $f$ only if neither attempt succeeds.
A plan chooses effort $x$ now and $y$ if the first attempt fails.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The retry, recording and wage rules are specified here. -/
def value (s A B f x y : ℝ) :=
  x * (s * A + (1 - s) * B) - x ^ 2 / 2+
    (1 - x) * (y * ((1 - s) * A + s * B) + (1 - y) * f - y ^ 2 / 2)

/-- **Noisy completion dates can make a payment for total failure indispensable.**
Fix an interior common effort $t$ on both attempts. At recording accuracy $s>1/2$
let $D=t²/[2(2s-1)]$. A contract implements the requested plan precisely when
$A-B=D$ and $B=f+t-(1-s)D$. Among nonnegative checks the least expected payroll
is $2t²-t³/2$ plus the larger of zero and $(1-s)D-t$. There is a unique cheapest
contract; it pays for total failure precisely when $s<(2+t)/(4+t)$. With a fair
random label no finite contract implements the requested efforts, even allowing
signed payments. Payroll means expected money, before subtracting effort costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the alternative
payoff comparison. The retry contract and payroll threshold are derived here. -/
theorem payroll (t : ℝ) (interior : t ∈ Set.Ioo (0 : ℝ) 1) :
    let I := Set.Icc (0 : ℝ) 1
    let fits := fun s A B f => ∀ x ∈ I,∀ y ∈ I, value s A B f x y≤value s A B f t t
    let cost := fun s A B f => value s A B f t t + (2 - t) * t ^ 2 / 2
    (∀ A B f : ℝ,¬fits (1 / 2) A B f) ∧ ∀ s ∈ Set.Ioc (1 / 2 : ℝ) 1,
      let D := t ^ 2 / (2 * (2 * s - 1)); let F := max 0 ((1 - s) * D - t)
      let b := F + t - (1 - s) * D; let M := 2 * t ^ 2 - t ^ 3 / 2 + F
      (∀ A B f, fits s A B f ↔ A - B=D ∧ B=f + t - (1 - s) * D) ∧
        (∀ A B f, 0≤A → 0≤B → 0≤f → fits s A B f → M≤cost s A B f ∧
          (cost s A B f=M ↔ A=b + D ∧ B=b ∧ f=F)) ∧
        0≤b + D ∧ 0≤b ∧ 0≤F ∧ fits s (b + D) b F ∧ cost s (b + D) b F=M ∧
        (0<F ↔ s<(2 + t) / (4 + t)) := by
  intro I fits cost; have tp := interior.1; have tu := interior.2
  have ti : t ∈ I := ⟨tp.le, tu.le⟩
  let gross := fun a x : ℝ => a * x - x ^ 2 / 2
  have best a : (∀ x ∈ I, gross a x≤gross a t) ↔ a=t := by
    constructor
    · intro ok; rcases lt_trichotomy a t with lo|eq|hi
      · let d := min t (t - a); have dp : 0<d := lt_min tp (sub_pos.mpr lo)
        have dt : d≤t := min_le_left ..; have da : d≤t - a := min_le_right ..
        have z := ok (t - d) ⟨by linarith, by linarith⟩; dsimp [gross] at z
        nlinarith only [z, mul_pos dp (show 0<2 * (t - a) - d by linarith)]
      · exact eq
      · let d := min (1 - t) (a - t); have dp : 0<d := lt_min (sub_pos.mpr tu) (sub_pos.mpr hi)
        have dt : d≤1 - t := min_le_left ..; have da : d≤a - t := min_le_right ..
        have z := ok (t + d) ⟨by linarith, by linarith⟩; dsimp [gross] at z
        nlinarith only [z, mul_pos dp (show 0<2 * (a - t) - d by linarith)]
    · intro eq x _; rw [eq]; dsimp [gross]; nlinarith only [sq_nonneg (x - t)]
  let early := fun s A B : ℝ => s * A + (1 - s) * B
  let late := fun s A B : ℝ => (1 - s) * A + s * B
  have reduce s A B f : fits s A B f ↔ late s A B=f + t ∧ early s A B=f + t + t ^ 2 / 2 := by
    let V := fun y => f + gross (late s A B - f) y
    have val x y : value s A B f x y=x * early s A B - x ^ 2 / 2 + (1 - x) * V y := by
      dsimp [value, early, late, V, gross]; ring
    constructor
    · intro ok
      have eq := (best (late s A B - f)).1 (by
        intro y hy; have h := ok t ti y hy; rw [val, val] at h
        have cmp : V y≤V t := by
          by_contra! back
          nlinarith only [h, mul_lt_mul_of_pos_left back (sub_pos.mpr tu)]
        dsimp [V] at cmp; linarith only [cmp])
      have vt : V t=f + t ^ 2 / 2 := by dsimp [V]; rw [eq]; dsimp [gross]; ring
      have eq2 := (best (early s A B - V t)).1 (by
        intro x hx; have h := ok x hx t ti; rw [val, val] at h
        dsimp [gross]; nlinarith only [h])
      exact ⟨by linarith only [eq], by linarith only [eq2, vt]⟩
    · rintro ⟨l, e⟩ x hx y hy
      have vt : V t=f + t ^ 2 / 2 := by dsimp [V, gross]; rw [l]; ring
      have cmp : V y≤V t := by dsimp [V, gross]; rw [l]; nlinarith only [sq_nonneg (y - t)]
      rw [val, val]; nlinarith only [mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr hx.2),
        sq_nonneg (x - t), congrArg (fun z => x * z) e, congrArg (fun z => t * z) e,
        congrArg (fun z => x * z) vt, congrArg (fun z => t * z) vt, vt]
  have cash s A B f (good : fits s A B f) : cost s A B f=2 * t ^ 2 - t ^ 3 / 2 + f := by
    obtain ⟨l, e⟩ := (reduce ..).1 good; dsimp [cost, value]; change
      t * early s A B - _ + (1 - t) * (t * late s A B + (1 - t) * f - _) + _=_
    rw [l, e]; ring
  constructor
  · intro A B f good; obtain ⟨l, e⟩ := (reduce ..).1 good
    dsimp [early, late] at l e; nlinarith only [l, e, sq_pos_of_pos tp]
  · intro s hs D F b M; have den : 0<2 * (2 * s - 1) := by linarith [hs.1]
    have prod : D * (2 * (2 * s - 1))=t ^ 2 := div_mul_cancel₀ _ den.ne'
    have dp : 0<D := div_pos (sq_pos_of_pos tp) den
    have contract A B f : fits s A B f ↔ A - B=D ∧ B=f + t - (1 - s) * D := by
      rw [reduce]; dsimp [early, late]; constructor
      · rintro ⟨l, e⟩; have diff : A - B=D := by
          apply mul_right_cancel₀ den.ne'; nlinarith only [l, e, prod]
        exact ⟨diff, by nlinarith only [l, congrArg (fun z => (1 - s) * z) diff]⟩
      · rintro ⟨gap, lb⟩; constructor <;> nlinarith only [lb, prod, gap,
          congrArg (fun z => s * z) gap]
    have fn : 0≤F := le_max_left ..; have big : (1 - s) * D - t≤F := le_max_right ..
    have bn : 0≤b := by dsimp [b]; linarith only [big]
    have works := (contract (b + D) b F).2 ⟨by ring, rfl⟩
    refine ⟨contract, ?_, by linarith, bn, fn, works, cash _ _ _ _ works, ?_⟩
    · intro A B f _ Bn Fn good; obtain ⟨subtract, schedule⟩ := (contract ..).1 good
      have cap : F≤f := max_le Fn (by linarith only [schedule, Bn])
      rw [cash _ _ _ _ good]; dsimp [M]; refine ⟨by linarith only [cap], ?_⟩
      constructor
      · intro eq; have wage : f=F := by linarith only [eq]
        refine ⟨?_, ?_, wage⟩ <;> dsimp [b] <;> linarith only [schedule, wage, subtract]
      · rintro ⟨_, _, rfl⟩; rfl
    · have t4 : 0<4 + t := by linarith
      change 0<max 0 ((1 - s) * D - t) ↔ _; rw [lt_max_iff]; simp only [lt_irrefl, false_or]
      rw [lt_div_iff₀ t4]; dsimp [D]; rw [← mul_div_assoc, sub_pos, lt_div_iff₀ den]
      constructor
      · intro h; by_contra! back
        nlinarith only [h, mul_le_mul_of_nonneg_left back tp.le]
      · intro h; nlinarith only [mul_lt_mul_of_pos_left h tp]

end MathlibExt.GameTheory.NoisyRetryPayroll
