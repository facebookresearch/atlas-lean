/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Choosing priority for simultaneous discoveries -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ResearchPrizePriority

/-- **Discovery probability at the two laboratories' response intensities.**
The laboratories independently succeed, seek one common prize, and pay the same
quadratic effort cost. On joint success the first lab receives the prize with chance
$r$. For a prize-to-cost parameter $0<t<1$ take the interior response intensities
as inputs: with $g=t/(1-t^2 r(1-r))$ these are $g(1-t(1-r))$ and $g(1-tr)$.
The sponsor values any discovery, regardless of which laboratory collects the prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
deviations. The response intensities are inputs to the sponsor's priority choice here. -/
def discovery (t r : ℝ) :=
  let g := t / (1 - t ^ 2 * r * (1 - r)); let x := g * (1 - t * (1 - r)); let y := g * (1 - t * r)
  x + y - x * y

/-- **The optimal discovery prize splits ties fairly only at or below a sharp threshold.**
For $0<t<1$ compare all priorities in the closed unit interval. Up to and including
$t=2/3$ only an even tie split maximizes the probability of at least one discovery.
Above that threshold the two optimal priorities are strictly interior and lie on
opposite sides of one half. They are precisely the two roots of
$r(1-r)=((1-t)/t)^2$, so interchanging the laboratories is the only ambiguity.
This is an optimum for discovery, not for expected effort or for either firm's rent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
individual-choice context. The sponsor's threshold and maximizing priorities are derived here. -/
theorem optimal (t : ℝ) (range : t ∈ Set.Ioo 0 1) :
    let k := ((1 - t) / t) ^ 2; let low := (1 - Real.sqrt (1 - 4 * k)) / 2
    let best := fun r : ℝ => r ∈ Set.Icc 0 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, discovery t s≤discovery t r
    (t≤2 / 3 → ∀ r, best r ↔ r=1 / 2) ∧
      (2 / 3<t → 0<low ∧ low<1 / 2 ∧ ∀ r, best r ↔ r=low ∨ r=1 - low) := by
  intro k low best; have tp := range.1; have small := range.2
  let g := fun r : ℝ => t / (1 - t ^ 2 * r * (1 - r)); let v := 1 / (2 - t)
  have pos : 0<2 - t := by linarith
  have dd r (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0<1 - t ^ 2 * r * (1 - r) := by
    have h := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
    have a : r * (1 - r)≤1 / 4 := by nlinarith only [sq_nonneg (r - 1 / 2)]
    have z := mul_le_mul_of_nonneg_left a (sq_nonneg t)
    nlinarith only [z, mul_pos (sub_pos.mpr small) (show 0<1 + t by linarith)]
  have law r (hr : r ∈ Set.Icc (0 : ℝ) 1) : discovery t r=v - (2 - t) * (g r - v) ^ 2 := by
    dsimp [discovery, g, v]; field_simp [(dd r hr).ne', pos.ne']; ring
  have mid : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  constructor
  · intro cheap; have lim : g (1 / 2)≤v := by
      dsimp [g, v]; apply (div_le_div_iff₀ (dd _ mid) pos).2
      nlinarith only [mul_nonneg (show 0≤2 - 3 * t by linarith only [cheap])
        (show 0≤2 - t by linarith)]
    have unique r (hr : r ∈ Set.Icc (0 : ℝ) 1) (ne : r≠1 / 2) :
        discovery t r<discovery t (1 / 2) := by
      have strict : g r<g (1 / 2) := by
        dsimp [g]; apply (div_lt_div_iff₀ (dd _ hr) (dd _ mid)).2
        nlinarith only [mul_pos (pow_pos tp 3) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      rw [law _ hr, law _ mid]; have up := mul_pos (sub_pos.mpr strict)
        (show 0<2 * v - g r - g (1 / 2) by linarith)
      nlinarith only [mul_pos pos up]
    intro r; constructor
    · rintro ⟨mem, m⟩
      exact Classical.byContradiction (fun no => (unique r mem no).not_ge (m _ mid))
    · rintro rfl; refine ⟨mid, ?_⟩; intro s hs; by_cases e : s=1 / 2
      · exact e ▸ le_rfl
      · exact (unique s hs e).le
  · intro costly; have kp : 0<k := sq_pos_of_pos (div_pos (sub_pos.mpr small) tp)
    have up : (1 - t) / t<1 / 2 := (div_lt_iff₀ tp).2 (by linarith)
    have frac := div_pos (sub_pos.mpr small) tp
    have rad : 0<1 - 4 * k := by
      dsimp [k]; nlinarith only [mul_pos (sub_pos.mpr up)
        (add_pos (by norm_num : (0 : ℝ)<1 / 2) frac)]
    have root := Real.sq_sqrt rad.le; have rp := Real.sqrt_pos.2 rad
    have lp : 0<low := by
      dsimp [low]; nlinarith only [root, kp, sq_nonneg (Real.sqrt (1 - 4 * k) - 1)]
    have ls : low<1 / 2 := by
      dsimp [low]; linarith only [rp]
    have factor : low * (1 - low)=k := by dsimp [low]; nlinarith only [root]
    have ml : low ∈ Set.Icc (0 : ℝ) 1 := ⟨lp.le, by linarith only [ls]⟩
    have aim r (hr : r ∈ Set.Icc (0 : ℝ) 1) : g r=v ↔ r * (1 - r)=k := by
      dsimp [g, v, k]
      rw [div_eq_div_iff (dd _ hr).ne' pos.ne', div_pow,
        eq_div_iff (pow_ne_zero _ tp.ne')]
      constructor <;> intro h <;> nlinarith only [h]
    have hit := (aim _ ml).2 factor
    refine ⟨lp, ls, ?_⟩; intro r; constructor
    · rintro ⟨hr, b⟩; have hb := b low ml; rw [law _ ml, law _ hr, hit, sub_self] at hb
      have gv : g r=v := by
        by_contra ne; nlinarith only [hb, mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      have prod := (aim _ hr).1 gv
      have eq : (r - low) * (r - (1 - low))=0 := by nlinarith only [prod, factor]
      rcases mul_eq_zero.mp eq with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · intro choices; have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
        rcases choices with rfl|rfl
        · exact ml
        · exact ⟨by linarith only [ls], by linarith only [lp]⟩
      have target : g r=v := (aim _ hr).2 (by
        rcases choices with rfl|rfl <;> nlinarith only [factor])
      refine ⟨hr, ?_⟩; intro s hs; rw [law _ hs, law _ hr, target, sub_self]
      nlinarith only [mul_nonneg pos.le (sq_nonneg (g s - v))]

end MathlibExt.GameTheory.ResearchPrizePriority
