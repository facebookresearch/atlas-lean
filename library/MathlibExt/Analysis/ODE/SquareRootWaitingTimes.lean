/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Waiting times for the square-root differential equation

A solution of the scalar equation $y'=2\sqrt{|y|}$ through the origin can remain zero for
different lengths of time on its two sides. On either side the wait may last forever.
-/

public section

open Set Filter Real
open scoped Topology NNReal

namespace MathlibExt.SquareRootODE

/-- **A delayed quadratic branch with an optional departure time.**
For a finite nonnegative delay $a$, this is $\max(0,t-a)^2$ at real time $t$; an absent
departure time denotes the function identically zero.

Source: defined here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.5,
p. 251, https://www.jirka.org/ra/, exhibits nonuniqueness for the square-root equation. -/
@[expose] noncomputable def delayedSquare (d : Option ℝ≥0) (t : ℝ) : ℝ :=
  match d with
  | none => 0
  | some a => (max 0 (t - a)) ^ 2

private lemma nonneg (d : Option ℝ≥0) (t : ℝ) : 0 ≤ delayedSquare d t := by
  cases d <;> simp [delayedSquare]

private lemma zero_of_nonpos (d : Option ℝ≥0) {t : ℝ} (ht : t ≤ 0) : delayedSquare d t = 0 := by
  cases d with
  | none => rfl
  | some a =>
    change (max 0 (t - (a : ℝ))) ^ 2 = 0
    rw [max_eq_left (sub_nonpos.mpr (ht.trans a.coe_nonneg))]; norm_num

private lemma hasDeriv_delayed (d : Option ℝ≥0) (t : ℝ) :
    HasDerivAt (delayedSquare d) (2 * √(delayedSquare d t)) t := by
  cases d with
  | none =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * √0) t
    rw [Real.sqrt_zero, mul_zero]; exact hasDerivAt_const t 0
  | some a =>
    have hpoly (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) (2 * (x - a)) x := by
      simpa [Pi.pow_apply] using! (((hasDerivAt_id x).sub_const (a : ℝ)).pow 2)
    have left (x : ℝ) (hx : x ≤ a) : delayedSquare (some a) x = 0 := by
      simp [delayedSquare, max_eq_left (sub_nonpos.mpr hx)]
    have right (x : ℝ) (hx : a ≤ x) : delayedSquare (some a) x = (x - a) ^ 2 := by
      simp [delayedSquare, max_eq_right (sub_nonneg.mpr hx)]
    rcases lt_trichotomy t (a : ℝ) with ht | rfl | ht
    · rw [left t ht.le, Real.sqrt_zero, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds ht).mono fun y hy ↦ left y hy.le)
    · rw [left _ le_rfl, Real.sqrt_zero, mul_zero, ← hasDerivWithinAt_univ,
        ← Iic_union_Ici (a := (a : ℝ))]
      apply HasDerivWithinAt.union
      · exact (hasDerivAt_const (a : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem left self_mem_Iic
      · have h : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) 0 (a : ℝ) := by simpa using hpoly a
        exact h.hasDerivWithinAt.congr_of_mem right self_mem_Ici
    · rw [right t ht.le, Real.sqrt_sq (sub_nonneg.mpr ht.le)]
      exact (hpoly t).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun y hy ↦ right y hy.le)

private lemma forward {f : ℝ → ℝ} (h₀ : f 0 = 0)
    (hf : ∀ x, HasDerivAt f (2 * √|f x|) x) :
    ∃ a : Option ℝ≥0, ∀ x : ℝ, 0 ≤ x → f x = delayedSquare a x := by
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hf (fun x ↦ by positivity)
  have hnon {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := h₀ ▸ hm hx
  by_cases hp : ∃ y : ℝ, 0 < f y
  · obtain ⟨y, hy⟩ := hp
    let Z : Set ℝ := Ici 0 ∩ {t | f t = 0}
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
    have hz : IsClosed Z := isClosed_Ici.inter (isClosed_eq hc continuous_const)
    have hb : BddAbove Z := ⟨y, fun t ht ↦ le_of_not_gt fun h ↦ by
      have bad := hm h.le; rw [ht.2] at bad; exact hy.not_ge bad⟩
    let a := sSup Z
    have ha : a ∈ Z := hz.csSup_mem ⟨0, le_rfl, h₀⟩ hb
    have ha₀ : 0 ≤ a := ha.1
    have hfa : f a = 0 := ha.2
    have pos {t : ℝ} (ht : a < t) : 0 < f t := by
      refine lt_of_le_of_ne (hnon (ha₀.trans ht.le)) fun he ↦ ?_
      exact ht.not_ge (le_csSup hb (show t ∈ Z from ⟨ha₀.trans ht.le, he.symm⟩))
    refine ⟨some ⟨a, ha₀⟩, fun x hx ↦ ?_⟩
    change f x = (max 0 (x - a)) ^ 2
    rcases le_or_gt x a with hxa | hxa
    · rw [max_eq_left (sub_nonpos.mpr hxa), zero_pow (by decide : 2 ≠ 0)]
      exact le_antisymm ((hm hxa).trans_eq hfa) (hnon hx)
    · have hd {t : ℝ} (ht : a < t) : HasDerivAt (fun s ↦ √(f s)) 1 t := by
        have h := (hf t).sqrt (pos ht).ne'
        have hne : 2 * √(f t) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (pos ht)).ne'
        rwa [abs_of_pos (pos ht), div_self hne] at h
      obtain ⟨_, _, eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ √(f t)) (fun _ ↦ 1) hxa
        (Real.continuous_sqrt.comp hc).continuousOn (fun t ht ↦ hd ht.1)
      have hs : √(f x) = x - a := by
        simp only [hfa, Real.sqrt_zero, sub_zero] at eq
        simpa using ((eq_div_iff (sub_ne_zero.mpr hxa.ne')).mp eq).symm
      rw [max_eq_right (sub_nonneg.mpr hxa.le), ← hs, Real.sq_sqrt (hnon hx)]
  · exact ⟨none, fun x hx ↦ le_antisymm (le_of_not_gt fun h ↦ hp ⟨x, h⟩) (hnon hx)⟩

private lemma delay_unique {a b : Option ℝ≥0}
    (h : ∀ t : ℝ, 0 ≤ t → delayedSquare a t = delayedSquare b t) : a = b := by
  have positive (d : ℝ≥0) {t : ℝ} (ht : (d : ℝ) < t) : 0 < delayedSquare (some d) t := by
    rw [delayedSquare, max_eq_right (sub_nonneg.mpr ht.le)]; exact sq_pos_of_pos (sub_pos.mpr ht)
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim ((positive b (lt_add_one (b : ℝ))).ne'
        (h (b + 1) (by positivity)).symm)
  | some a =>
    cases b with
    | none => exact False.elim ((positive a (lt_add_one (a : ℝ))).ne' (h (a + 1) (by positivity)))
    | some b =>
      apply congrArg some; apply NNReal.eq
      rcases lt_trichotomy (a : ℝ) (b : ℝ) with hab | he | hba
      · exact False.elim ((positive a hab).ne' (by simpa [delayedSquare] using h b b.2))
      · exact he
      · exact False.elim ((positive b hba).ne' (by simpa [delayedSquare] using (h a a.2).symm))

/-- **Each pair of optional waiting times gives a global square-root solution through zero.**
Choose a nonnegative delay on each side of zero, allowing either departure time to be absent.
Subtract the left delayed square at $-t$ from the right one at $t$. The resulting real function
vanishes at zero and has derivative $2\sqrt{|f(t)|}$ at every real time $t$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.5, p. 251,
https://www.jirka.org/ra/, gives the stationary solution and the solution with no waiting
on either side; the two-parameter family is derived here. -/
theorem delays_solve_sqrt_ode (l r : Option ℝ≥0) :
    let f := fun t ↦ delayedSquare r t - delayedSquare l (-t)
    f 0 = 0 ∧ ∀ t, HasDerivAt f (2 * √|f t|) t := by
  refine ⟨by simp [zero_of_nonpos _ le_rfl], fun t ↦ ?_⟩
  have h := (hasDeriv_delayed r t).fun_sub
    ((hasDeriv_delayed l (-t)).comp t (hasDerivAt_id t).neg)
  rcases le_total 0 t with ht | ht
  · simpa [Function.comp_def, zero_of_nonpos l (neg_nonpos.mpr ht), abs_of_nonneg (nonneg r t)]
      using h
  · simpa [Function.comp_def, zero_of_nonpos r ht, abs_of_nonneg (nonneg l (-t))] using h

/-- **Global square-root trajectories through zero have two independent waiting times.**
A real function satisfies $f(0)=0$ and $f'=2\sqrt{|f|}$ everywhere if and only if there is a
unique pair of optional nonnegative delays, left and right, such that $f(t)$ is the right
delayed square at $t$ minus the left delayed square at $-t$. An absent delay denotes no
departure on that side.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.5, p. 251,
https://www.jirka.org/ra/, gives the zero solution and a signed quadratic solution. It does
not classify all solutions. -/
theorem sqrt_ode_iff_unique_delays (f : ℝ → ℝ) :
    (f 0 = 0 ∧ ∀ t, HasDerivAt f (2 * √|f t|) t) ↔
      ∃! p : Option ℝ≥0 × Option ℝ≥0,
        ∀ t, f t = delayedSquare p.2 t - delayedSquare p.1 (-t) := by
  constructor
  · rintro ⟨h₀, hf⟩
    obtain ⟨r, hr⟩ := forward h₀ hf
    let g (t : ℝ) := -f (-t)
    have hg (t : ℝ) : HasDerivAt g (2 * √|g t|) t := by
      simpa [g, Pi.neg_def, Function.comp_def] using!
        ((hf (-t)).comp t (hasDerivAt_id t).neg).neg
    obtain ⟨l, hl⟩ := forward (f := g) (by simp [g, h₀]) hg
    refine ⟨(l, r), fun t ↦ ?_, fun p hp ↦ ?_⟩
    · rcases le_total 0 t with ht | ht
      · simp [zero_of_nonpos l (neg_nonpos.mpr ht), hr t ht]
      · have h := hl (-t) (neg_nonneg.mpr ht)
        simp only [g, neg_neg] at h
        simp [zero_of_nonpos r ht, ← h]
    · apply Prod.ext
      · apply delay_unique; intro t ht
        have h := hp (-t)
        simp only [neg_neg, zero_of_nonpos p.2 (neg_nonpos.mpr ht), zero_sub] at h
        have e := hl t ht
        dsimp [g] at e
        rw [h, neg_neg] at e
        exact e
      · apply delay_unique; intro t ht
        have h := hp t
        rw [zero_of_nonpos p.1 (neg_nonpos.mpr ht), sub_zero] at h
        exact h.symm.trans (hr t ht)
  · rintro ⟨⟨l, r⟩, he, _⟩
    have eq : f = fun t ↦ delayedSquare r t - delayedSquare l (-t) := funext he
    rw [eq]
    exact delays_solve_sqrt_ode l r

end MathlibExt.SquareRootODE
