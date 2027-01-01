/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Trading false alarms for deterrence in a repeated game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PublicMonitorFrontier

/-- **Normalized continuation values with a public alarm.** In the cooperative mode a
compliant player earns $R$ and a public alarm sends play to a lower-reward mode with
probability $a$. There the player earns $P$ and returns to cooperation with probability
$r$ each round. Discounting is by $b$ and current rewards have weight $1-b$. The player
has no choice in the lower mode. A one-round deviation in cooperation adds $g$ to the
current reward and changes its alarm probability to $d$, after which compliance resumes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, uses discounted repeated play.
The two public modes with stochastic recovery are defined here. -/
def Consistent (R P b r a U V : ℝ) := U=(1 - b) * R + b * ((1 - a) * U + a * V) ∧
  V=(1 - b) * P + b * (r * U + (1 - r) * V)

/-- **Least deterrent monitoring intensity and best cooperation value.** In every cooperative
round, after the action, draw a fresh public monitor independently of the history and
action, choosing the second with probability $t$. The stated alarm and recovery
probabilities are conditional on the current mode, monitor where applicable, and action,
with no other history dependence. The monitors’ false-alarm rates are $a_0,a_1$ and
their deviation-alarm rates are $d_0,d_1$. Write $D_t=1-b+b(r+a_t)$, and let
$M_t=b(d_t-a_t)(R-P)-gD_t$. Each monitor's probabilities are in $[0,1]$; $0<b<1$,
$R>P$, and $g≥0$. If $a_1>a_0$ and $M_1>M_0$, then no mixture deters if $M_1<0$.
Otherwise precisely the intensities from $\max(0,-M_0/(M_1-M_0))$ to one deter. The least
one uniquely maximizes the cooperation value over these feasible intensities. Deterrence
here compares compliance with the specified one-round deviation, with indifference allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, introduces discounting. The
noisy-monitor feasibility frontier and continuation values are proved here. -/
theorem frontier (R P b r g a₀ a₁ d₀ d₁ : ℝ) (bb : b ∈ Set.Ioo 0 1) (rr : r ∈ Set.Icc 0 1)
    (rp : P < R) (aa : a₀ ∈ Set.Icc 0 1) (stricter : a₀ < a₁) :
    let mix := fun x y t : ℝ => x + t * (y - x); let a := mix a₀ a₁; let d := mix d₀ d₁
    let D := fun t => 1 - b + b * (r + a t); let U := fun t => R - b * a t * (R - P) / D t
    let V := fun t => P + b * r * (R - P) / D t
    let M := fun t => b * (d t - a t) * (R - P) - g * D t
    let ok := fun t => t ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - b) * (R + g) + b * ((1 - d t) * U t + d t * V t) ≤ U t
    let cut := max 0 (-(M 0) / (M 1 - M 0))
    M 0 < M 1 → (∀ t ∈ Set.Icc (0 : ℝ) 1, Consistent R P b r (a t) (U t) (V t) ∧
      ∀ x y, Consistent R P b r (a t) x y → x=U t ∧ y=V t) ∧
      (∀ t, ok t ↔ 0 ≤ M 1 ∧ t ∈ Set.Icc cut 1) ∧
      (0 ≤ M 1 → ok cut ∧ ∀ t, ok t → U t ≤ U cut ∧ (U t=U cut ↔ t=cut)) := by
  intro mix a d D U V M ok cut imp
  have inc : 0 < M 1 - M 0 := sub_pos.mpr imp
  have pos t (h : 0 ≤ t) : 0 < D t := by
    have av : 0 ≤ a t := add_nonneg aa.1 (mul_nonneg h (sub_nonneg.mpr stricter.le))
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr bb.2) (mul_nonneg bb.1.le (add_nonneg rr.1 av))
  have vals t (h : 0 ≤ t) : Consistent R P b r (a t) (U t) (V t) := by
    have nz := (pos t h).ne'
    constructor <;> dsimp only [U, V] <;> field_simp [nz] <;> dsimp [D] <;> ring
  have affine t : M t=M 0 + t * (M 1 - M 0) := by dsimp [M, D, a, d, mix]; ring
  have test t (h : 0 ≤ t) :
      ((1 - b) * (R + g) + b * ((1 - d t) * U t + d t * V t) ≤ U t) ↔ 0 ≤ M t := by
    have dh := pos t h
    have eq : (U t - ((1 - b) * (R + g) + b * ((1 - d t) * U t + d t * V t))) * D t=
        (1 - b) * M t := by
      dsimp only [U, V, M]; field_simp [dh.ne']; dsimp only [D]; ring
    constructor <;> intro z <;> by_contra! bad
    · nlinarith [mul_nonneg (sub_nonneg.mpr z) dh.le, mul_neg_of_pos_of_neg (sub_pos.mpr bb.2) bad]
    · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr bad) dh, mul_nonneg (sub_nonneg.mpr bb.2.le) z]
  have band t : ok t ↔ 0 ≤ M 1 ∧ t ∈ Set.Icc cut 1 := by
    constructor
    · rintro ⟨⟨nt, up⟩, ic⟩; have z := (test t nt).1 ic; rw [affine] at z
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr up) inc.le],
        max_le nt ((div_le_iff₀ inc).2 (by linarith)), up⟩
    · rintro ⟨_,⟨lc, up⟩⟩; obtain ⟨nt, lo⟩ := max_le_iff.mp lc
      refine ⟨⟨nt, up⟩, (test t nt).2 ?_⟩; rw [affine]; linarith [(div_le_iff₀ inc).1 lo]
  refine ⟨?_, band, ?_⟩
  · intro t ht; refine ⟨vals t ht.1, ?_⟩; rintro x y ⟨hx, hy⟩
    have ⟨hu, hv⟩ := vals t ht.1
    have delta : D t * ((x - y) - (U t - V t))=0 := by
      dsimp [D]; linear_combination hx - hy - hu + hv
    have eq := (mul_eq_zero.mp delta).resolve_left (pos t ht.1).ne'
    have z : (1 - b) * (x - U t)=0 := by linear_combination hx - hu - b * a t * eq
    have same := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr bb.2).ne')
    exact ⟨same, by linarith⟩
  · intro m; have top : cut ≤ 1 := max_le zero_le_one ((div_le_iff₀ inc).2 (by linarith))
    refine ⟨(band _).2 ⟨m, le_rfl, top⟩, ?_⟩; intro t h; have le := ((band t).1 h).2.1
    rcases le.eq_or_lt with e|lt
    · simp [e]
    · have x := pos cut (le_max_left ..); have y := pos t h.1.1
      have av : a cut < a t := by
        dsimp [a, mix]; nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr stricter)]
      have rat : a cut / D cut < a t / D t := (div_lt_div_iff₀ x y).2 (by
        dsimp [D]; nlinarith [mul_pos (sub_pos.mpr av) (add_pos_of_pos_of_nonneg (sub_pos.mpr bb.2)
          (mul_nonneg bb.1.le rr.1))])
      have vlt : U t < U cut := by
        have e := mul_lt_mul_of_pos_left rat (mul_pos bb.1 (sub_pos.mpr rp))
        dsimp only [U]; apply sub_lt_sub_left
        convert e using 1 <;> ring
      exact ⟨vlt.le, iff_of_false vlt.ne lt.ne'⟩

end MathlibExt.GameTheory.PublicMonitorFrontier
