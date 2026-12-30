/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Tangency
public import MathlibExt.Dynamics.HenonWanderingDomain.Contraction
import Mathlib.Tactic.LinearCombination

/-!
# Pseudo-orbits with prescribed itinerary and tangencies

An itinerary prescribes at each time either an affine branch, by its offset, or a critical point.
For every itinerary whose sites are all bounded, there is a pseudo-orbit which follows it,
together with the slopes of the stable and unstable directions, such that the two directions
are tangent at the critical times.
The influence of a change of the itinerary decays exponentially.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- A site of an itinerary: an affine branch, given by its offset, or a critical point. -/
inductive Site
  /-- The affine branch with offset `β`. -/
  | reg (β : ℝ)
  /-- The critical point `c`. -/
  | crit (c : ℝ)

/-- The admissible sites: offsets at most `50` in absolute value, and critical points between
`51 / 10` and `64 / 10`. -/
def Site.Bounded : Site → Prop
  | .reg β => |β| ≤ 50
  | .crit c => c ∈ Set.Icc (51 / 10 : ℝ) (64 / 10)

/-- The right-hand side of the equation for the position at the site `σ`. The arguments `a`, `b`,
`c` are the values at the preceding time, at the time of `σ` and at the following time; each
consists of the position, the stable slope and the unstable slope. -/
def posMap (E E' : ℝ → ℝ) (σ : Site) (a b c : ℝ × ℝ × ℝ) : ℝ :=
  match σ with
  | .reg β => (c.1 + jac * a.1 + β - E b.1) / mult
  | .crit p => p + (c.2.1 + jac * b.2.2 - E' b.1) / 20

/-- The right-hand side of the equation for the stable slope at the site `σ`. The arguments `b`, `c`
are the values, position, stable slope and unstable slope, at the time of `σ` and at the following
time. -/
def stableMap (E' : ℝ → ℝ) (σ : Site) (b c : ℝ × ℝ × ℝ) : ℝ :=
  match σ with
  | .reg _ => jac / (mult + E' b.1 - c.2.1)
  | .crit _ => 0

/-- The right-hand side of the equation for the unstable slope at the time following the site `σ`.
The argument `a` is the value, position, stable slope and unstable slope, at the time of `σ`. -/
def unstableMap (E' : ℝ → ℝ) (σ : Site) (a : ℝ × ℝ × ℝ) : ℝ :=
  match σ with
  | .reg _ => 1 / (mult + E' a.1 - jac * a.2.2)
  | .crit _ => 0

/-- The nearest neighbour system for the position, the stable slope and the unstable slope of a
pseudo-orbit with itinerary `ι`. -/
def chainMap (E E' : ℝ → ℝ) (ι : ℤ → Site) (n : ℤ) (a b c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (posMap E E' (ι n) a b c, stableMap E' (ι n) b c, unstableMap E' (ι (n - 1)) a)

/-- The box which contains the pseudo-orbits: positions at most `10` and slopes at most `1 / 4` in
absolute value. -/
def chainBox : Set (ℝ × ℝ × ℝ) := Metric.closedBall 0 10 ×ˢ (Metric.closedBall 0 (1 / 4) ×ˢ
  Metric.closedBall 0 (1 / 4))

private theorem mem_chainBox {a : ℝ × ℝ × ℝ} :
    a ∈ chainBox ↔ |a.1| ≤ 10 ∧ |a.2.1| ≤ 1 / 4 ∧ |a.2.2| ≤ 1 / 4 := by
  simp [chainBox, Set.mem_prod]

private theorem abs_one_div_sub {X Y : ℝ} (hX : 9 ≤ X) (hY : 9 ≤ Y) :
    |1 / X - 1 / Y| ≤ |X - Y| / 81 := by
  have h1 : (0 : ℝ) < X := by linarith
  have h2 : (0 : ℝ) < Y := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), one_mul, mul_one,
    abs_sub_comm Y X]
  have h3 : 81 ≤ X * Y := by nlinarith
  gcongr

variable {E E' : ℝ → ℝ}

private theorem den_stable (hE : IsPerturbation E E') {z s : ℝ} (hs : |s| ≤ 1 / 4) :
    9 ≤ mult + E' z - s := by
  have h1 := abs_le.mp (hE.abs_deriv_le z)
  have h2 := abs_le.mp hs
  linarith [ten_le_mult, tiny_le]

private theorem den_unstable (hE : IsPerturbation E E') {z r : ℝ} (hr : |r| ≤ 1 / 4) :
    9 ≤ mult + E' z - jac * r := by
  have h1 := abs_le.mp (hE.abs_deriv_le z)
  have h2 := abs_le.mp hr
  have h3 := jac_pos
  have h4 := jac_le
  nlinarith [ten_le_mult, tiny_le]

-- The system for the pseudo-orbits is a contraction.
private theorem chainMap_contraction (hE : IsPerturbation E E') {ι : ℤ → Site}
    (hι : ∀ n, (ι n).Bounded) : IsNeighborContraction chainBox 20 (1 / 8) (chainMap E E' ι) := by
  have hj := jac_pos
  have hj' := jac_le
  have ht := tiny_pos
  have ht' := tiny_le
  have hm := ten_le_mult
  have hm0 := mult_pos
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    rw [mem_chainBox] at ha hb
    simp only [abs_le] at ha hb
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.mpr ?_) (max_le (abs_le.mpr ?_) (abs_le.mpr ?_)) <;>
      constructor <;> linarith [ha.1.1, ha.1.2, ha.2.1.1, ha.2.1.2, ha.2.2.1, ha.2.2.2, hb.1.1,
        hb.1.2, hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
  · intro n a ha b hb c hc
    rw [mem_chainBox] at ha hb hc ⊢
    refine ⟨?_, ?_, ?_⟩
    · change |posMap E E' (ι n) a b c| ≤ 10
      have h0 := hι n
      cases hn : ι n with
      | reg β =>
        rw [hn] at h0
        change |(c.1 + jac * a.1 + β - E b.1) / mult| ≤ 10
        rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
        have h2 : |jac * a.1| ≤ jac * 10 := by
          rw [abs_mul, abs_of_pos hj]
          gcongr
          exact ha.1
        have h4 := hE.bound b.1
        have h5 := abs_sub (c.1 + jac * a.1 + β) (E b.1)
        have h6 := abs_add_three c.1 (jac * a.1) β
        have h7 : |β| ≤ 50 := h0
        linarith [hc.1]
      | crit p =>
        rw [hn] at h0
        obtain ⟨h1, h2⟩ : p ∈ Set.Icc (51 / 10 : ℝ) (64 / 10) := h0
        change |p + (c.2.1 + jac * b.2.2 - E' b.1) / 20| ≤ 10
        have h3 := abs_le.mp hc.2.1
        have h4 := abs_le.mp hb.2.2
        have h5 := abs_le.mp (hE.abs_deriv_le b.1)
        have h6 : |jac * b.2.2| ≤ 1 * (1 / 4) := by
          rw [abs_mul, abs_of_pos hj]
          exact mul_le_mul (by linarith) hb.2.2 (abs_nonneg _) zero_le_one
        have h7 := abs_le.mp h6
        rw [abs_le]
        constructor <;> linarith
    · change |stableMap E' (ι n) b c| ≤ 1 / 4
      cases hn : ι n with
      | reg β =>
        have h1 := den_stable hE (z := b.1) hc.2.1
        change |jac / (mult + E' b.1 - c.2.1)| ≤ 1 / 4
        rw [abs_div, abs_of_pos hj, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
        linarith
      | crit p =>
        change |(0 : ℝ)| ≤ 1 / 4
        norm_num
    · change |unstableMap E' (ι (n - 1)) a| ≤ 1 / 4
      cases hn : ι (n - 1) with
      | reg β =>
        have h1 := den_unstable hE (z := a.1) ha.2.2
        change |1 / (mult + E' a.1 - jac * a.2.2)| ≤ 1 / 4
        rw [abs_div, abs_one, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
        linarith
      | crit p =>
        change |(0 : ℝ)| ≤ 1 / 4
        norm_num
  · intro n a ha b hb c hc a' ha' b' hb' c' hc'
    rw [mem_chainBox] at ha hb hc ha' hb' hc'
    set M := max (dist a a') (max (dist b b') (dist c c')) with hM
    have hMa : dist a a' ≤ M := le_max_left _ _
    have hMb : dist b b' ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hMc : dist c c' ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM0 : 0 ≤ M := dist_nonneg.trans hMa
    have p1 : ∀ {u u' : ℝ × ℝ × ℝ}, dist u u' ≤ M → |u.1 - u'.1| ≤ M ∧ |u.2.1 - u'.2.1| ≤ M ∧
        |u.2.2 - u'.2.2| ≤ M := by
      intro u u' h
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at h
      exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
        ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
    obtain ⟨a1, -, a3⟩ := p1 hMa
    obtain ⟨b1, -, b3⟩ := p1 hMb
    obtain ⟨c1, c2, -⟩ := p1 hMc
    have hE0 : |E b.1 - E b'.1| ≤ tiny * M := (hE.abs_sub_le _ _).trans (by gcongr)
    have hE1 : ∀ {u u' : ℝ}, |u - u'| ≤ M → |E' u - E' u'| ≤ tiny * M := fun h =>
      (hE.deriv_lipschitz _ _).trans (by gcongr)
    have hjM : ∀ {u u' : ℝ}, |u - u'| ≤ M → |jac * (u - u')| ≤ jac * M := by
      intro u u' h
      rw [abs_mul, abs_of_pos hj]
      gcongr
    have hsmall1 : jac * M ≤ 1 / 100 * M := by gcongr; linarith
    have hsmall2 : tiny * M ≤ 1 / 100 * M := by gcongr; linarith
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · change |posMap E E' (ι n) a b c - posMap E E' (ι n) a' b' c'| ≤ _
      cases ι n with
      | reg β =>
        change |(c.1 + jac * a.1 + β - E b.1) / mult - (c'.1 + jac * a'.1 + β - E b'.1) / mult| ≤ _
        rw [← sub_div, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
        have e1 : c.1 + jac * a.1 + β - E b.1 - (c'.1 + jac * a'.1 + β - E b'.1) =
            (c.1 - c'.1) + jac * (a.1 - a'.1) - (E b.1 - E b'.1) := by ring
        rw [e1]
        have h5 := abs_sub ((c.1 - c'.1) + jac * (a.1 - a'.1)) (E b.1 - E b'.1)
        have h6 := abs_add_le (c.1 - c'.1) (jac * (a.1 - a'.1))
        have h7 := hjM a1
        have h8 : 10 * M ≤ mult * M := by gcongr
        linarith
      | crit p =>
        change |p + (c.2.1 + jac * b.2.2 - E' b.1) / 20 -
          (p + (c'.2.1 + jac * b'.2.2 - E' b'.1) / 20)| ≤ _
        have e1 : p + (c.2.1 + jac * b.2.2 - E' b.1) / 20 -
            (p + (c'.2.1 + jac * b'.2.2 - E' b'.1) / 20) =
            ((c.2.1 - c'.2.1) + jac * (b.2.2 - b'.2.2) - (E' b.1 - E' b'.1)) / 20 := by ring
        rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20), div_le_iff₀ (by norm_num)]
        have h5 := abs_sub ((c.2.1 - c'.2.1) + jac * (b.2.2 - b'.2.2)) (E' b.1 - E' b'.1)
        have h6 := abs_add_le (c.2.1 - c'.2.1) (jac * (b.2.2 - b'.2.2))
        have h7 := hjM b3
        have h8 := hE1 b1
        linarith
    · change |stableMap E' (ι n) b c - stableMap E' (ι n) b' c'| ≤ _
      cases ι n with
      | reg β =>
        change |jac / (mult + E' b.1 - c.2.1) - jac / (mult + E' b'.1 - c'.2.1)| ≤ _
        have h1 := den_stable hE (z := b.1) hc.2.1
        have h2 := den_stable hE (z := b'.1) hc'.2.1
        have e1 : jac / (mult + E' b.1 - c.2.1) - jac / (mult + E' b'.1 - c'.2.1) =
            jac * (1 / (mult + E' b.1 - c.2.1) - 1 / (mult + E' b'.1 - c'.2.1)) := by ring
        rw [e1, abs_mul, abs_of_pos hj]
        have h3 := abs_one_div_sub h1 h2
        have h4 : |mult + E' b.1 - c.2.1 - (mult + E' b'.1 - c'.2.1)| ≤ 2 * M := by
          have e2 : mult + E' b.1 - c.2.1 - (mult + E' b'.1 - c'.2.1) =
            (E' b.1 - E' b'.1) - (c.2.1 - c'.2.1) := by ring
          rw [e2]
          have h5 := abs_sub (E' b.1 - E' b'.1) (c.2.1 - c'.2.1)
          have h6 := hE1 b1
          linarith
        calc jac * |1 / (mult + E' b.1 - c.2.1) - 1 / (mult + E' b'.1 - c'.2.1)|
            ≤ 1 * (2 * M / 81) := by
              gcongr
              · linarith
              · exact h3.trans (by gcongr)
          _ ≤ _ := by linarith
      | crit p =>
        change |(0 : ℝ) - 0| ≤ _
        rw [sub_self, abs_zero]
        positivity
    · change |unstableMap E' (ι (n - 1)) a - unstableMap E' (ι (n - 1)) a'| ≤ _
      cases ι (n - 1) with
      | reg β =>
        change |1 / (mult + E' a.1 - jac * a.2.2) - 1 / (mult + E' a'.1 - jac * a'.2.2)| ≤ _
        have h1 := den_unstable hE (z := a.1) ha.2.2
        have h2 := den_unstable hE (z := a'.1) ha'.2.2
        have h3 := abs_one_div_sub h1 h2
        have h4 : |mult + E' a.1 - jac * a.2.2 - (mult + E' a'.1 - jac * a'.2.2)| ≤ 2 * M := by
          have e2 : mult + E' a.1 - jac * a.2.2 - (mult + E' a'.1 - jac * a'.2.2) =
            (E' a.1 - E' a'.1) - jac * (a.2.2 - a'.2.2) := by ring
          rw [e2]
          have h5 := abs_sub (E' a.1 - E' a'.1) (jac * (a.2.2 - a'.2.2))
          have h6 := hE1 a1
          have h7 := hjM a3
          linarith
        refine h3.trans ?_
        calc _ ≤ 2 * M / 81 := by gcongr
          _ ≤ _ := by linarith
      | crit p =>
        change |(0 : ℝ) - 0| ≤ _
        rw [sub_self, abs_zero]
        positivity

/-- The pseudo-orbit with itinerary `ι`, with its stable and unstable slopes: a solution of the
system `chainMap E E' ι` in `chainBox`, chosen once and for all, or an unspecified sequence if there
is none. -/
def chainSol (E E' : ℝ → ℝ) (ι : ℤ → Site) : ℤ → ℝ × ℝ × ℝ :=
  Classical.epsilon (IsNeighborSolution chainBox (chainMap E E' ι))

private theorem chainSol_spec (hE : IsPerturbation E E') {ι : ℤ → Site} (hι : ∀ n, (ι n).Bounded) :
    IsNeighborSolution chainBox (chainMap E E' ι) (chainSol E E' ι) := by
  refine Classical.epsilon_spec ((chainMap_contraction hE hι).exists_solution ?_ ⟨0, ?_⟩
    (by norm_num) (by norm_num))
  · exact Metric.isClosed_closedBall.prod (Metric.isClosed_closedBall.prod
      Metric.isClosed_closedBall)
  · rw [mem_chainBox]
    norm_num

/-- `z` is a pseudo-orbit with itinerary `ι`, stable slopes `s` and unstable slopes `r`: it
satisfies the equation of the affine branch at the times of affine branches, its two directions are
tangent at the times of critical points, and the positions and slopes are bounded. The defect at a
critical time is not restricted. -/
structure IsChain (E E' : ℝ → ℝ) (ι : ℤ → Site) (z s r : ℤ → ℝ) : Prop where
  /-- The recurrence for the position at the time of an affine branch. -/
  pos_reg : ∀ n β, ι n = .reg β → mult * z n + E (z n) = z (n + 1) + jac * z (n - 1) + β
  /-- The tangency of the stable and the unstable direction at the time of a critical point. -/
  pos_crit : ∀ n p, ι n = .crit p → 20 * (z n - p) + E' (z n) = s (n + 1) + jac * r n
  /-- The equation for the stable slope at the time of an affine branch. -/
  stable_reg : ∀ n β, ι n = .reg β → s n * (mult + E' (z n) - s (n + 1)) = jac
  /-- The stable slope at the time of a critical point is `0`. -/
  stable_crit : ∀ n p, ι n = .crit p → s n = 0
  /-- The equation for the unstable slope at the time after an affine branch. -/
  unstable_reg : ∀ n β, ι n = .reg β → r (n + 1) * (mult + E' (z n) - jac * r n) = 1
  /-- The unstable slope at the time after a critical point is `0`. -/
  unstable_crit : ∀ n p, ι n = .crit p → r (n + 1) = 0
  /-- The positions are at most `10` in absolute value. -/
  pos_le : ∀ n, |z n| ≤ 10
  /-- The stable slopes are at most `jac` in absolute value. -/
  stable_le : ∀ n, |s n| ≤ jac
  /-- The unstable slopes are at most `1 / 4` in absolute value. -/
  unstable_le : ∀ n, |r n| ≤ 1 / 4

/-- If `E` is a perturbation with derivative `E'` and all sites of the itinerary `ι` are admissible,
`chainSol E E' ι` is a pseudo-orbit with itinerary `ι`, with its stable and unstable slopes. -/
theorem isChain_chainSol (hE : IsPerturbation E E') {ι : ℤ → Site} (hι : ∀ n, (ι n).Bounded) :
    IsChain E E' ι (fun n => (chainSol E E' ι n).1) (fun n => (chainSol E E' ι n).2.1)
      (fun n => (chainSol E E' ι n).2.2) := by
  obtain ⟨hB, heq⟩ := chainSol_spec hE hι
  generalize chainSol E E' ι = x at *
  have hB' := fun n => mem_chainBox.mp (hB n)
  have e1 : ∀ n, (x n).1 = posMap E E' (ι n) (x (n - 1)) (x n) (x (n + 1)) := fun n => by
    conv_lhs => rw [heq n]
    rfl
  have e2 : ∀ n, (x n).2.1 = stableMap E' (ι n) (x n) (x (n + 1)) := fun n => by
    conv_lhs => rw [heq n]
    rfl
  have e3 : ∀ n, (x (n + 1)).2.2 = unstableMap E' (ι n) (x n) := fun n => by
    conv_lhs => rw [heq (n + 1)]
    change unstableMap E' (ι (n + 1 - 1)) (x (n + 1 - 1)) = _
    rw [add_sub_cancel_right]
  have hm0 := mult_pos
  have hj := jac_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun n => (hB' n).1, ?_, fun n => (hB' n).2.2⟩
  · intro n β hn
    have h := e1 n
    rw [hn] at h
    change (x n).1 = ((x (n + 1)).1 + jac * (x (n - 1)).1 + β - E (x n).1) / mult at h
    rw [eq_div_iff hm0.ne'] at h
    change mult * (x n).1 + E (x n).1 = (x (n + 1)).1 + jac * (x (n - 1)).1 + β
    linarith
  · intro n p hn
    have h := e1 n
    rw [hn] at h
    change (x n).1 = p + ((x (n + 1)).2.1 + jac * (x n).2.2 - E' (x n).1) / 20 at h
    change 20 * ((x n).1 - p) + E' (x n).1 = (x (n + 1)).2.1 + jac * (x n).2.2
    linarith
  · intro n β hn
    have h := e2 n
    rw [hn] at h
    change (x n).2.1 = jac / (mult + E' (x n).1 - (x (n + 1)).2.1) at h
    have h1 := den_stable hE (z := (x n).1) (hB' (n + 1)).2.1
    rw [eq_div_iff (by linarith)] at h
    exact h
  · intro n p hn
    have h := e2 n
    rw [hn] at h
    exact h
  · intro n β hn
    have h := e3 n
    rw [hn] at h
    change (x (n + 1)).2.2 = 1 / (mult + E' (x n).1 - jac * (x n).2.2) at h
    have h1 := den_unstable hE (z := (x n).1) (hB' n).2.2
    rw [eq_div_iff (by linarith)] at h
    exact h
  · intro n p hn
    have h := e3 n
    rw [hn] at h
    exact h
  · intro n
    rw [e2 n]
    cases ι n with
    | reg β =>
      have h1 := den_stable hE (z := (x n).1) (hB' (n + 1)).2.1
      change |jac / (mult + E' (x n).1 - (x (n + 1)).2.1)| ≤ jac
      rw [abs_div, abs_of_pos hj, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    | crit p =>
      change |(0 : ℝ)| ≤ jac
      rw [abs_zero]
      exact hj.le

/-- The influence of a change of the itinerary, and of the perturbation, on the pseudo-orbit. Let
`E`, `F` be perturbations with derivatives `E'`, `F'` such that `|E - F| ≤ η` and `|E' - F'| ≤ η`
everywhere, and let all sites of the itineraries `ι`, `ι'` be admissible. If `ι` and `ι'` agree at
`n` and at `n - 1` for all `n` at distance less than `d` from `n₀`, the pseudo-orbits with their
slopes differ at the time `n₀` by at most `20 * (1 / 8) ^ d + 2 * η`. -/
theorem dist_chainSol_le (hE : IsPerturbation E E') {F F' : ℝ → ℝ} (hF : IsPerturbation F F')
    {ι ι' : ℤ → Site} (hι : ∀ n, (ι n).Bounded) (hι' : ∀ n, (ι' n).Bounded) {n₀ : ℤ} {d : ℕ}
    (h : ∀ n, |n - n₀| < d → ι n = ι' n ∧ ι (n - 1) = ι' (n - 1)) {η : ℝ}
    (h0 : ∀ z, |E z - F z| ≤ η) (h1 : ∀ z, |E' z - F' z| ≤ η) :
    dist (chainSol E E' ι n₀) (chainSol F F' ι' n₀) ≤ 20 * (1 / 8 : ℝ) ^ d + 2 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (h0 0)
  have hm0 := mult_pos
  have hm := ten_le_mult
  have hj := jac_pos
  have hj' := jac_le
  refine ((chainMap_contraction hE hι).dist_solution_le (d := d) (by norm_num) (by norm_num)
    (chainSol_spec hE hι) (chainSol_spec hF hι') hη ?_).trans ?_
  · intro n hn a ha b hb c hc
    obtain ⟨e1, e2⟩ := h n hn
    rw [mem_chainBox] at ha hb hc
    rw [chainMap, chainMap, ← e1, ← e2, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · cases ι n with
      | reg β =>
        change |(c.1 + jac * a.1 + β - E b.1) / mult - (c.1 + jac * a.1 + β - F b.1) / mult| ≤ _
        rw [← sub_div, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
        have e3 : c.1 + jac * a.1 + β - E b.1 - (c.1 + jac * a.1 + β - F b.1) =
          -(E b.1 - F b.1) := by ring
        rw [e3, abs_neg]
        have h2 := h0 b.1
        nlinarith
      | crit p =>
        change |p + (c.2.1 + jac * b.2.2 - E' b.1) / 20 -
          (p + (c.2.1 + jac * b.2.2 - F' b.1) / 20)| ≤ _
        have e3 : p + (c.2.1 + jac * b.2.2 - E' b.1) / 20 -
          (p + (c.2.1 + jac * b.2.2 - F' b.1) / 20) = -(E' b.1 - F' b.1) / 20 := by ring
        rw [e3, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 20),
          div_le_iff₀ (by norm_num)]
        have h2 := h1 b.1
        linarith
    · cases ι n with
      | reg β =>
        change |jac / (mult + E' b.1 - c.2.1) - jac / (mult + F' b.1 - c.2.1)| ≤ _
        have h2 := den_stable hE (z := b.1) hc.2.1
        have h3 := den_stable hF (z := b.1) hc.2.1
        have e3 : jac / (mult + E' b.1 - c.2.1) - jac / (mult + F' b.1 - c.2.1) =
            jac * (1 / (mult + E' b.1 - c.2.1) - 1 / (mult + F' b.1 - c.2.1)) := by ring
        rw [e3, abs_mul, abs_of_pos hj]
        have h4 := abs_one_div_sub h2 h3
        have e4 : mult + E' b.1 - c.2.1 - (mult + F' b.1 - c.2.1) = E' b.1 - F' b.1 := by ring
        rw [e4] at h4
        calc _ ≤ 1 * (η / 81) := by
              gcongr
              · linarith
              · exact h4.trans (by gcongr; exact h1 _)
          _ ≤ _ := by linarith
      | crit p =>
        change |(0 : ℝ) - 0| ≤ _
        simpa using hη
    · cases ι (n - 1) with
      | reg β =>
        change |1 / (mult + E' a.1 - jac * a.2.2) - 1 / (mult + F' a.1 - jac * a.2.2)| ≤ _
        have h2 := den_unstable hE (z := a.1) ha.2.2
        have h3 := den_unstable hF (z := a.1) ha.2.2
        have h4 := abs_one_div_sub h2 h3
        have e4 : mult + E' a.1 - jac * a.2.2 - (mult + F' a.1 - jac * a.2.2) =
          E' a.1 - F' a.1 := by ring
        rw [e4] at h4
        have h5 := h1 a.1
        linarith
      | crit p =>
        change |(0 : ℝ) - 0| ≤ _
        simpa using hη
  · have : η / (1 - 1 / 8) ≤ 2 * η := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    linarith

/-- Let `A`, `B` satisfy `IsCoeff`, let `E` be a perturbation with derivative `E'`, and let `u`, `v`
be solutions of the half line problems with coefficients `A`, `B`, perturbation `E`, the same
forcing and boundary values `x`, `y`. If `σ` is a sequence with `|σ n| ≤ 1` for all `n` which
satisfies the equations of the slopes along `u`, the change `v 1 - u 1` at the first site is equal
to `σ 1 * (y - x)` up to `tiny * (y - x) ^ 2`. -/
theorem IsHalfSolution.abs_sub_slope_le {A B : ℝ} (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    {x y : ℝ} {β u v σ : ℕ → ℝ} (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E y β v)
    (hσ : ∀ n, σ (n + 1) * (mult + E' (u (n + 1)) - A * σ (n + 2)) = B) (hσ1 : ∀ n, |σ n| ≤ 1) :
    |v 1 - u 1 - σ 1 * (y - x)| ≤ tiny * (y - x) ^ 2 := by
  have hA := hAB.A_pos
  have hB := hAB.B_pos
  have hA1 : A ≤ 1 + jac := by linarith [hAB.add_le]
  have hj := jac_le
  have ht := tiny_pos
  have hstep : ∀ n, 8 * |v (n + 1) - u (n + 1) - σ (n + 1) * (v n - u n)| ≤
      2 * |v (n + 2) - u (n + 2) - σ (n + 2) * (v (n + 1) - u (n + 1))| +
        tiny * (y - x) ^ 2 := by
    intro n
    obtain ⟨c, hc1, hc2, hc⟩ := IsHalfSolution.sub_eq hE hu hv n
    rw [sub_self, add_zero] at hc
    have h1 := abs_sub_le_of_boundary hAB hE hu hv (n + 1)
    have h2 : |c - u (n + 1)| ≤ |v (n + 1) - u (n + 1)| := by
      rcases le_total (u (n + 1)) (v (n + 1)) with h | h
      · rw [min_eq_left h] at hc1
        rw [max_eq_right h] at hc2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h] at hc1
        rw [max_eq_left h] at hc2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have h3 : |(E' c - E' (u (n + 1))) * (v (n + 1) - u (n + 1))| ≤ tiny * (y - x) ^ 2 := by
      rw [abs_mul, ← sq_abs (y - x)]
      calc _ ≤ (tiny * |c - u (n + 1)|) * |v (n + 1) - u (n + 1)| := by
            gcongr
            exact hE.deriv_lipschitz _ _
        _ ≤ (tiny * |y - x|) * |y - x| :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans h1) ht.le) h1 (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    have e1 : (mult + E' (u (n + 1)) - A * σ (n + 2)) *
        (v (n + 1) - u (n + 1) - σ (n + 1) * (v n - u n)) =
        A * (v (n + 2) - u (n + 2) - σ (n + 2) * (v (n + 1) - u (n + 1))) -
          (E' c - E' (u (n + 1))) * (v (n + 1) - u (n + 1)) := by
      linear_combination hc - (v n - u n) * hσ n
    have h4 : 8 ≤ mult + E' (u (n + 1)) - A * σ (n + 2) := by
      have h5 := abs_le.mp (hE.abs_deriv_le (u (n + 1)))
      have h6 : A * σ (n + 2) ≤ (1 + jac) * 1 := by
        have := (le_abs_self _).trans (hσ1 (n + 2))
        calc A * σ (n + 2) ≤ A * 1 := by gcongr
          _ ≤ _ := by linarith
      linarith [ten_le_mult, tiny_le]
    have h7 : 8 * |v (n + 1) - u (n + 1) - σ (n + 1) * (v n - u n)| ≤
        |(mult + E' (u (n + 1)) - A * σ (n + 2)) *
          (v (n + 1) - u (n + 1) - σ (n + 1) * (v n - u n))| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ mult + E' (u (n + 1)) - A * σ (n + 2))]
      gcongr
    refine h7.trans ?_
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ h3)
    rw [abs_mul, abs_of_pos hA]
    gcongr
    linarith
  have key : ∀ j : ℕ, ∀ n, |v (n + 1) - u (n + 1) - σ (n + 1) * (v n - u n)| ≤
      tiny * (y - x) ^ 2 + 40 * (1 / 4 : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      intro n
      have h1 := IsHalfSolution.abs_sub_le hu hv (n + 1)
      have h2 := IsHalfSolution.abs_sub_le hu hv n
      have h3 : |σ (n + 1) * (v n - u n)| ≤ 1 * 20 := by
        rw [abs_mul]
        exact mul_le_mul (hσ1 _) h2 (abs_nonneg _) zero_le_one
      have h4 := abs_sub (v (n + 1) - u (n + 1)) (σ (n + 1) * (v n - u n))
      have h5 : 0 ≤ tiny * (y - x) ^ 2 := by positivity
      simp only [pow_zero, mul_one]
      linarith
    | succ j ih =>
      intro n
      have h1 := hstep n
      have h2 := ih (n + 1)
      have h5 : 0 ≤ tiny * (y - x) ^ 2 := by positivity
      have h6 : 40 * (1 / 4 : ℝ) ^ (j + 1) = 40 * (1 / 4 : ℝ) ^ j / 4 := by ring
      have h7 : 0 ≤ 40 * (1 / 4 : ℝ) ^ j := by positivity
      rw [h6]
      change |v (n + 2) - u (n + 2) - σ (n + 2) * (v (n + 1) - u (n + 1))| ≤ _ at h2
      linarith
  have h1 : ∀ j : ℕ, |v 1 - u 1 - σ 1 * (y - x)| ≤ tiny * (y - x) ^ 2 + 40 * (1 / 4 : ℝ) ^ j := by
    intro j
    have := key j 0
    rwa [hu.zero, hv.zero] at this
  exact le_of_forall_le_add_geom (by norm_num) (by norm_num) h1

end MathlibExt.Dynamics.HenonWanderingDomain
