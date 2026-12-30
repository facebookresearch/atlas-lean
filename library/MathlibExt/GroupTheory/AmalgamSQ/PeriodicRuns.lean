/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Lines

/-!
# Detecting the ends of a periodic run

Suppose the pointwise stabilizer of every segment of length two periods
is trivial. Three periods of agreement between two paths determine their
common shift and then force agreement everywhere. Consequently two maximal
runs that overlap sufficiently must break at the very same turns.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {x y : ℤ → V} {L a b p q u v : ℤ}

/-- A path shifted by some group element through a positive period `L`, on which
each segment of length `2 * L` distinguishes group elements by their actions. -/
structure RigidPeriod (G : Type*) [Group G] [MulAction G V] (L : ℤ) (x : ℤ → V) : Prop where
  /-- The shift length is positive. -/
  pos : 0 < L
  /-- A group element realizes the shift. -/
  shift : ∃ g : G, Shifts x g L
  /-- Two periods suffice to determine the acting element. -/
  rigid : ∀ (a : ℤ) (g h : G), (∀ k, a ≤ k → k ≤ a + 2 * L → g • x k = h • x k) → g = h

namespace RigidPeriod

theorem smul (d : RigidPeriod G L x) (g : G) : RigidPeriod G L (fun i => g • x i) := by
  obtain ⟨h, hh⟩ := d.shift
  refine ⟨d.pos, ⟨_, hh.conj g⟩, fun a u v he => mul_right_cancel (d.rigid a (u * g) (v * g) ?_)⟩
  intro i hi hi'
  rw [mul_smul, mul_smul]
  exact he i hi hi'

theorem reparam (d : RigidPeriod G L x) (r : Bool) (c : ℤ) :
    RigidPeriod G L (fun i => x (coord r c i)) := by
  obtain ⟨g, h⟩ := d.shift
  cases r
  · refine ⟨d.pos, ⟨g, fun i => ?_⟩, fun a u v he => d.rigid (c + a) u v ?_⟩
    · simp only [coord, Bool.false_eq_true, ↓reduceIte, h _, add_assoc]
    · intro i hi hi'
      simpa [coord] using he (i - c) (by omega) (by omega)
  · refine ⟨d.pos, ⟨g⁻¹, fun i => ?_⟩, fun a u v he => d.rigid (c - a - 2 * L) u v ?_⟩
    · simp only [coord, ↓reduceIte, h.inv _]
      congr 1
      omega
    · intro i hi hi'
      simpa [coord] using he (c - i) (by omega) (by omega)

/-- For paths with the same positive rigid period, agreement over an interval of
length three periods identifies the entire parametrizations. -/
theorem ext_of_three (d : RigidPeriod G L x) (d' : RigidPeriod G L y)
    (h : ∀ i, a ≤ i → i ≤ a + 3 * L → x i = y i) : x = y := by
  obtain ⟨g, hg⟩ := d.shift
  obtain ⟨g', hg'⟩ := d'.shift
  have hl := d.pos
  have he : g = g' := by
    apply d.rigid a
    intro i hi hi'
    rw [hg, h i hi (by omega), hg']
    exact h _ (by omega) (by omega)
  subst g'
  funext i
  let j := a + (i - a) % L
  let n := (i - a) / L
  have hj : i = j + n * L := by
    dsimp [j, n]
    rw [mul_comm, add_assoc, Int.emod_add_mul_ediv]
    omega
  have hm := Int.emod_nonneg (i - a) hl.ne'
  have hn := Int.emod_lt_of_pos (i - a) hl
  rw [hj, ← hg.power n, ← hg'.power n, h j (by unfold j; omega) (by unfold j; omega)]

end RigidPeriod

/-- The restriction of `x` to the half-open interval `[p,q)` agrees with a rigid
periodic path and differs from that path immediately before and after the run. -/
def Run (G : Type*) [Group G] [MulAction G V] (L : ℤ) (x : ℤ → V) (p q : ℤ) : Prop :=
  ∃ y, RigidPeriod G L y ∧ (∀ i, p ≤ i → i < q → x i = y i) ∧
    x (p - 1) ≠ y (p - 1) ∧ x q ≠ y q

namespace Run

theorem smul (d : Run G L x p q) (g : G) : Run G L (fun i => g • x i) p q := by
  obtain ⟨z, h, hz, hp, hq⟩ := d
  exact ⟨_, h.smul g, fun i a b => congrArg (g • ·) (hz i a b),
    fun e => hp (smul_left_cancel g e), fun e => hq (smul_left_cancel g e)⟩

theorem reparam (d : Run G L x p q) (r : Bool) (c : ℤ) :
    Run G L (fun i => x (coord r c i)) (if r then c - q + 1 else p - c)
      (if r then c - p + 1 else q - c) := by
  obtain ⟨z, h, hz, hp, hq⟩ := d
  refine ⟨_, h.reparam r c, ?_, ?_, ?_⟩
  · intro i hi hi'
    cases r <;> simp only [coord, Bool.false_eq_true, ↓reduceIte] at * <;> apply hz <;> omega
  · cases r <;> simp only [coord, Bool.false_eq_true, ↓reduceIte]
    · rwa [show c + (p - c - 1) = p - 1 by omega]
    · rwa [show c - (c - q + 1 - 1) = q by omega]
  · cases r <;> simp only [coord, Bool.false_eq_true, ↓reduceIte]
    · rwa [show c + (q - c) = q by omega]
    · rwa [show c - (c - p + 1) = p - 1 by omega]

/-- For two maximal runs with the same positive rigid period, suppose their paths
agree from just before the first run to just after it. If the runs overlap through
three periods, their respective endpoints coincide. -/
theorem same_ends (d : Run G L x p q) (d' : Run G L y u v)
    (h : ∀ i, a ≤ i → i ≤ b → x i = y i) (ha : a < p) (hb : q ≤ b)
    (hl : max p u + 3 * L < min q v) : p = u ∧ q = v := by
  obtain ⟨z, hz, hx, hp, hq⟩ := d
  obtain ⟨w, hw, hy, hu, hv⟩ := d'
  have := hz.pos
  have he : z = w := by
    apply hz.ext_of_three hw (a := max p u)
    intro i hi hi'
    rw [← hx i (by omega) (by omega), ← hy i (by omega) (by omega)]
    exact h i (by omega) (by omega)
  subst w
  constructor
  · rcases lt_trichotomy p u with hpu | hpu | hpu
    · exfalso
      apply hu
      rw [← h _ (by omega) (by omega)]
      exact hx _ (by omega) (by omega)
    · exact hpu
    · exfalso
      apply hp
      rw [h _ (by omega) (by omega)]
      exact hy _ (by omega) (by omega)
  · rcases lt_trichotomy q v with hqv | hqv | hqv
    · exfalso
      apply hq
      rw [h _ (by omega) (by omega)]
      exact hy _ (by omega) (by omega)
    · exact hqv
    · exfalso
      apply hv
      rw [← h _ (by omega) (by omega)]
      exact hx _ (by omega) (by omega)

end Run
end MathlibExt.GroupTheory.AmalgamSQ
