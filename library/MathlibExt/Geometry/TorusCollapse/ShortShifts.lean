/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Labels
import MathlibExt.Geometry.TorusCollapse.InitialVectors
import Mathlib.Tactic.Linarith

/-!
# Short shifts of nonzero label

Fix a nonzero character modulo three. Assume `0 < ε ≤ r / 800` and
`0 < r ≤ 1 / 100`. If no shift of displacement at most `6 * r` at
some height in the interval has nonzero label, move from a
nearly closest low level toward that height. Three translates of the
new section point must then be pairwise far apart by connectedness,
although they are close to the original low point. The curvature
estimate excludes this configuration.
-/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

variable (χ : (D(n)) →+ ZMod 3) {r s t : ℝ}

private theorem separation (he : 0 < ε) (ht : t ∈ Set.Icc 0 l)
    (h : ∀ u, A.Low χ u → r ≤ |t - u|) {i j : D(n)} (hne : χ i ≠ χ j) :
    2 * r ≤ A.G.distance (A.σ t + shift i) (A.σ t + shift j) := by
  obtain ⟨X, hx⟩ := A.bounds.segment (A.σ t + shift i) (A.σ t + shift j)
  have hc : IsPreconnected (X '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image X hx.smooth.continuous.continuousOn
  obtain ⟨_, ⟨v, hv, rfl⟩, hl⟩ := A.meets_low χ he hc ht hne
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, hx.start⟩
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, hx.finish⟩
  have h₁ := (A.move _ _).trans (hx.travel A.bounds le_rfl hv.1 hv.2)
  have h₂ := (A.move _ _).trans (hx.travel A.bounds hv.1 hv.2 le_rfl)
  rw [hx.start, A.invariant, A.level ht] at h₁
  rw [hx.finish, A.invariant, A.level ht, abs_sub_comm] at h₂
  linarith only [h₁, h₂, h _ hl]

private theorem no_gap (he : 0 < ε) (hr : 0 < r) (hr' : r ≤ 1 / 100)
    (hs : A.Low χ s) (ht : t ∈ Set.Icc 0 l) (hst : |s - t| + 4 * ε ≤ 101 / 100 * r)
    (h : ∀ u, A.Low χ u → r ≤ |t - u|) : False := by
  obtain ⟨hs', k, hk, hd⟩ := hs
  have near (i : D(n)) (hi : A.displacement s i ≤ 4 * ε) :
      A.G.distance (A.σ s) (A.σ t + shift i) ≤ 101 / 100 * r := by
    apply (A.G.distance_triangle _ (A.σ s + shift i) _).trans
    rw [A.periodic.translate]
    exact (add_le_add hi (A.travel hs' ht)).trans (by rwa [add_comm])
  have hd₀ : A.displacement s 0 ≤ 4 * ε := by
    simp only [displacement, map_zero, add_zero, A.G.distance_self]
    positivity
  have h₃ : ∀ a : ZMod 3, a ≠ 0 → a ≠ -a := by decide
  exact SmoothMetric.no_triple A.bounds A.lower hr hr' (near 0 hd₀) (near k hd)
    (near (-k) (by rwa [A.neg])) (A.separation χ he ht h (by simpa using Ne.symm hk))
    (A.separation χ he ht h (by rw [map_neg]; exact h₃ _ hk))
    (A.separation χ he ht h (by simpa using hk))

private theorem toward (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Icc 0 l)
    (hr : 0 < r) (hst : 2 * r ≤ |s - t|) :
    ∃ u ∈ Set.Icc 0 l, |u - t| = 201 / 200 * r ∧ |s - u| = |s - t| - 201 / 200 * r := by
  rcases hs with ⟨hs, hs'⟩
  rcases ht with ⟨ht, ht'⟩
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hst ⊢
    refine ⟨t - 201 / 200 * r, ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst ⊢
    refine ⟨t + 201 / 200 * r, ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- For any nonzero additive character modulo three and any level of
the axis, some shift of nonzero label has displacement at most `6 * r`
provided `0 < ε ≤ r / 800` and `0 < r ≤ 1 / 100`. -/
public theorem short (hne : ∃ i, χ i ≠ 0) (he : 0 < ε) (he' : ε ≤ r / 800)
    (hr : 0 < r) (hr' : r ≤ 1 / 100) (hs : s ∈ Set.Icc 0 l) :
    ∃ k, χ k ≠ 0 ∧ A.displacement s k ≤ 6 * r := by
  obtain ⟨i, hi⟩ := hne
  have hi' : χ i ≠ χ 0 := by rwa [map_zero]
  obtain ⟨x, _, hx⟩ := A.meets_low χ he isPreconnected_univ hs hi' trivial trivial
  let T := (fun t => |s - t|) '' {t | A.Low χ t}
  have ht : T.Nonempty := ⟨_, _, hx, rfl⟩
  have hb : BddBelow T := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hmin⟩ :=
    exists_lt_of_csInf_lt ht (show sInf T < sInf T + r / 200 by linarith)
  change A.Low χ t at ht
  rcases le_total |s - t| (2 * r) with h | h
  · obtain ⟨ht, k, hk, hd⟩ := ht
    exact ⟨k, hk, (A.change_le hs ht k).trans (by linarith)⟩
  obtain ⟨u, hu, h₁, h₂⟩ := toward hs ht.1 hr h
  exfalso
  refine A.no_gap χ he hr hr' ht hu (by rw [abs_sub_comm]; linarith) ?_
  intro v hv
  have h₃ : sInf T ≤ |s - v| := csInf_le hb ⟨v, hv, rfl⟩
  linarith only [h₃, abs_sub_le s u v, hmin, h₂]

end MathlibExt.Geometry.TorusCollapse.Axis
