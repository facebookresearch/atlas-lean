/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TwoReactionMassAction
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Species-specific static absolute concentration robustness

All rates are positive. Static robustness requires existence of a positive
steady state; an empty steady locus is not a robust locus.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.3, 2.5,
3.1 and Theorem 3.5.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.TwoReactionACR

/-- The two species, selecting their corresponding concentration coordinate.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.1). -/
inductive Species where
  | X | Y

/-- The selected concentration or complex coordinate.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.1). -/
def coordinate (i : Species) (x : State) : ℝ :=
  match i with
  | .X => x.1
  | .Y => x.2

/-- The other species, used to state the shared-source-coordinate condition.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.5. -/
def other : Species → Species
  | .X => .Y
  | .Y => .X

/-- Static ACR with specified value. In addition to constancy, this requires
at least one positive steady state.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.3. -/
def StaticAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  (∃ x, Steady r s k l x) ∧ ∀ x, Steady r s k l x → coordinate i x = a

/-- The span of the values of the field on the nonnegative state domain.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.1. -/
noncomputable def kinetic (r s : Reaction) (k l : ℝ) : Submodule ℝ State :=
  Submodule.span ℝ (field r s k l '' {x | 0 ≤ x.1 ∧ 0 ≤ x.2})

/-- Strong static ACR on the positive orthant: each point of the robustness
line is compatible with a positive steady state in the kinetic subspace.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.5. -/
def StrongStaticAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  StaticAt r s k l i a ∧ ∀ x, Positive x → coordinate i x = a →
    ∃ z, Steady r s k l z ∧ x - z ∈ kinetic r s k l

private theorem rpow_root {R a : ℝ} (hR : 0 < R) (ha : a ≠ 0) :
    (R ^ a⁻¹) ^ a = R := by
  rw [← Real.rpow_mul hR.le, inv_mul_cancel₀ ha, Real.rpow_one]

private theorem rpow_eq_root_iff {x R a : ℝ} (hx : 0 < x) (hR : 0 < R) (ha : a ≠ 0) :
    x ^ a = R ↔ x = R ^ a⁻¹ := by
  constructor
  · intro h
    exact Real.rpow_left_injOn ha hx.le (Real.rpow_nonneg hR.le _)
      (h.trans (rpow_root hR ha).symm)
  · rintro rfl
    exact rpow_root hR ha

/-- If the other source exponent differs, the selected coordinate can be any
positive number on the binomial locus. If both differences vanish, the locus
is empty or the entire positive orthant, depending on the rate ratio.

Derived here by solving the binomial in the other coordinate.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.5). -/
theorem binomial_projects {c : State} {R : ℝ} (hR : 0 < R) (i : Species)
    (h : coordinate (other i) c ≠ 0 ∨ c = (0, 0) ∧ R = 1) {z : ℝ} (hz : 0 < z) :
    ∃ x, Positive x ∧ monomial c x = R ∧ coordinate i x = z := by
  rcases h with h | ⟨rfl, rfl⟩
  · cases i with
    | X =>
      change c.2 ≠ 0 at h
      have hp := Real.rpow_pos_of_pos hz c.1
      have hq := div_pos hR hp
      refine ⟨(z, (R / z ^ c.1) ^ c.2⁻¹), ⟨hz, Real.rpow_pos_of_pos hq _⟩, ?_, rfl⟩
      change z ^ c.1 * ((R / z ^ c.1) ^ c.2⁻¹) ^ c.2 = R
      rw [rpow_root hq h, mul_div_cancel₀ _ hp.ne']
    | Y =>
      change c.1 ≠ 0 at h
      have hp := Real.rpow_pos_of_pos hz c.2
      have hq := div_pos hR hp
      refine ⟨((R / z ^ c.2) ^ c.1⁻¹, z), ⟨Real.rpow_pos_of_pos hq _, hz⟩, ?_, rfl⟩
      change ((R / z ^ c.2) ^ c.1⁻¹) ^ c.1 * z ^ c.2 = R
      rw [rpow_root hq h, div_mul_cancel₀ _ hp.ne']
  · cases i
    · exact ⟨(z, 1), ⟨hz, one_pos⟩, by simp [monomial], rfl⟩
    · exact ⟨(1, z), ⟨one_pos, hz⟩, by simp [monomial], rfl⟩

/-- For a positive binomial ratio and exactly one differing source coordinate,
the entire positive locus is the corresponding coordinate hyperplane.

Derived here using injectivity of a nonzero real power on positive bases.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.5), Theorem 3.5. -/
theorem binomial_eq_coordinate {c x : State} {R : ℝ} (hx : Positive x) (hR : 0 < R)
    (i : Species) (hi : coordinate i c ≠ 0) (ho : coordinate (other i) c = 0) :
    monomial c x = R ↔ coordinate i x = R ^ (coordinate i c)⁻¹ := by
  cases i with
  | X =>
    change c.1 ≠ 0 at hi
    change c.2 = 0 at ho
    simpa [monomial, coordinate, ho] using rpow_eq_root_iff hx.1 hR hi
  | Y =>
    change c.2 ≠ 0 at hi
    change c.1 = 0 at ho
    simpa [monomial, coordinate, ho] using rpow_eq_root_iff hx.2 hR hi

/-- For fixed positive rates, static ACR holds in the selected species iff
its source exponent differs, the other exponent is shared, and the reaction
vectors are antiparallel. The value is the stated real-power ratio.

Derived here from the full positive steady-state locus. In particular, two
varying exponents allow every positive value of either coordinate.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.5. -/
theorem staticAt_iff {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hvs : vector s ≠ (0, 0)) (i : Species) (a : ℝ) :
    StaticAt r s k l i a ↔ coordinate i (difference r s) ≠ 0 ∧
      coordinate (other i) (difference r s) = 0 ∧ ∃ μ > (0 : ℝ), OppositeAt r s μ ∧
        a = (l / (μ * k)) ^ (coordinate i (difference r s))⁻¹ := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨μ, hm, ho⟩ := opposite_of_steady hk hl hx
    have hR := div_pos hl (mul_pos hm hk)
    have hmon := (steady_iff_binomial hk hm hvs ho hx.1).mp hx
    have reject (hc : coordinate (other i) (difference r s) ≠ 0 ∨
        difference r s = (0, 0) ∧ l / (μ * k) = 1) : False := by
      obtain ⟨u, hu, hM, he⟩ := binomial_projects hR i hc (show 0 < (1 : ℝ) by norm_num)
      obtain ⟨v, hv, hM', he'⟩ := binomial_projects hR i hc (show 0 < (2 : ℝ) by norm_num)
      have h1 := h u ((steady_iff_binomial hk hm hvs ho hu).mpr hM)
      have h2 := h v ((steady_iff_binomial hk hm hvs ho hv).mpr hM')
      rw [he] at h1
      rw [he'] at h2
      exact (by norm_num : (1 : ℝ) ≠ 2) (h1.trans h2.symm)
    have hoth : coordinate (other i) (difference r s) = 0 :=
      not_not.mp (fun hh => reject (.inl hh))
    have hi : coordinate i (difference r s) ≠ 0 := by
      intro hh
      have hz : difference r s = (0, 0) := by
        cases i <;> exact Prod.ext (by assumption) (by assumption)
      exact reject (.inr ⟨hz, by simpa [hz, monomial] using hmon.symm⟩)
    exact ⟨hi, hoth, μ, hm, ho,
      (h x hx).symm.trans ((binomial_eq_coordinate hx.1 hR i hi hoth).mp hmon)⟩
  · rintro ⟨hi, hoth, μ, hm, ho, rfl⟩
    have hR := div_pos hl (mul_pos hm hk)
    let R := (l / (μ * k)) ^ (coordinate i (difference r s))⁻¹
    have hR' : 0 < R := Real.rpow_pos_of_pos hR _
    have he : ∃ x, Positive x ∧ coordinate i x = R := by
      cases i
      · exact ⟨(R, 1), ⟨hR', one_pos⟩, rfl⟩
      · exact ⟨(1, R), ⟨one_pos, hR'⟩, rfl⟩
    obtain ⟨x, hx, hcoord⟩ := he
    exact ⟨⟨x, (steady_iff_binomial hk hm hvs ho hx).mpr
      ((binomial_eq_coordinate hx hR i hi hoth).mpr hcoord)⟩,
      fun x hx => (binomial_eq_coordinate hx.1 hR i hi hoth).mp
        ((steady_iff_binomial hk hm hvs ho hx.1).mp hx)⟩

/-- In this family static ACR is strong: each positive point on the line
is itself a steady state, so no nonzero displacement is needed.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.5. -/
theorem strongStaticAt_iff {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hvs : vector s ≠ (0, 0)) (i : Species) (a : ℝ) :
    StrongStaticAt r s k l i a ↔ StaticAt r s k l i a := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨hi, hoth, μ, hm, ho, ha⟩ := (staticAt_iff hk hl hvs i a).mp h
  intro x hx hcoord
  refine ⟨x, (steady_iff_binomial hk hm hvs ho hx).mpr
    ((binomial_eq_coordinate hx (div_pos hl (mul_pos hm hk)) i hi hoth).mpr
      (hcoord.trans ha)), ?_⟩
  rw [sub_self]
  exact (kinetic r s k l).zero_mem

/-- Existence at some positive rates, existence at all positive rates, and
strong static ACR at all positive rates have the same species-specific
criterion: the selected source coordinate alone differs and the vectors
are oppositely proportional.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.5. -/
theorem static_classification (r s : Reaction) (hvs : vector s ≠ (0, 0)) (i : Species) :
    let C := coordinate i (difference r s) ≠ 0 ∧ coordinate (other i) (difference r s) = 0 ∧
      ∃ μ > (0 : ℝ), OppositeAt r s μ
    ((∃ k > (0 : ℝ), ∃ l > (0 : ℝ), ∃ a, StaticAt r s k l i a) ↔ C) ∧
    ((∀ k > (0 : ℝ), ∀ l > (0 : ℝ), ∃ a, StaticAt r s k l i a) ↔ C) ∧
    ((∀ k > (0 : ℝ), ∀ l > (0 : ℝ), ∃ a, StrongStaticAt r s k l i a) ↔ C) := by
  have fromAny {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (a : ℝ) (h : StaticAt r s k l i a) :
      coordinate i (difference r s) ≠ 0 ∧ coordinate (other i) (difference r s) = 0 ∧
        ∃ μ > (0 : ℝ), OppositeAt r s μ := by
    obtain ⟨hi, ho, μ, hm, hp, _⟩ := (staticAt_iff hk hl hvs i a).mp h
    exact (show coordinate i (difference r s) ≠ 0 ∧
      coordinate (other i) (difference r s) = 0 ∧ ∃ μ > (0 : ℝ), OppositeAt r s μ from
      ⟨hi, ho, μ, hm, hp⟩)
  have toAll (hi : coordinate i (difference r s) ≠ 0)
      (ho : coordinate (other i) (difference r s) = 0) (μ : ℝ) (hm : 0 < μ)
      (hp : OppositeAt r s μ) (k : ℝ) (hk : 0 < k) (l : ℝ) (hl : 0 < l) :
      ∃ a, StaticAt r s k l i a :=
    ⟨_, (staticAt_iff hk hl hvs i _).mpr ⟨hi, ho, μ, hm, hp, rfl⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, l, hl, a, ha⟩
    exact fromAny hk hl a ha
  · rintro ⟨hi, ho, μ, hm, hp⟩
    exact ⟨1, one_pos, 1, one_pos, toAll hi ho μ hm hp 1 one_pos 1 one_pos⟩
  · intro h
    obtain ⟨a, ha⟩ := h 1 one_pos 1 one_pos
    exact fromAny one_pos one_pos a ha
  · rintro ⟨hi, ho, μ, hm, hp⟩
    exact toAll hi ho μ hm hp
  · intro h
    obtain ⟨a, ha⟩ := h 1 one_pos 1 one_pos
    exact fromAny one_pos one_pos a ha.1
  · rintro ⟨hi, ho, μ, hm, hp⟩ k hk l hl
    obtain ⟨a, ha⟩ := toAll hi ho μ hm hp k hk l hl
    exact ⟨a, (strongStaticAt_iff hk hl hvs i a).mpr ha⟩

/-- With both reaction vectors zero, every positive concentration is steady
and either coordinate can vary, so neither species has static ACR.

Derived here by comparing two distinct positive levels of the selected species.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.3. -/
theorem not_staticAt_of_zero_vectors {r s : Reaction} (hr : vector r = (0, 0))
    (hs : vector s = (0, 0)) (k l : ℝ) (i : Species) (a : ℝ) : ¬ StaticAt r s k l i a := by
  intro h
  have h₁ := h.2 (1, 1) ((steady_iff_of_zero_vectors hr hs k l (1, 1)).mpr ⟨one_pos, one_pos⟩)
  have h₂ := h.2 (2, 2) ((steady_iff_of_zero_vectors hr hs k l (2, 2)).mpr (by
    constructor <;> norm_num))
  cases i <;> exact (by norm_num : (1 : ℝ) ≠ 2) (h₁.trans h₂.symm)

/-- At most one species can have static ACR, even when the two vectors
are allowed to vanish.

Derived here from the disjoint shared-coordinate criteria and the zero-vector cases.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.5. -/
theorem not_staticAt_other {r s : Reaction} {k l a b : ℝ} (hk : 0 < k) (hl : 0 < l)
    {i : Species} (h : StaticAt r s k l i a) : ¬ StaticAt r s k l (other i) b := by
  intro hb
  obtain ⟨x, hx⟩ := h.1
  have hs : vector s ≠ (0, 0) := by
    intro hs
    rcases ((steady_locus hk hl x).mp hx).2 with hz | hn
    · exact not_staticAt_of_zero_vectors hz.1 hz.2 k l i a h
    · exact hn.1 hs
  exact ((staticAt_iff hk hl hs (other i) b).mp hb).1 ((staticAt_iff hk hl hs i a).mp h).2.1

/-- With a nonzero second reaction vector, some positive steady state exists
if the vectors oppose each other and either the source complexes differ or
(the identical-source case) the positive flux coefficients cancel exactly.

Derived here by solving one nonconstant real power, or by evaluating the
constant monomial when both source-exponent differences vanish.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.5), Theorem 3.5. -/
theorem exists_steady_iff {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hs : vector s ≠ (0, 0)) :
    (∃ x, Steady r s k l x) ↔ ∃ μ > (0 : ℝ), OppositeAt r s μ ∧
      (difference r s ≠ (0, 0) ∨ l = μ * k) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨μ, hm, hop⟩ := opposite_of_steady hk hl hx
    refine ⟨μ, hm, hop, or_iff_not_imp_left.mpr fun hh => ?_⟩
    have hz : difference r s = (0, 0) := not_not.mp hh
    have he := (steady_iff_binomial hk hm hs hop hx.1).mp hx
    rw [hz, monomial] at he
    have hp : μ * k ≠ 0 := (mul_pos hm hk).ne'
    have he' : (1 : ℝ) = l / (μ * k) := by simpa only [Real.rpow_zero, mul_one] using he
    simpa only [one_mul] using ((eq_div_iff hp).mp he').symm
  · rintro ⟨μ, hm, hop, hc | he⟩
    · have hR := div_pos hl (mul_pos hm hk)
      have hdiff : (difference r s).2 ≠ 0 ∨ (difference r s).1 ≠ 0 := by
        by_contra! h
        exact hc (Prod.ext h.2 h.1)
      rcases hdiff with h | h
      · obtain ⟨x, hx, he, _⟩ := binomial_projects hR .X (.inl h) one_pos
        exact ⟨x, (steady_iff_binomial hk hm hs hop hx).mpr he⟩
      · obtain ⟨x, hx, he, _⟩ := binomial_projects hR .Y (.inl h) one_pos
        exact ⟨x, (steady_iff_binomial hk hm hs hop hx).mpr he⟩
    · refine ⟨(1, 1), (steady_iff_binomial hk hm hs hop ⟨one_pos, one_pos⟩).mpr ?_⟩
      simp [monomial, he, (mul_pos hm hk).ne']

end Domains.Biology.Dynamics.TwoReactionACR
