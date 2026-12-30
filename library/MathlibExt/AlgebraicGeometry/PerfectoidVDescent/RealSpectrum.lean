/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.TestObjects
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The compact space of real points

The set `realPoints D t` carries the topology of pointwise convergence, for which it is compact when
every element lies in `D` after multiplication by some power of `t`. For an affinoid perfectoid pair
of characteristic `p` and a topologically nilpotent unit `t` of its ring lying in its plus ring,
there are enough real points: the set is nonempty, and an element of the ring which vanishes at
every real point is zero.
-/

@[expose] public noncomputable section

open Topology NNReal CategoryTheory

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

open MathlibExt.RingTheory.CompleteHuberPairModels

section Compact
variable {A : Type*} [CommRing A] {D : Subring A} {t : A}

/-- The topology of pointwise convergence on the set of real points. -/
instance instTopologicalSpaceRealPoints : TopologicalSpace (realPoints D t) :=
  TopologicalSpace.induced (fun v a ↦ (v : Valuation A ℝ≥0) a) inferInstance

/-- The topology of `realPoints D t` is induced by the map which sends a valuation of `A` to its
underlying function, for the product topology on the functions from `A` to the nonnegative real
numbers. -/
theorem isInducing_realPoints :
    IsInducing (fun (v : realPoints D t) (a : A) ↦ (v : Valuation A ℝ≥0) a) := ⟨rfl⟩

/-- For every `a : A`, the function `v ↦ v a` on `realPoints D t` is continuous for the topology of
pointwise convergence. -/
theorem continuous_eval_realPoints (a : A) :
    Continuous fun v : realPoints D t ↦ (v : Valuation A ℝ≥0) a :=
  (continuous_apply a).comp isInducing_realPoints.continuous

/-- The conditions which define real points, for a function on the ring. -/
private def IsRealPoint (D : Subring A) (t : A) (f : A → ℝ≥0) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ (∀ a b, f (a * b) = f a * f b) ∧ (∀ a b, f (a + b) ≤ max (f a) (f b)) ∧
    (∀ d ∈ D, f d ≤ 1) ∧ f t = 1 / 2

private theorem isClosed_isRealPoint : IsClosed {f : A → ℝ≥0 | IsRealPoint D t f} := by
  have h1 : IsClosed {f : A → ℝ≥0 | f 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
  have h2 : IsClosed {f : A → ℝ≥0 | f 1 = 1} := isClosed_eq (continuous_apply 1) continuous_const
  have h3 : IsClosed {f : A → ℝ≥0 | ∀ a b, f (a * b) = f a * f b} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  have h4 : IsClosed {f : A → ℝ≥0 | ∀ a b, f (a + b) ≤ max (f a) (f b)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_le (continuous_apply _) ((continuous_apply a).max (continuous_apply b))
  have h5 : IsClosed {f : A → ℝ≥0 | ∀ d ∈ D, f d ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply _) continuous_const
  have h6 : IsClosed {f : A → ℝ≥0 | f t = 1 / 2} :=
    isClosed_eq (continuous_apply t) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private theorem range_realPoints :
    Set.range (fun (v : realPoints D t) (a : A) ↦ (v : Valuation A ℝ≥0) a) =
      {f | IsRealPoint D t f} := by
  ext f
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨map_zero _, map_one _, fun a b ↦ map_mul _ _ _, fun a b ↦ Valuation.map_add _ _ _,
      fun d hd ↦ v.2.1 d hd, v.2.2⟩
  · rintro ⟨h0, h1, hm, ha, hD, ht⟩
    exact ⟨⟨⟨⟨⟨f, h0⟩, h1, hm⟩, ha⟩, hD, ht⟩, rfl⟩

/-- If every element of `A` lies in the subring `D` after multiplication by some power of `t`, then
`realPoints D t` is compact for the topology of pointwise convergence. -/
theorem compactSpace_realPoints (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) :
    CompactSpace (realPoints D t) := by
  rw [← isCompact_univ_iff, isInducing_realPoints.isCompact_iff, Set.image_univ, range_realPoints]
  choose m hm using hb
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun a : A ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := 2 ^ m a))
    isClosed_isRealPoint ?_
  rintro f ⟨-, -, hmul, -, hD, ht⟩ a -
  refine ⟨zero_le, ?_⟩
  have hpow : ∀ n : ℕ, f (t ^ n * a) = (1 / 2) ^ n * f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hmul, ih, ht, pow_succ', mul_assoc]
  have h1 := hD _ (hm a)
  rw [hpow] at h1
  have h2 : (2 : ℝ≥0) ^ m a * ((1 / 2) ^ m a * f a) = f a := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [← h2]
  exact mul_le_of_le_one_right' h1

end Compact

section Points
variable {p : ℕ} [hp : Fact p.Prime] {P : CharPPerfectoidPair p} {t : P.ring}

/-- Let `t` be a topologically nilpotent unit of the ring of an affinoid perfectoid pair of
characteristic `p`. Then `t * e ≠ 1` for every element `e` of the plus ring. -/
theorem not_exists_mul_eq_one (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) {e : P.ring}
    (he : e ∈ P.plus) : t * e ≠ 1 := by
  intro h
  have : Nontrivial P.ring := CharP.nontrivial_of_char_ne_one hp.out.one_lt.ne'
  refine one_ne_zero (α := P.ring) (eq_zero_of_forall_exists hu hn fun n ↦
    ⟨e ^ n, P.plus.pow_mem he n, ?_⟩)
  rw [← mul_pow, h, one_pow]

/-- Let `P` be an affinoid perfectoid pair of characteristic `p`, and let `t` be a topologically
nilpotent unit of its ring lying in its plus ring. Then `realPoints P.plus t` is nonempty. -/
theorem realPoints_nonempty (ht : t ∈ P.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) :
    (realPoints P.plus t).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have H := isPerfectTate_plus ht hu hn
  obtain ⟨τ, hτ⟩ := hu
  have h1 : t ^ 2 * ((τ⁻¹ : P.ringˣ) : P.ring) ^ 3 ∈ P.plus :=
    sq_mul_mem_of_realPoints hp.out.one_lt H.root H.t_mem H.t_unit H.bounded (by simp [hne])
  refine not_exists_mul_eq_one ⟨τ, hτ⟩ hn h1 ?_
  rw [← mul_assoc, ← pow_succ', ← mul_pow, ← hτ, Units.mul_inv, one_pow]

/-- Let `P` be an affinoid perfectoid pair of characteristic `p`, and let `t` be a topologically
nilpotent unit of its ring lying in its plus ring. An element of the ring at which every element of
`realPoints P.plus t` takes the value `0` is zero. -/
theorem eq_zero_of_realPoints (ht : t ∈ P.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    {a : P.ring} (ha : ∀ v ∈ realPoints P.plus t, v a = 0) : a = 0 := by
  have H := isPerfectTate_plus ht hu hn
  refine eq_zero_of_forall_exists hu hn fun n ↦ ?_
  obtain ⟨τ, hτ⟩ := hu
  have h1 : t ^ 2 * (((τ⁻¹ : P.ringˣ) : P.ring) ^ (n + 2) * a) ∈ P.plus :=
    sq_mul_mem_of_realPoints hp.out.one_lt H.root H.t_mem H.t_unit H.bounded fun w hw ↦ by
      rw [map_mul, ha w hw, mul_zero]; exact zero_le
  refine ⟨_, h1, ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← mul_pow, ← hτ, Units.mul_inv, one_pow, one_mul]

/-- Let `h : Q ⟶ P` be a morphism of affinoid perfectoid pairs of characteristic `p`, and let `t` be
an element of the ring of `P`. If `v ∈ realPoints Q.plus (h.hom t)`, then the valuation
`a ↦ v (h.hom a)` belongs to `realPoints P.plus t`. -/
theorem comap_mem_realPoints {Q : CharPPerfectoidPair p} (h : Q ⟶ P) {v : Valuation Q.ring ℝ≥0}
    (hv : v ∈ realPoints Q.plus (h.hom t)) : v.comap h.hom ∈ realPoints P.plus t :=
  ⟨fun a ha ↦ hv.1 _ (h.plus a ha), hv.2⟩

end Points

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
