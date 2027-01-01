/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalPartQuotient

/-!
# Clearing principal parts on an affine open

A regular function separates any two distinct closed points of an affine open.
Use powers of such separators to turn an arbitrary simple pole at one point
into a function regular everywhere else on the open. Cancel the leading
coefficient of a principal part against successive powers of this function,
then sum over the finitely many nonzero parts.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
  {U : C.left.Opens} [Nonempty U]

/-- On a smooth proper integral curve, the order of a regular function on a
nonempty open is nonnegative at each nongeneric point of the open by
`Scheme.exists_algebraMap_eq_iff_ord_nonneg`. -/
public theorem regular_order (x : Point C) (hx : x.val ∈ U) (a : Γ(C.left, U)) :
    0 ≤ Scheme.ord (C.left.germToFunctionField U a) x.val := by
  rw [← C.left.algebraMap_germ_eq_germToFunctionField hx a,
    ← Scheme.exists_algebraMap_eq_iff_ord_nonneg]
  exact ⟨_, rfl⟩

private theorem positive_iff (hU : IsAffineOpen U) (x : Point C) (hx : x.val ∈ U)
    {a : Γ(C.left, U)} (ha : a ≠ 0) :
    1 ≤ Scheme.ord (C.left.germToFunctionField U a) x.val ↔
      a ∈ (hU.primeIdealOf ⟨_, hx⟩).asIdeal := by
  have h : C.left.presheaf.germ U x.val hx a ≠ 0 := by
    intro e
    apply ha
    apply C.left.germToFunctionField_injective U
    rw [← C.left.algebraMap_germ_eq_germToFunctionField hx, e, map_zero, map_zero]
  rw [← C.left.algebraMap_germ_eq_germToFunctionField hx,
    ← Scheme.mem_maximalIdeal_iff_one_le_ord h, hU.primeIdealOf_eq_map_closedPoint]
  rfl

private theorem separate_affine (hU : IsAffineOpen U) (x y : Point C)
    (hx : x.val ∈ U) (hy : y.val ∈ U) (hne : y ≠ x) :
    ∃ r : C.left.functionField, r ≠ 0 ∧ Scheme.ord r x.val = 0 ∧ 1 ≤ Scheme.ord r y.val ∧
      ∀ z : Point C, z.val ∈ U → 0 ≤ Scheme.ord r z.val := by
  let p := hU.primeIdealOf ⟨_, hx⟩
  let q := hU.primeIdealOf ⟨_, hy⟩
  have h : ¬q.asIdeal ≤ p.asIdeal := by
    intro h
    have hq := hU.primeIdealOf_isMaximal_of_isClosed ⟨_, hy⟩ (point_closed y)
    have e : q = p := PrimeSpectrum.ext (hq.eq_of_le p.isPrime.ne_top h)
    apply hne
    exact Subtype.ext ((hU.fromSpec_primeIdealOf ⟨_, hy⟩).symm.trans
      ((congrArg hU.fromSpec e).trans (hU.fromSpec_primeIdealOf ⟨_, hx⟩)))
  obtain ⟨a, hq, hp⟩ : ∃ a, a ∈ q.asIdeal ∧ a ∉ p.asIdeal := by
    by_contra! he
    exact h (fun a ha => he a ha)
  have ha : a ≠ 0 := fun e => hp (e.symm ▸ p.asIdeal.zero_mem)
  have hn := (map_ne_zero_iff _ (C.left.germToFunctionField_injective U)).mpr ha
  refine ⟨_, hn, ?_, (positive_iff hU y hy ha).mpr hq, fun z hz => regular_order z hz a⟩
  exact le_antisymm (Int.lt_add_one_iff.mp (lt_of_not_ge fun e =>
    hp ((positive_iff hU x hx ha).mp e))) (regular_order x hx a)

/-- On a smooth proper integral curve let a set of nongeneric points have
separators from a fixed nongeneric point `x`, regular on the set and units at `x`.
A nonzero function can have any prescribed order at `x` and simultaneously meet
finitely modified lower bounds on the rest of the set. -/
public theorem prescribed_order (S : Set (Point C)) (x : Point C)
    (sep : ∀ y ∈ S, y ≠ x → ∃ r : C.left.functionField, r ≠ 0 ∧
      Scheme.ord r x.val = 0 ∧ 1 ≤ Scheme.ord r y.val ∧ ∀ z ∈ S, 0 ≤ Scheme.ord r z.val)
    (n : ℤ) (b : Point C → ℤ) (hb : {y ∈ S | b y ≠ 0}.Finite) :
    ∃ t : C.left.functionField, t ≠ 0 ∧ Scheme.ord t x.val = n ∧
      ∀ y ∈ S, y ≠ x → b y ≤ Scheme.ord t y.val := by
  obtain ⟨a, ha, hx⟩ := exists_order x n
  have aux {T : Set (Point C)} (hT : T.Finite) :
      ∃ t : C.left.functionField, t ≠ 0 ∧ Scheme.ord t x.val = n ∧
        ∀ y ∈ S, Scheme.ord a y.val ≤ Scheme.ord t y.val ∧
          (y ∈ T → y ≠ x → b y ≤ Scheme.ord t y.val) := by
    induction T, hT using Set.Finite.induction_on with
    | empty => exact ⟨a, ha, hx, fun _ _ => ⟨le_rfl, by simp⟩⟩
    | @insert y T _ _ ih =>
      obtain ⟨t, ht, et, h⟩ := ih
      by_cases hy : y ∈ S ∧ y ≠ x
      · obtain ⟨r, hr, ex, ey, hr'⟩ := sep y hy.1 hy.2
        let m := (b y - Scheme.ord t y.val).toNat
        refine ⟨t * r ^ m, mul_ne_zero ht (pow_ne_zero _ hr), ?_, ?_⟩
        · rw [Scheme.ord_mul ht (pow_ne_zero _ hr), Scheme.ord_pow, ex, mul_zero, add_zero, et]
        intro z hz
        rw [Scheme.ord_mul ht (pow_ne_zero _ hr), Scheme.ord_pow]
        have hle := le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg m) (hr' z hz))
          (a := Scheme.ord t z.val)
        refine ⟨(h z hz).1.trans hle, ?_⟩
        rintro (rfl | hmem) hn
        · have := le_mul_of_one_le_right (Int.natCast_nonneg m) ey
          unfold m at *
          omega
        exact ((h z hz).2 hmem hn).trans hle
      · refine ⟨t, ht, et, fun z hz => ⟨(h z hz).1, ?_⟩⟩
        rintro (rfl | hmem) hn
        · exact (hy ⟨hz, hn⟩).elim
        exact (h z hz).2 hmem hn
  obtain ⟨t, ht, et, h⟩ := aux (hb.union (finite_orders a))
  refine ⟨t, ht, et, fun y hy hn => ?_⟩
  by_cases e : b y ≤ Scheme.ord a y.val
  · exact e.trans (h y hy).1
  apply (h y hy).2 _ hn
  by_cases he : b y = 0
  · right
    exact fun h' => e (he.le.trans h'.ge)
  exact .inl ⟨hy, he⟩

private theorem simple_pole (hU : IsAffineOpen U) (x : Point C) (hx : x.val ∈ U) :
    ∃ t : C.left.functionField, t ≠ 0 ∧ Scheme.ord t x.val = -1 ∧
      ∀ y : Point C, y.val ∈ U → y ≠ x → 0 ≤ Scheme.ord t y.val :=
  prescribed_order {y : Point C | y.val ∈ U} x
    (fun y hy => separate_affine hU x y hx hy) (-1) (fun _ => 0) (by simp)

variable [IsAlgClosed k]

private theorem one_principal_part (hU : IsAffineOpen U) (x : Point C) (hx : x.val ∈ U)
    (z : C.left.functionField) : ∃ t : C.left.functionField, z - t ∈ lattice x 0 ∧
      ∀ y : Point C, y.val ∈ U → y ≠ x → t ∈ lattice y 0 := by
  obtain ⟨r, hr, ex, hr'⟩ := simple_pole hU x hx
  suffices aux : ∀ (n : ℕ) (w : C.left.functionField), w ∈ lattice x (-(n : ℤ)) →
      ∃ t : C.left.functionField, w - t ∈ lattice x 0 ∧
        ∀ y : Point C, y.val ∈ U → y ≠ x → t ∈ lattice y 0 by
    exact aux (-Scheme.ord z x.val).toNat z (mem_lattice.mpr (.inr (by omega)))
  intro n
  induction n with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw, fun _ _ _ => Submodule.zero_mem _⟩
  | succ n ih =>
    intro w hw
    have he : Scheme.ord (r ^ (n + 1)) x.val = -((n + 1 : ℕ) : ℤ) := by
      rw [Scheme.ord_pow, ex, mul_neg_one]
    rw [← he] at hw
    obtain ⟨c, hc⟩ := cancel_leading x (pow_ne_zero _ hr) hw
    rw [he, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hc
    obtain ⟨t, ht, ht'⟩ := ih _ hc
    refine ⟨c • r ^ (n + 1) + t, by rw [← sub_sub]; exact ht, fun y hy hn =>
      (lattice y 0).add_mem ((lattice y 0).smul_mem c ?_) (ht' y hy hn)⟩
    exact mem_lattice.mpr (.inr (by
      rw [Scheme.ord_pow]
      exact mul_nonneg (Int.natCast_nonneg _) (hr' y hy hn)))

/-- On a nonempty affine open of a smooth proper integral curve over an algebraically
closed field, every restricted family agrees with a single rational function
modulo the local rings at all nongeneric points of the open. -/
public theorem clear_affine (hU : IsAffineOpen U) (v : restricted C) :
    ∃ z : C.left.functionField, ∀ x : Point C, x.val ∈ U → v.val x - z ∈ lattice x 0 := by
  have aux {S : Set (Point C)} (hS : S.Finite) :
      ∃ z : C.left.functionField, ∀ x : Point C, x.val ∈ U →
        (x ∈ S → v.val x - z ∈ lattice x 0) ∧ (x ∉ S → z ∈ lattice x 0) := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x S hx _ ih =>
      obtain ⟨z, hz⟩ := ih
      by_cases he : x.val ∈ U
      · obtain ⟨t, ht, ht'⟩ := one_principal_part hU x he (v.val x)
        refine ⟨t + z, fun y hy => ?_⟩
        by_cases hn : y = x
        · subst y
          rw [← sub_sub]
          exact ⟨fun _ => (lattice x 0).sub_mem ht ((hz x he).2 hx), by simp⟩
        simp only [Set.mem_insert_iff, hn, false_or]
        rw [add_comm, ← sub_sub]
        exact ⟨fun h => (lattice y 0).sub_mem ((hz y hy).1 h) (ht' y hy hn),
          fun h => (lattice y 0).add_mem ((hz y hy).2 h) (ht' y hy hn)⟩
      refine ⟨z, fun y hy => ?_⟩
      have hn : y ≠ x := by rintro rfl; exact he hy
      simpa only [Set.mem_insert_iff, hn, false_or] using hz y hy
  obtain ⟨z, hz⟩ := aux v.property
  refine ⟨z, fun x hx => ?_⟩
  by_cases h : v.val x ∈ lattice x 0
  · exact (lattice x 0).sub_mem h ((hz x hx).2 (fun h' => h' h))
  exact (hz x hx).1 h

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
