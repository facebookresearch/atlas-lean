/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.FiniteProducts
public import MathlibExt.GroupTheory.LinearGroupFreePair.Laws
import MathlibExt.FieldTheory.CountableEmbeddingComplex
import MathlibExt.GroupTheory.JordanLinearGroups
import Mathlib.Tactic

/-!
# Commuting powers from finite matrix monoids

The theorem `jordan_linear_groups` supplies a bound on the index of an abelian normal
subgroup of a finite complex matrix group in fixed dimension. Its
factorial gives a common exponent for commuting powers. Apply this to
pairs of determinant-one rescalings and cancel the scalars.
-/

open Matrix

namespace MathlibExt.GroupTheory.LinearGroupFreePair

private theorem finite_group {G : Type} [Group G] (S : Submonoid G) [Finite S] :
    ∃ H : Subgroup G, Finite H ∧ ∀ x ∈ S, x ∈ H := by
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    let f : S → S := fun y ↦ ⟨x * y.val, S.mul_mem hx y.property⟩
    have hi : Function.Injective f := fun _ _ h ↦ Subtype.ext
      (mul_left_cancel (congrArg Subtype.val h : x * _ = x * _))
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hi 1
    have he : x * y.val = 1 := congrArg Subtype.val hy
    rw [inv_eq_of_mul_eq_one_right he]
    exact y.property
  let H : Subgroup G := { S with inv_mem' := fun {x} ↦ hinv x }
  exact ⟨H, inferInstanceAs (Finite S), fun _ hx ↦ hx⟩

private theorem jordan_powers (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ S : Submonoid (GL (Fin n) ℂ), Finite S →
      ∀ x ∈ S, ∀ y ∈ S, Commute (x ^ m) (y ^ m) := by
  obtain ⟨J, hj⟩ := MathlibExt.GroupTheory.JordanLinearGroupsWanted.jordan_linear_groups n
  refine ⟨J.factorial, Nat.factorial_pos J, fun S hf x hx y hy ↦ ?_⟩
  obtain ⟨H, hH, hs⟩ := finite_group S
  obtain ⟨A, _, hn, ha, hi⟩ := hj H hH
  let B := A.subgroupOf H
  have : B.Normal := ⟨fun a h g ↦ hn _ g.property _ h⟩
  have hp (z) (hz : z ∈ H) : z ^ J.factorial ∈ A := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Subgroup.index_pos (H := B)) hi
    rw [hk, pow_mul]
    exact A.pow_mem (show z ^ B.index ∈ A from B.pow_index_mem ⟨z, hz⟩) k
  exact ha _ (hp x (hs x hx)) _ (hp y (hs y hy))

variable {K : Type} [Field K] {n : ℕ}

/-- Over a countable field of characteristic zero, in any fixed dimension
there is a positive exponent such that the corresponding powers of
any two invertible members of any finite matrix submonoid commute. -/
public theorem finite_powers (K : Type) [Field K] [CharZero K] [Countable K] (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ S : Submonoid (Mat n K), Finite S →
      ∀ X ∈ S, IsUnit X → ∀ Y ∈ S, IsUnit Y → Commute (X ^ m) (Y ^ m) := by
  obtain ⟨σ⟩ := Field.nonempty_ringHom_complex_of_countable K
  obtain ⟨m, hm, h⟩ := jordan_powers n
  refine ⟨m, hm, fun S hf X hx hu Y hy hv ↦ ?_⟩
  let T := (S.map σ.mapMatrix.toMonoidHom).comap (Units.coeHom (Mat n ℂ))
  have ht : Finite T := Set.Finite.to_subtype
    (((Set.toFinite (S : Set (Mat n K))).image σ.mapMatrix).preimage
      (Units.val_injective.injOn))
  let x := (hu.map σ.mapMatrix).unit
  let y := (hv.map σ.mapMatrix).unit
  have he := h T ht x ⟨X, hx, rfl⟩ y ⟨Y, hy, rfl⟩
  have he' : (σ.mapMatrix X) ^ m * (σ.mapMatrix Y) ^ m =
      (σ.mapMatrix Y) ^ m * (σ.mapMatrix X) ^ m := congrArg Units.val he.eq
  have hσ : Function.Injective (σ.mapMatrix (m := Fin n)) := Matrix.map_injective σ.injective
  apply hσ
  rw [map_mul, map_mul, map_pow, map_pow]
  exact he'

variable {G : Type} [Group G] (ρ : G →* Mat n K)

private def normalized : Submonoid (Mat n K) where
  carrier := {A | A.det = 1 ∧ ∃ g u, u ≠ (0 : K) ∧ A = u • ρ g}
  one_mem' := ⟨det_one, 1, 1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro X Y ⟨hx, x, u, hu, rfl⟩ ⟨hy, y, v, hv, rfl⟩
    exact ⟨by rw [det_mul, hx, hy, one_mul], x * y, u * v, mul_ne_zero hu hv,
      by rw [smul_mul_smul_comm, map_mul]⟩

variable [IsAlgClosed K] [NeZero n]

private theorem normalize (x : G) : ∃ u : K, u ≠ 0 ∧ u • ρ x ∈ normalized ρ := by
  have hd : (ρ x).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp ((Group.isUnit x).map ρ)).ne_zero
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (ρ x).det⁻¹ (NeZero.pos n)
  have hn : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hu
    exact inv_ne_zero hd hu.symm
  refine ⟨u, hn, ?_, x, u, hn, rfl⟩
  rw [det_smul, Fintype.card_fin, hu, inv_mul_cancel₀ hd]

/-- For a positive-dimensional representation spanning the matrix space
over a countable algebraically closed field of characteristic zero, if
every determinant-one rescaling has only roots of unity as characteristic
roots, the representation kills commutators of some fixed positive powers. -/
public theorem power_law [Countable K] [CharZero K]
    (hs : Submodule.span K (Set.range ρ) = ⊤)
    (hr : ∀ g : G, ∀ u : K, u ≠ 0 → (u • ρ g).det = 1 →
      ∀ z ∈ (u • ρ g).charpoly.roots, IsOfFinOrder z) :
    ∃ m, 0 < m ∧ Kills ρ m 1 := by
  let D := normalized ρ
  have hd : Submodule.span K (D : Set (Mat n K)) = ⊤ := by
    apply top_unique
    rw [← hs, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, h⟩ := normalize ρ x
    have hm := (Submodule.span K (D : Set (Mat n K))).smul_mem u⁻¹
      (Submodule.subset_span h)
    rwa [inv_smul_smul₀ hu] at hm
  have ht : ∀ X ∈ D, ∀ z ∈ X.charpoly.roots, IsOfFinOrder z := by
    rintro _ ⟨hx, g, u, hu, rfl⟩
    exact hr g u hu hx
  obtain ⟨m, hm, hp⟩ := finite_powers K n
  refine ⟨m, hm, fun g hg ↦ ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := hg
  obtain ⟨u, hu, hx⟩ := normalize ρ x
  obtain ⟨v, hv, hy⟩ := normalize ρ y
  let s : Set (Mat n K) := {u • ρ x, v • ρ y}
  have hfin := finite_products hd ht (s := s) (Set.toFinite _)
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  have hunit (A : Mat n K) (ha : A ∈ D) : IsUnit A :=
    (isUnit_iff_isUnit_det A).mpr (ha.1.symm ▸ isUnit_one)
  have he := hp _ hfin _ (Submonoid.subset_closure (Set.mem_insert _ _)) (hunit _ hx)
    _ (Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl)) (hunit _ hy)
  apply map_commutator_eq_one
  rw [map_pow, map_pow, commute_iff_eq]
  rw [commute_iff_eq, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (v ^ m)] at he
  exact (smul_right_inj (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))).mp he

end MathlibExt.GroupTheory.LinearGroupFreePair
