/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorCoordinates

/-!
# The signed exterior image and its ordered complement

A tensor lies in the degree-two signed image precisely when it has zero
diagonal coordinates and opposite off-diagonal coordinates add to zero.
The zero-diagonal requirement is separate from skew symmetry, including
in characteristic two. The ordered projection also splits every tensor
into an image part and a part annihilated by the chosen retraction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {I : Type uI} [LinearOrder I] (b : Module.Basis I R M)

/-- Membership in the signed image is equivalent to being fixed by the ordered projection.

\(t\in\operatorname{im}\delta\iff Q_b t=t\).

Source: derived here. -/
theorem mem_range_twoTensorUnshuffle_iff_projection (t : M ⊗[R] M) :
    t ∈ LinearMap.range (twoTensorUnshuffle R M) ↔ twoTensorProjection R b t = t := by
  constructor
  · rintro ⟨a, rfl⟩
    exact LinearMap.congr_fun (twoTensorProjection_comp_unshuffle R b) a
  · intro h
    refine ⟨twoTensorRetraction R b t, ?_⟩
    exact h

/-- The signed image consists exactly of zero-diagonal skew tensors in basis coordinates.

\(t\in\operatorname{im}\delta\iff C_{ii}t=0\text{ and }C_{ij}t+C_{ji}t=0\).

Source: derived here. -/
theorem mem_range_twoTensorUnshuffle_iff_coordinates (t : M ⊗[R] M) :
    t ∈ LinearMap.range (twoTensorUnshuffle R M) ↔
      (∀ i, (b.tensorProduct b).repr t (i, i) = 0) ∧
        ∀ i j, (b.tensorProduct b).repr t (i, j) +
          (b.tensorProduct b).repr t (j, i) = 0 := by
  constructor
  · intro ht
    have h := (mem_range_twoTensorUnshuffle_iff_projection R b t).mp ht
    constructor
    · intro i
      rw [← h]
      exact twoTensorProjection_diagonal R b t i
    · intro i j
      rw [← h]
      exact twoTensorProjection_skew R b t i j
  · rintro ⟨hd, hs⟩
    apply (mem_range_twoTensorUnshuffle_iff_projection R b t).mpr
    apply (b.tensorProduct b).ext_elem
    rintro ⟨i, j⟩
    rw [twoTensorProjection_coordinate]
    rcases lt_trichotomy i j with hij | hij | hji
    · rw [if_pos hij]
    · subst j
      simp only [lt_self_iff_false, if_false]
      exact (hd i).symm
    · have hij : ¬ i < j := not_lt_of_ge (le_of_lt hji)
      rw [if_neg hij, if_pos hji]
      calc
        -(b.tensorProduct b).repr t (j, i) =
            ((b.tensorProduct b).repr t (i, j) +
              (b.tensorProduct b).repr t (j, i)) -
                (b.tensorProduct b).repr t (j, i) := by rw [hs, zero_sub]
        _ = (b.tensorProduct b).repr t (i, j) := add_sub_cancel_right _ _

/-- A tensor is killed by the ordered projection exactly when all its upper coordinates vanish.

\(Q_b t=0\iff C_{ij}t=0\text{ for every }i<j\).

Source: derived here. -/
theorem mem_ker_twoTensorProjection_iff_upper (t : M ⊗[R] M) :
    t ∈ LinearMap.ker (twoTensorProjection R b) ↔
      ∀ i j, i < j → (b.tensorProduct b).repr t (i, j) = 0 := by
  change twoTensorProjection R b t = 0 ↔ _
  constructor
  · intro h i j hij
    have hc := congrArg (fun z => (b.tensorProduct b).repr z (i, j)) h
    simpa only [twoTensorProjection_coordinate, hij, if_true,
      map_zero, Finsupp.zero_apply] using hc
  · intro h
    apply (b.tensorProduct b).ext_elem
    rintro ⟨i, j⟩
    simp only [map_zero, Finsupp.zero_apply]
    rw [twoTensorProjection_coordinate]
    by_cases hij : i < j
    · rw [if_pos hij, h i j hij]
    · rw [if_neg hij]
      by_cases hji : j < i
      · rw [if_pos hji, h j i hji, neg_zero]
      · rw [if_neg hji]

/-- Retraction and projection have the same kernel.

\(\ker P_b=\ker Q_b\).

Source: derived here. -/
theorem ker_twoTensorRetraction :
    LinearMap.ker (twoTensorRetraction R b) =
      LinearMap.ker (twoTensorProjection R b) := by
  ext t
  change twoTensorRetraction R b t = 0 ↔
    twoTensorUnshuffle R M (twoTensorRetraction R b t) = 0
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply twoTensorUnshuffle_injective R b
    simpa only [map_zero] using h

/-- Every tensor is the sum of its projected image part and its complementary part.

\(t=Q_b t+(t-Q_b t)\).

Source: derived here. -/
theorem twoTensor_decomposition (t : M ⊗[R] M) :
    t = twoTensorProjection R b t + (t - twoTensorProjection R b t) := by
  abel

/-- The complementary part of a tensor is annihilated by the ordered retraction.

\(P_b(t-Q_b t)=0\).

Source: derived here. -/
theorem twoTensorRetraction_sub_projection (t : M ⊗[R] M) :
    twoTensorRetraction R b (t - twoTensorProjection R b t) = 0 := by
  rw [map_sub]
  change twoTensorRetraction R b t - twoTensorRetraction R b
    (twoTensorUnshuffle R M (twoTensorRetraction R b t)) = 0
  rw [twoTensorRetraction_unshuffle, sub_self]

/-- A signed image tensor in the complementary kernel is zero.

\(t\in\operatorname{im}\delta,\ P_b t=0\Longrightarrow t=0\).

Source: derived here. -/
theorem twoTensor_image_inter_kernel {t : M ⊗[R] M}
    (ht : t ∈ LinearMap.range (twoTensorUnshuffle R M))
    (hk : t ∈ LinearMap.ker (twoTensorRetraction R b)) : t = 0 := by
  obtain ⟨a, rfl⟩ := ht
  change twoTensorRetraction R b (twoTensorUnshuffle R M a) = 0 at hk
  rw [twoTensorRetraction_unshuffle] at hk
  rw [hk, map_zero]

end exteriorPower
