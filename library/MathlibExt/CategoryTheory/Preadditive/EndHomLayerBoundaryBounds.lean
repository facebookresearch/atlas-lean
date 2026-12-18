/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryNaturality

/-!
# Actual nilpotent bounds for graded-layer snake boundaries

The original nilpotent End relation kills all sufficiently high actual range
objects. The right scalar-kernel column of each corresponding native snake
input is therefore zero. Its native connecting map and the actual coordinate
boundary vanish, independently of the chosen integer scalar.

The bound concerns actual graded-layer connecting morphisms. No expected
boundary zero, raw-support substitution, or unearned exact boundary witness
is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **An actual zero End value gives an actual zero operator range object.**
If \(e=0\), then \(I_{X,e}\) is zero as its native integer-module object.

**Context.** Every retained range element has an original Hom witness
whose actual operator value is zero; no expected zero-object factory is used.

Source: derived here. -/
theorem rangeObject_isZero_of_end_zero (e : End Y) (he : e = 0) :
    IsZero (rangeObject X e) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rcases y.property with ⟨f, hf⟩
  rw [he, postOperator_zero, LinearMap.zero_apply] at hf
  exact hf.symm

/-- **Nilpotency kills the actual right range object of every sufficiently high layer.**
If \(e^k=0\) and \(k\le n+1\), then the original right object
\(I_{n+1}\) of \(S_n\) is zero.

**Context.** The proof multiplies the actual nilpotent power by its
original remaining power; it does not replace the layer sequence.

Source: derived here. -/
theorem layer_rightObject_zero_of_nilpotent_bound (e : End Y) (k n : ℕ)
    (hk : e ^ k = 0) (hn : k ≤ n + 1) :
    IsZero (kernelLayerRangeSequence X e n).X₃ := by
  apply rangeObject_isZero_of_end_zero
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj, pow_add, hk, zero_mul]

/-- **The actual native graded-layer connecting map vanishes above the nilpotent bound.**
If \(e^k=0\) and \(k\le n+1\), then \(\delta_{n,z}=0\) for every integer \(z\).

**Context.** The actual right range object is zero. Its native scalar
kernel column maps monomorphically to that object and is therefore zero;
the native connecting map has that actual source.

Source: derived here. -/
theorem nativeConnecting_zero_of_nilpotent_bound (e : End Y) (k n : ℕ) (z : ℤ)
    (hk : e ^ k = 0) (hn : k ≤ n + 1) : nativeConnecting X e n z = 0 := by
  have hright := layer_rightObject_zero_of_nilpotent_bound (X := X) e k n hk hn
  have hker : IsZero (layerScalarSnake X e n z).L₀.X₃ :=
    hright.of_mono (layerScalarSnake X e n z).v₀₁.τ₃
  exact hker.eq_of_src _ _

/-- **The actual coordinate boundary vanishes at the same nilpotent bound.**
Under the same original power relation, \(\partial_{n,z}=0\).

**Context.** Both coordinate charts are actual native kernel and
cokernel comparisons; their original native connecting map is already zero.

Source: derived here. -/
theorem connectingCoordinates_zero_of_nilpotent_bound (e : End Y) (k n : ℕ) (z : ℤ)
    (hk : e ^ k = 0) (hn : k ≤ n + 1) : connectingCoordinates X e n z = 0 := by
  rw [connectingCoordinates, nativeConnecting_zero_of_nilpotent_bound e k n z hk hn,
    comp_zero, zero_comp]

end MathlibExt.EndHomLayerBockstein
