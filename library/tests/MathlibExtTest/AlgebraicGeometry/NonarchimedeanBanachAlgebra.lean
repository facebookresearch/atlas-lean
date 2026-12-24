/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NonarchimedeanBanachAlgebra

open WantedExt.AlgebraicGeometry.NonarchimedeanBanachAlgebraWanted

-- A contractive homomorphism, in the sense of the bundle, is one that does not increase norms.
example (k : Type) [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
    (A B : Type) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (normA : A → ℝ) (normB : B → ℝ)
    (hA : BanachNormConds k A normA) (hB : BanachNormConds k B normB)
    (φ : A →ₐ[k] B) :
    (nonarchimedean_banach_algebra k).1.IsContractive A B normA normB hA hB φ ↔
      ∀ f : A, normB (φ f) ≤ normA f :=
  (nonarchimedean_banach_algebra k).2.2.2.1 A B normA normB hA hB φ

-- A Banach norm of the bundle is exactly a norm satisfying `BanachNormConds`.
example (k : Type) [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
    (A : Type) [CommRing A] [Algebra k A] (norm : A → ℝ) :
    (nonarchimedean_banach_algebra k).1.BanachNorm A norm ↔ BanachNormConds k A norm :=
  (nonarchimedean_banach_algebra k).2.1 A norm

-- A contractive homomorphism is bounded, with constant `1`.
example (k : Type) [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
    (A B : Type) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (normA : A → ℝ) (normB : B → ℝ)
    (hA : BanachNormConds k A normA) (hB : BanachNormConds k B normB)
    (φ : A →ₐ[k] B)
    (h : (nonarchimedean_banach_algebra k).1.IsContractive A B normA normB hA hB φ) :
    (nonarchimedean_banach_algebra k).1.IsBounded A B normA normB hA hB φ := by
  rw [(nonarchimedean_banach_algebra k).2.2.1 A B normA normB hA hB φ]
  rw [(nonarchimedean_banach_algebra k).2.2.2.1 A B normA normB hA hB φ] at h
  exact ⟨1, one_pos, fun f ↦ by simpa using h f⟩
