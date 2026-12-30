/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawLogic

/-!
# Polynomial comparisons at the corners of boxes

Apply the natural number comparisons in `PolyRaw` separately to
the coordinates. The resulting operations suffice to form each
corner of an intersection and check its relation to the other.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

namespace RawTest

variable {A : Type} [BitstringEncoding A] {f g : A → ℕ}

/-- Equality of two raw polynomial naturals, by `PolyRaw.natEq`. -/
theorem eqNat (hf : PolyRaw f) (hg : PolyRaw g) : RawTest (fun a => f a = g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

/-- Strict order of two raw polynomial naturals, by `PolyRaw.natLt`. -/
theorem ltNat (hf : PolyRaw f) (hg : PolyRaw g) : RawTest (fun a => f a < g a) :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

/-- Weak order of two raw polynomial naturals by negating `RawTest.ltNat`. -/
theorem leNat (hf : PolyRaw f) (hg : PolyRaw g) : RawTest (fun a => f a ≤ g a) :=
  (ltNat hg hf).neg.congr fun _ => not_lt

variable {x y : A → ℕ × ℕ}

/-- Equality of two raw polynomial pairs of naturals. -/
theorem eqPair (hx : PolyRaw x) (hy : PolyRaw y) : RawTest (fun a => x a = y a) :=
  ((eqNat (hx.comp PolyRaw.fst) (hy.comp PolyRaw.fst)).both
    (eqNat (hx.comp PolyRaw.snd) (hy.comp PolyRaw.snd))).congr fun _ => Prod.ext_iff.symm

/-- Product order of two raw polynomial pairs of naturals. -/
theorem lePair (hx : PolyRaw x) (hy : PolyRaw y) : RawTest (fun a => x a ≤ y a) :=
  (leNat (hx.comp PolyRaw.fst) (hy.comp PolyRaw.fst)).both
    (leNat (hx.comp PolyRaw.snd) (hy.comp PolyRaw.snd))

/-- Lower corner formed from two raw polynomial pairs of naturals. -/
theorem lower (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => x a ⊓ y a) := by
  have low {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun a => min (f a) (g a)) :=
    ((leNat hf hg).branch hf hg).congr fun _ => min_def _ _ |>.symm
  exact (low (hx.comp PolyRaw.fst) (hy.comp PolyRaw.fst)).pair
    (low (hx.comp PolyRaw.snd) (hy.comp PolyRaw.snd))

/-- Upper corner formed from two raw polynomial pairs of naturals. -/
theorem upper (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => x a ⊔ y a) := by
  have high {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun a => max (f a) (g a)) :=
    ((leNat hf hg).branch hg hf).congr fun _ => max_def _ _ |>.symm
  exact (high (hx.comp PolyRaw.fst) (hy.comp PolyRaw.fst)).pair
    (high (hx.comp PolyRaw.snd) (hy.comp PolyRaw.snd))

end RawTest

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
