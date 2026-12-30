/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.WeakChain

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

example {n : ℕ} {i : Fin n} {Ω : Set (E n)} (hΩ : IsOpen Ω) {u v : E n → ℝ}
    (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω) (hw : IsWeakPartialDerivOn Ω i u v)
    (h : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ 1) (d : ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ 1) :
    IsWeakPartialDerivOn Ω i (fun x => u x * u x) (fun x => v x * u x + u x * v x) :=
  hw.mul_bounded hw hΩ hu hv hu hv zero_le_one zero_le_one h d
