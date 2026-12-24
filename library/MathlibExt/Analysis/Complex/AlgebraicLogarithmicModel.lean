/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace WantedExt.Combinatorics.AlgebraicLogarithmicModelWanted

open Classical in
/-- **Algebraic and logarithmic model functions.** For complex parameters `a` and `b`,
the model on `ℂ ∖ [1, ∞)` is
`M(w) = exp (-a * Log (1 - w)) * exp (b * Log (H(w)))`, where
`L(w) = -Log (1 - w)` and `H(w) = L(w) / w` for `w ≠ 0`, with `H(0) = 1`.
Both logarithms are principal complex logarithms, and the power factor at the origin is `1`.
The domain is represented by `1 - w ∈ Complex.slitPlane`.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed.,
Cambridge University Press, 2009, §VI.2, Theorem VI.2 and footnote 3, p. 385;
§VI.4, Eq. (29), p. 393, <https://ac.cs.princeton.edu/home/AC.pdf>. -/
public noncomputable def algebraicLogarithmicModel (a b : ℂ) :
    let L : ℂ → ℂ := fun w => -Complex.log (1 - w)
    let H : ℂ → ℂ := fun w => if w = 0 then 1 else L w / w
    {M : {w : ℂ // 1 - w ∈ Complex.slitPlane} → ℂ //
      ∀ w, M w = Complex.exp (-a * Complex.log (1 - w.val)) *
        Complex.exp (b * Complex.log (H w.val))} :=
  ⟨fun w => Complex.exp (-a * Complex.log (1 - w.val)) *
      Complex.exp (b * Complex.log (if w.val = 0 then 1 else -Complex.log (1 - w.val) / w.val)),
    fun _ => rfl⟩

end WantedExt.Combinatorics.AlgebraicLogarithmicModelWanted
