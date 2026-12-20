/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.GaussianSplitResidueMaps

-- The two factors stay distinct for any choice of the root.
example {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (r : ℤ) (hr : (r : ZMod p)^2 = -1) :
    Ideal.span ({(p : GaussianInt),(r : GaussianInt)-Zsqrtd.sqrtd} : Set GaussianInt) ≠
    Ideal.span ({(p : GaussianInt),(r : GaussianInt)+Zsqrtd.sqrtd} : Set GaussianInt) :=
  (GaussianInt.split_ideals_of_root_neg_one hp r hr).2.2.1
