/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.Bounds

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Bounds

open MetaMathlibExt.Complexity.KeyTheorems.Fagin Polynomial

-- For a quadratic certificate bound and a cubic running time, the time steps eventually cover
-- the running time and the listed constants lie below the number of vertices.
example : ∃ k1 n0 : ℕ, 1 ≤ k1 ∧ ∀ n, n0 ≤ n → 5 < n ∧
    (X ^ 3 : ℕ[X]).eval (2 * n.size + 1 + 3 * (n * n) + 1 +
      (X ^ 2 : ℕ[X]).eval (2 * n.size + 1 + 3 * (n * n))) ≤ n ^ k1 - 1 := by
  obtain ⟨k1, _k2, n0, hk1, _hk2, h⟩ := exists_params (X ^ 2) (X ^ 3) 0 [5]
  exact ⟨k1, n0, hk1, fun n hn => ⟨(h n hn).2.2.1 5 (by simp), (h n hn).2.2.2.1⟩⟩

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Bounds
