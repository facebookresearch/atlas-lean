/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Separate concavity of rectangular blow-up rank

The rank function takes the maximum over sums of Kronecker products $X_i \otimes T_i$, with
$p \times q$ matrices $T_i$ ranging independently. The row and column indices are
`Fin n × Fin p` and `Fin n × Fin q`; the rank is zero if either index type is empty.
-/

open scoped Kronecker

namespace Matrix

@[expose] public noncomputable def rectangularBlowupRank {K : Type*} [Field K] {n m : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) K) (p q : ℕ) : ℕ :=
  sSup (Set.range fun T : Fin m → Matrix (Fin p) (Fin q) K =>
    Matrix.rank (∑ i, X i ⊗ₖ T i))

/-- Derksen and Makam's separate concavity claim: fix a tuple of $m$ square matrices $X_i$ of
size $n$ over an infinite field, with $n,m > 0$. Let $r(p,q)$ be the largest rank of a block
matrix with $(j,k)$ block $\sum_i (X_i)_{jk} T_i$, as the $p \times q$ matrices $T_i$ vary.
Use rank zero when $p=0$ or $q=0$. For all $p,q \ge 0$,
$r(p,q)+r(p,q+2) \le 2r(p,q+1)$ and $r(p,q)+r(p+2,q) \le 2r(p+1,q)$.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, Definition 2.5, Remark 2.6 and Lemma 2.7(3)–(4), p. 5; Corollary 2.8,
p. 6)][derksen-makam2017-degree-bounds] (not read; unverified). -/
public theorem_wanted rectangularBlowupRank_concave {K : Type*} [Field K] [Infinite K] {n m : ℕ}
    (_hn : 0 < n) (_hm : 0 < m) (X : Fin m → Matrix (Fin n) (Fin n) K) (p q : ℕ) :
    let r := rectangularBlowupRank X
    r p q + r p (q + 2) ≤ 2 * r p (q + 1) ∧
      r p q + r (p + 2) q ≤ 2 * r (p + 1) q

end Matrix
