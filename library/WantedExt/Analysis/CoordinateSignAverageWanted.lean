/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Coordinate sign average of an outer product

Averaging the outer product of a vector of `ℝ^d` with itself over all sign changes of its
coordinates keeps the squares on the diagonal and cancels every entry off the diagonal.
-/

public section

namespace WantedExt.Analysis.CoordinateSignAverageWanted

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open scoped Matrix

/-- **Coordinate sign average of an outer product.** Let $d \ge 2$ be an integer, let
$v = (v_1, \ldots, v_d)$ be a vector of $\mathbb{R}^d$ with the Euclidean norm (`Rn d`), and let
$\mathcal{D}_d$ be the set of diagonal $d \times d$ matrices whose diagonal entries are chosen,
independently, from $\{-1, 1\}$. For all indices $i$ and $j$, the entry in row $i$ and
column $j$ of

$$2^{-d} \sum_{D \in \mathcal{D}_d} (Dv)(Dv)^T$$

is $v_i^2$ if $i = j$ and $0$ if $i \ne j$. Here $\mathcal{D}_d$ (`signDiagonals`) is the image
of the maps $s$ from `Fin d` to `Bool` under
$s \mapsto \operatorname{diag}(\varepsilon_1, \ldots, \varepsilon_d)$, with $\varepsilon_k = 1$
where $s$ is true and $\varepsilon_k = -1$ where it is false, which is the page's set of
diagonal matrices with entries $\pm 1$; $(Dv)(Dv)^T$ is the outer product (`Matrix.vecMulVec`) of
the vector $Dv$ with itself, and the indices $1, \ldots, d$ are those of `Fin d`. The hypothesis
$d \ge 2$ is kept because the page states the result for $d \ge 2$; the identity does not use it.

Source: as stated on the repository page `graph/roadmap/Analysis/potential-theory/`
`spherical-means-of-coordinate-products/coordinate-sign-average-of-an-outer-product.md`,
which credits J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, *Open and closed random
walks with fixed edgelengths in $\mathbb R^d$*, author version dated 4 June 2018, *Journal of
Physics A* **51** (2018), 434002, §4.4, proof of Proposition 15, p. 15, the entrywise computation
and the count of sign assignments immediately following it (not read; unverified). -/
public theorem_wanted coordinateSignAverage_vecMulVec {d : ℕ} (_hd : 2 ≤ d) (v : Rn d)
    (i j : Fin d) :
    let signDiagonals : Finset (Matrix (Fin d) (Fin d) ℝ) :=
      Finset.univ.image fun s : Fin d → Bool => Matrix.diagonal fun k => if s k then 1 else -1
    ((2 : ℝ) ^ d)⁻¹ • (∑ D ∈ signDiagonals, Matrix.vecMulVec (D *ᵥ ⇑v) (D *ᵥ ⇑v)) i j =
      if i = j then v i ^ 2 else 0

end WantedExt.Analysis.CoordinateSignAverageWanted
