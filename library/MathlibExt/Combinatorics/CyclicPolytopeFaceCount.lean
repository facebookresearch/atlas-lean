/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/UpperBoundSimplicialSpheres.lean` (leanprover/lean-eval,
revision 38361be884302c7edce1908c4aef8296eb2cb27e), for the definitions `cyclicH` and
`cyclicPolytopeFaceCount`.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison (lean-eval submissions).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Changes made: rewrote the docstrings, and moved the definitions into this module in the
`MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted` namespace.
-/

module

public import Mathlib.Data.Nat.Choose.Sum

/-!
# Face numbers of cyclic polytopes

The h-vector entries and the face numbers of the cyclic polytope `C(n, d)`, used by the upper bound
statements for simplicial spheres and polytopes
(`WantedExt/Combinatorics/UpperBoundSimplicialSpheresWanted.lean` and
`MathlibExt/Geometry/Polytope/FaceNumbersUpperBoundTheorem.lean`). They keep the namespace of the
first.

Source: P. McMullen, "The maximum numbers of faces of a convex polytope", Mathematika 17 (1970),
179–184; R. P. Stanley, "The upper bound conjecture and Cohen–Macaulay rings", Studies in Appl.
Math. 54 (1975), 135–142 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted
namespace Combinatorics
namespace UpperBoundSimplicialSpheresProblem

/-- **h-vector of the cyclic polytope.** For natural numbers $n$, $d$ and $j$, let
$m = \min(j, d - j)$; the value is $\binom{n - d - 1 + m}{m}$, where subtraction is truncated
at $0$. For $n \ge d + 1$ and $j \le d$ this is the entry $h_j$ of the h-vector of the cyclic
polytope $C(n, d)$, namely $h_j = \binom{n-d-1+j}{j}$ for $j \le d/2$ and $h_j = h_{d-j}$
otherwise. For $j > d$ the value is $1$. -/
def cyclicH (n d j : ℕ) : ℕ :=
  Nat.choose (n - d - 1 + min j (d - j)) (min j (d - j))

/-- **Face numbers of the cyclic polytope.** For natural numbers $n$, $d$ and $k$, the value is
$$
\sum_{j=0}^{k+1} \binom{d-j}{k+1-j} \binom{n-d-1+m_j}{m_j}, \qquad m_j = \min(j, d-j),
$$
where subtraction is truncated at $0$. The second binomial coefficient is the cyclic polytope
h-vector entry $h_j$, so for $k < d$ and $n \ge d + 1$ this sum is the inverse h-to-f transform
of the h-vector of the cyclic polytope $C(n, d)$, that is, the number of $k$-dimensional faces
of $C(n, d)$. -/
def cyclicPolytopeFaceCount (n d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 2),
    Nat.choose (d - j) (k + 1 - j) * cyclicH n d j

end UpperBoundSimplicialSpheresProblem
end Combinatorics
end MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted
