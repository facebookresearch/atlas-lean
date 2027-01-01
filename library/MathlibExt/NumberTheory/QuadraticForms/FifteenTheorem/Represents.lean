/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Conway–Schneeberger fifteen theorem: forms of integer matrices and the integers they represent

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): taken from leanprover/lean-eval
at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.NumberTheory.ConwaySchneebergerFifteen` — conway_schneeberger_fifteen (manifest
`manifests/problems/conway_schneeberger_fifteen.toml`, rev 1, submitter Kim Morrison, status
archived) — distributed under the Apache License, Version 2.0. lean-eval ships no `NOTICE` file.
Changes made: the definitions `evalQ` and `Represents` of that module are placed here, in the
`MathlibExt.NumberTheory.ConwaySchneebergerFifteenWanted` namespace, apart from the theorem, so
that the files of its proof can use them. The definitions are unchanged. Source: Conway–Schneeberger
1993 (unpublished, communicated by Conway in lectures); full proof M. Bhargava, 'On the
Conway–Schneeberger fifteen theorem', in *Quadratic Forms and their Applications* (Contemp. Math.
272, AMS 2000). Listed as §95 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The fifteen theorem: the form of an integer matrix and the integers it represents

The two definitions in which `conway_schneeberger_fifteen` is stated and proved.

* `evalQ Q x = ∑ i, ∑ j, Q i j * x i * x j`: the quadratic form of an integer matrix.
* `Represents Q m`: the form of `Q` takes the value `m`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ConwaySchneebergerFifteenWanted
namespace NumberTheory
namespace ConwaySchneebergerFifteenProblem

set_option linter.dupNamespace false in
/-- **Quadratic form of an integer matrix.** For an $n \times n$ matrix $Q$ with integer
entries, the quadratic form of $Q$ is the map $\mathbb{Z}^n \to \mathbb{Z}$ sending $x$ to
$Q(x) = \sum_{i,j} Q_{ij} x_i x_j$, where $i$ and $j$ range over $\{0, \dots, n-1\}$. No
symmetry of $Q$ is assumed. -/
def evalQ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, Q i j * x i * x j

set_option linter.dupNamespace false in
/-- **Integers represented by an integer-matrix quadratic form.** An $n \times n$ matrix $Q$
with integer entries represents an integer $m$ if $Q(x) = m$ for some $x \in \mathbb{Z}^n$,
where $Q(x) = \sum_{i,j} Q_{ij} x_i x_j$. -/
def Represents {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (m : ℤ) : Prop :=
  ∃ x : Fin n → ℤ, evalQ Q x = m

end ConwaySchneebergerFifteenProblem
end NumberTheory

end MathlibExt.NumberTheory.ConwaySchneebergerFifteenWanted
