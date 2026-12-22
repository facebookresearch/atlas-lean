/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/Chudnovsky.lean` (leanprover/lean-eval), at commit
38361be884302c7edce1908c4aef8296eb2cb27e, for the statement of `chudnovsky_formula_for_pi_inv`
(manifest `manifests/problems/chudnovsky_formula_for_pi_inv.toml`, rev 1, submitter Kim Morrison).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

lean-eval ships no `NOTICE` file. ATLAS converted the benchmark theorem into a wanted
declaration in the `MathlibExt.Analysis.ChudnovskyWanted` namespace. The statement moved from
`WantedExt/Analysis/ChudnovskyWanted.lean` when ATLAS added the proof.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.FrickeAtTauP
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.E2Value
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.FinalAlgebra

/-!
# Chudnovsky's formula for the reciprocal of π

`chudnovsky_formula_for_pi_inv`: Mathlib's `chudnovskySum`, the series
$$
\frac{12}{640320^{3/2}} \sum_{n \ge 0}
  \frac{(-1)^n (6n)!\,(13591409 + 545140134 n)}{(3n)!\,(n!)^3\,640320^{3n}},
$$
equals $1/\pi$.

The proof follows Guillera's method for Ramanujan-type series, applied to the Weber modular
polynomial of degree $41$, with the branch of the modular correspondence selected on the upper
half-plane. No complex multiplication theory is used: the singular value
$j\bigl((1 + i\sqrt{163})/2\bigr) = -640320^3$ is derived from the modular equation.

The supporting modules are in `MathlibExt.Analysis.Ramanujan.Chudnovsky`:
* `Series`: the coefficients $(6n)!/((3n)!\,(n!)^3)$, the generating function $F$ of radius
  $1/1728$, and `chudnovskySum` through $F$ and $F'$ at $w_0 = -1/640320^3$.
* `Schwarzian`, `KleinJ`, `Weber`: the Schwarzian derivative, Klein's $j$ with Ramanujan's
  derivative formulas and its Schwarzian equation, Weber's functions and Weber's identity
  $(\mathfrak f^{24} - 16)^3 = j\,\mathfrak f^{24}$.
* `Weber41`, `Weber41K`, `Transport`, `Weber41Cusp`, `WeberSchwarzian`, `ModularEquation`:
  Guillera's polynomial $P$ built from the Weber polynomial of degree $41$, an exact
  polynomial certificate that $P$ preserves the Schwarzian invariant, the cusp branch, and the
  modular equation $P(\mathfrak f(z)^2, \mathfrak f(41 z)^2) = 0$ on the upper half-plane.
* `Points`, `FixedPointNumerics`, `FixedPoint`: the fixed point $\tau^* = (81 + i\sqrt{163})/82$
  of the correspondence, numerical enclosures of the Weber values there, and
  $j(\tau') = -640320^3$ at $\tau' = (1 + i\sqrt{163})/2$.
* `BranchJets`, `TauPValues`, `E2Value`: the second derivative of the correspondence at the fixed
  point and, with the quasi-modular law of $E_2$, the value of $E_2(\tau')$.
* `Fricke`, `FrickeAtTauP`, `FinalAlgebra`: Fricke's identity $F(1/j)^2 = E_4$, its consequences
  at $\tau'$, and the final real algebra.

## References

* D. V. Chudnovsky and G. V. Chudnovsky, *Approximations and complex multiplication according
  to Ramanujan*, in *Ramanujan Revisited* (Academic Press, 1988).
* J. Guillera, *Proof of Chudnovskys' series for 1/π*, https://arxiv.org/abs/2003.06668.
* J. Guillera, *A method for proving Ramanujan series for 1/π*,
  https://arxiv.org/abs/1807.07394.
* L. Milla, *A detailed proof of the Chudnovsky formula with means of basic complex analysis*,
  https://arxiv.org/abs/1809.00533.
* A. V. Sutherland, tables of Weber modular polynomials,
  https://math.mit.edu/~drew/WeberModPolys.html.
-/

@[expose] public section

namespace MathlibExt.Analysis.ChudnovskyWanted.Analysis

open MathlibExt.Analysis.Ramanujan.Chudnovsky
open scoped Real

set_option linter.dupNamespace false in
/-- **Chudnovsky's formula.** $\dfrac{12}{640320^{3/2}} \sum_{n \ge 0}
\dfrac{(-1)^n (6n)!\,(13591409 + 545140134 n)}{(3n)!\,(n!)^3\,640320^{3n}} = \dfrac1\pi$. -/
theorem chudnovsky_formula_for_pi_inv : chudnovskySum = π⁻¹ := by
  rw [chudnovskySum_eq, w0_mul_deriv_chudnovskyF_w0, chudnovskyF_w0]
  exact final_algebra _ _ _ E4c_tauP_re_pos E6c_tauP_re_pos E6c_sq_tauP E2c_tauP_re

end MathlibExt.Analysis.ChudnovskyWanted.Analysis
