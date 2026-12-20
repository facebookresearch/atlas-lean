/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.Pharmacodynamics
public import Domains.Biology.Biophysics.CombinationIndex
public import Mathlib.Data.Fin.VecNotation

/-! # Loewe additivity for a sham combination -/

@[expose] public section

namespace WantedExt.Biology.LoeweShamCombinationWanted

open MathlibExt.Biology.Biophysics.Pharmacodynamics
open Domains.Biology.Biophysics.CombinationIndex

/-- **Loewe additivity for a sham combination.** Let $E_{\min} < E_{\max}$, $m > 0$ and
$\lambda > 0$. Both agents have the same Hill response
$f(C) = E_{\min} + (E_{\max} - E_{\min}) (C/m)^\lambda / (1 + (C/m)^\lambda)$
for $C \ge 0$, and inverse dose
$X(y) = m ((y - E_{\min}) / (E_{\max} - y))^{1/\lambda}$
for $E_{\min} < y < E_{\max}$, represented by `response` and `inverseConcentration`
with maximal increment $E_{\max} - E_{\min}$.

For $x_1, x_2 \ge 0$ with $x_1 + x_2 > 0$, the pooled response $f(x_1 + x_2)$ lies
strictly between $E_{\min}$ and $E_{\max}$ and is the unique effect in this interval
whose combination index is one, equivalently $x_1/X(y) + x_2/X(y) = 1$.
Thus the Loewe reference effect is the single-agent response at the pooled dose,
$E_{\min} + (E_{\max} - E_{\min}) ((x_1+x_2)/m)^\lambda /
(1 + ((x_1+x_2)/m)^\lambda)$.

Source: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy
in complex dose-response landscapes using an interaction potency model", Computational
and Structural Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (10)–(11),
the text following Equation (11) and Figure 1B, https://doi.org/10.1016/j.csbj.2015.09.001. -/
public theorem_wanted loeweAdditivity_shamCombination
    (Emin Emax m lambda x1 x2 : ℝ)
    (hRange : Emin < Emax) (hm : 0 < m) (hLambda : 0 < lambda)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hPooled : 0 < x1 + x2) :
    let f := response Emin (Emax - Emin) m lambda
    let X := inverseConcentration Emin (Emax - Emin) m lambda
    let x : Fin 2 → ℝ := ![x1, x2]
    (∀ C : ℝ, 0 ≤ C →
      f C = Emin + (Emax - Emin) * ((C / m) ^ lambda / (1 + (C / m) ^ lambda))) ∧
    (∀ y ∈ Set.Ioo Emin Emax,
      X y = m * ((y - Emin) / (Emax - y)) ^ (1 / lambda)) ∧
    f (x1 + x2) ∈ Set.Ioo Emin Emax ∧
    combinationIndex (fun _ => X) x (f (x1 + x2)) = 1 ∧
    (∀ y ∈ Set.Ioo Emin Emax,
      combinationIndex (fun _ => X) x y = 1 ↔ y = f (x1 + x2))

end WantedExt.Biology.LoeweShamCombinationWanted
