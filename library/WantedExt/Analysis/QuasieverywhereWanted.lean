/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Quasieverywhere with respect to Sobolev capacity
-/

@[expose] public section

namespace WantedExt.Analysis.QuasieverywhereWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E MemSobolevWk IsWeakDeriv)

/-- **Quasieverywhere with respect to Sobolev capacity.** Let $1 < p < \infty$ and
$n \in \mathbb{N}$. The predicate on properties $P$ of points of $\mathbb{R}^n$ is defined by
$$P\text{ holds }p\text{-quasieverywhere}
\quad\Longleftrightarrow\quad
\exists N \subseteq \mathbb{R}^n,\quad \operatorname{cap}_p(N)=0
\text{ and }P(x)\text{ for every }x\notin N.$$
Here the inhomogeneous Sobolev capacity is
$$\operatorname{cap}_p(A)=\inf\left\{
\int_{\mathbb{R}^n} (|w|^p+|\nabla w|^p)\,dx:
 w\in W^{1,p}(\mathbb{R}^n),\quad
 w\geq 1\text{ Lebesgue-almost everywhere on an open set }U\supseteq A
\right\}.$$
The weak gradient is an $L^p$ vector field whose components are the first weak partial
derivatives of $w$; its length is the Euclidean norm. The integral is the nonnegative
Lebesgue integral, and an empty infimum is $+\infty$.

Source: [Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University,
2026 (§4.3, Definition 4.21, printed p. 105; capacity convention in §4.1, Definition 4.1,
printed p. 92)](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf). -/
def_wanted quasieverywhere (n : ℕ) (p : ℝ) (_hp : 1 < p) :
    let capacity : Set (E n) → ℝ≥0∞ := fun A =>
      ⨅ (w : E n → ℝ) (g : E n → E n)
        (_hw : MemSobolevWk 1 (ENNReal.ofReal p) w)
        (_hg : MemLp g (ENNReal.ofReal p) volume)
        (_hweak : ∀ i : Fin n, IsWeakDeriv w (fun x => g x i) (Pi.single i 1))
        (U : Set (E n)) (_hU : IsOpen U) (_hAU : A ⊆ U)
        (_hwU : ∀ᵐ x ∂volume, x ∈ U → 1 ≤ w x),
        ∫⁻ x, ENNReal.ofReal (|w x| ^ p + ‖g x‖ ^ p) ∂volume
    { Q : (E n → Prop) → Prop //
      ∀ P : E n → Prop, Q P ↔
        ∃ N : Set (E n), capacity N = 0 ∧ ∀ x, x ∉ N → P x }

end WantedExt.Analysis.QuasieverywhereWanted
