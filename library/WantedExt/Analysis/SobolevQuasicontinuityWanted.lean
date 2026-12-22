/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Sobolev quasicontinuity
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem

namespace WantedExt.Analysis.SobolevQuasicontinuityWanted

/-- **Sobolev quasicontinuity.** Fix $1 < p < \infty$. A function
$u : \mathbb{R}^n \to [-\infty,+\infty]$ is $p$-quasicontinuous if, for every
$\varepsilon > 0$, there is an open set $G \subseteq \mathbb{R}^n$ with
$\operatorname{cap}_p(G) < \varepsilon$ such that $u$ is finite on
$\mathbb{R}^n \setminus G$ and its restriction there is continuous as a real-valued
function in the subspace topology.

The inhomogeneous Sobolev capacity is
$\operatorname{cap}_p(A) = \inf_w \int_{\mathbb{R}^n}
(|w|^p + |\nabla w|^p)\,dx$, over $w \in W^{1,p}(\mathbb{R}^n)$ that satisfy
$w \geq 1$ Lebesgue-almost everywhere on some open neighborhood of $A$.
Here $\nabla w$ is the weak gradient, its length is Euclidean, and an empty
infimum is $+\infty$. The exponent is real, so its finiteness is built into its domain.

Source: Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026,
[§4.3, Definition 4.23 and Remark 4.24, printed p. 107]
(https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110);
the capacity convention is [§4.1, Definition 4.1, printed p. 92]
(https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), and the
open-exceptional-set convention uses outer regularity, §4.1, Remark 4.5, printed p. 95. -/
def_wanted sobolevQuasicontinuity (n : ℕ) (p : ℝ) (_hp : 1 < p) :
    let capacity (A : Set (E n)) : ℝ≥0∞ :=
      ⨅ (w : {w : E n → ℝ //
          MemSobolevWk 1 (ENNReal.ofReal p) w ∧
          ∃ V : Set (E n), IsOpen V ∧ A ⊆ V ∧
            ∀ᵐ x ∂volume, x ∈ V → 1 ≤ w x})
        (g : {g : E n → E n //
          MemLp g (ENNReal.ofReal p) volume ∧
          ∀ i : Fin n, IsWeakDeriv w.1 (fun x => g x i) (Pi.single i 1)}),
        ∫⁻ x, ENNReal.ofReal (|w.1 x| ^ p + ‖g.1 x‖ ^ p) ∂volume
    {Q : (E n → EReal) → Prop //
      ∀ u : E n → EReal, Q u ↔
        ∀ ε : ℝ, 0 < ε → ∃ G : Set (E n),
          IsOpen G ∧ capacity G < ENNReal.ofReal ε ∧
          (∀ x : E n, x ∉ G → u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
          Continuous (fun x : {x : E n // x ∉ G} => (u x.1).toReal)}

end WantedExt.Analysis.SobolevQuasicontinuityWanted
