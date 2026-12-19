/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Basic

@[expose] public section

namespace WantedExt.Analysis.InhomogeneousSobolevCapacityWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E MemSobolevWk IsWeakDeriv)

/-- **Inhomogeneous Sobolev capacity.** Fix $1<p<\infty$ and a set $E\subseteq\mathbb R^n$.
A real function $u\in W^{1,p}(\mathbb R^n)$ is admissible for $E$ when some open set
$O\supseteq E$ has $u\ge 1$ Lebesgue-almost everywhere on $O$. The energy of $u$ is
$\mathcal E_p(u)=\int_{\mathbb R^n}(|u(x)|^p+|\nabla u(x)|^p)\,dx$, where $\nabla u$ is
the weak gradient. The inhomogeneous Sobolev $p$-capacity of $E$ is
$\operatorname{cap}_p(E)=\inf\{\mathcal E_p(u):u\text{ is admissible for }E\}\in[0,\infty]$,
with value $+\infty$ when no admissible function exists.
Here $p$ is a real number with $1<p$, hence finite.

Source: Juha Kinnunen, Sobolev Spaces, §4.1, “Sobolev capacity”, Department of Mathematics,
Aalto University, 2026, Definition 4.1, printed p. 92
(https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). -/
def_wanted inhomogeneousSobolevCapacity (n : ℕ) (p : ℝ) (_hp : 1 < p)
    (S : Set (E n)) :
    {c : ℝ≥0∞ // c = sInf {e : ℝ≥0∞ | ∃ u : E n → ℝ, ∃ v : Fin n → E n → ℝ,
      MemSobolevWk 1 (ENNReal.ofReal p) u ∧
      (∃ O : Set (E n), IsOpen O ∧ S ⊆ O ∧ ∀ᵐ x ∂(volume.restrict O), 1 ≤ u x) ∧
      (∀ i, IsWeakDeriv u (v i) (Pi.single i 1)) ∧
      e = ∫⁻ x, ENNReal.ofReal (|u x| ^ p + ‖WithLp.toLp 2 (fun i => v i x)‖ ^ p)
        ∂volume}}

end WantedExt.Analysis.InhomogeneousSobolevCapacityWanted
