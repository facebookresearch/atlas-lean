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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Analysis.SobolevCapacityWanted

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
open scoped ENNReal

/-- **Capacity of an open set after null deletion.** Let $1<p<\infty$.
For every open $G\subseteq\mathbb{R}^n$ and every Lebesgue-null
$E\subseteq\mathbb{R}^n$, $\operatorname{cap}_p(G\setminus E)=\operatorname{cap}_p(G)$.
Here $\operatorname{cap}_p(A)$ is the infimum of
$\int_{\mathbb{R}^n} (|w|^p+|\nabla w|^p)\,dx$ over
$w\in W^{1,p}(\mathbb{R}^n)$ satisfying $w\geq 1$ Lebesgue-almost everywhere
on some open neighborhood of $A$. The weak gradient belongs to
$L^p(\mathbb{R}^n;\mathbb{R}^n)$ and has Euclidean length; the empty infimum is $+\infty$.

Source: Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026,
[§4.3, Remark 4.26, printed p. 108](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111),
with the capacity convention of
[§4.1, Definition 4.1, printed p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). -/
theorem_wanted capacity_diff_null_of_isOpen
    (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp_top : p < ⊤)
    (G E : Set (Fin n → ℝ)) (hG : IsOpen G)
    (hE : volume E = 0) :
    let cap : Set (Fin n → ℝ) → ℝ≥0∞ := fun A =>
      sInf {c | ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ)
          (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        MemSobolevWk 1 p w ∧ MemLp g p volume ∧
        (∀ i : Fin n, IsWeakDeriv w (fun x => g x i) (Pi.single i 1)) ∧
        (∃ U : Set (Fin n → ℝ), IsOpen U ∧ A ⊆ U ∧
          ∀ᵐ x ∂volume, x ∈ U → 1 ≤ w (WithLp.toLp 2 x)) ∧
        c = ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal (|w (WithLp.toLp 2 x)| ^ p.toReal +
            ‖g (WithLp.toLp 2 x)‖ ^ p.toReal) ∂volume}
    cap (G \ E) = cap G

end WantedExt.Analysis.SobolevCapacityWanted
