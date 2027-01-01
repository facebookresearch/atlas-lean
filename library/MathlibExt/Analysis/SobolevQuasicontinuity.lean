/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
noncomputable def sobolevQuasicontinuity (n : ℕ) (p : ℝ) (_hp : 1 < p) :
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
          Continuous (fun x : {x : E n // x ∉ G} => (u x.1).toReal)} := by
  intro capacity
  exact ⟨fun u => ∀ ε : ℝ, 0 < ε → ∃ G : Set (E n),
      IsOpen G ∧ capacity G < ENNReal.ofReal ε ∧
      (∀ x : E n, x ∉ G → u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
      Continuous (fun x : {x : E n // x ∉ G} => (u x.1).toReal), fun _ => Iff.rfl⟩

variable {n : ℕ} {p : ℝ} (hp : 1 < p)

/-- For $1 < p < \infty$, every continuous real-valued function on $\mathbb{R}^n$ is
$p$-quasicontinuous when viewed as an extended-real function. -/
theorem sobolevQuasicontinuity_of_continuous {f : E n → ℝ} (hf : Continuous f) :
    (sobolevQuasicontinuity n p hp).val (fun x => f x) := by
  apply ((sobolevQuasicontinuity n p hp).property _).mpr
  intro ε hε
  refine ⟨∅, isOpen_empty, ?_, fun _ _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    hf.comp continuous_subtype_val⟩
  have hzero (m : Fin n → ℕ) : IsWeakDeriv 0 0 m := by
    intro φ _ _
    simp
  have hw : MemSobolevWk 1 (ENNReal.ofReal p) (0 : E n → ℝ) :=
    ⟨locallyIntegrable_zero, fun m _ => ⟨0, hzero m, MemLp.zero⟩⟩
  refine iInf_lt_iff.mpr ⟨⟨0, hw, ∅, isOpen_empty, Set.empty_subset _, by simp⟩, ?_⟩
  refine iInf_lt_iff.mpr ⟨⟨0, MemLp.zero, fun _ => hzero _⟩, ?_⟩
  simpa [Real.zero_rpow (zero_lt_one.trans hp).ne'] using ENNReal.ofReal_pos.mpr hε

/-- For $1 < p < \infty$, a $p$-quasicontinuous extended-real function on $\mathbb{R}^n$
is finite Lebesgue-almost everywhere. -/
theorem ae_finite_of_sobolevQuasicontinuity {u : E n → EReal}
    (hu : (sobolevQuasicontinuity n p hp).val u) :
    ∀ᵐ x ∂volume, u x ≠ ⊥ ∧ u x ≠ ⊤ := by
  rw [ae_iff]
  by_contra h
  obtain ⟨ε, _, hε, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr h)
  obtain ⟨G, hG, hcap, hfin, _⟩ :=
    ((sobolevQuasicontinuity n p hp).property u).mp hu ε (ENNReal.ofReal_pos.mp hε)
  have hsub : {x | ¬ (u x ≠ ⊥ ∧ u x ≠ ⊤)} ⊆ G := by
    intro x hx
    by_contra hxG
    exact hx (hfin x hxG)
  refine (hcap.trans (hlt.trans_le (measure_mono hsub))).not_ge ?_
  -- Every admissible energy dominates the volume of the exceptional set.
  refine le_iInf fun w => le_iInf fun g => ?_
  obtain ⟨V, _, hGV, hw⟩ := w.property.2
  rw [← lintegral_indicator_one hG.measurableSet]
  apply lintegral_mono_ae
  filter_upwards [hw] with x hx
  by_cases hxG : x ∈ G
  · rw [Set.indicator_of_mem hxG]
    exact ENNReal.one_le_ofReal.mpr <|
      (Real.one_le_rpow ((hx (hGV hxG)).trans (le_abs_self _)) (zero_lt_one.trans hp).le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · rw [Set.indicator_of_notMem hxG]
    exact zero_le

end WantedExt.Analysis.SobolevQuasicontinuityWanted
