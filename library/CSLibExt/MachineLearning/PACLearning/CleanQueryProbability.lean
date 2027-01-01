/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Recovering a clean query probability from noisy labels -/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory ProbabilityTheory Set

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure X} {x : Ω → X} {e : Ω → Bool}

private lemma measureReal_ite_of_indepFun (hx : MeasurePreserving x μ D) (he : Measurable e)
    (hi : IndepFun x e μ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real {ω | if e ω then x ω ∈ B else x ω ∈ A} =
      D.real A * (1 - μ.real (e ⁻¹' {true})) + D.real B * μ.real (e ⁻¹' {true}) := by
  have split : {ω | if e ω then x ω ∈ B else x ω ∈ A} =
      (x ⁻¹' A ∩ e ⁻¹' {true}ᶜ) ∪ (x ⁻¹' B ∩ e ⁻¹' {true}) := by
    ext ω
    cases h : e ω <;> simp [h]
  have hd : Disjoint (x ⁻¹' A ∩ e ⁻¹' {true}ᶜ) (x ⁻¹' B ∩ e ⁻¹' {true}) :=
    disjoint_left.mpr fun _ ha hb => ha.2 hb.2
  have hc : μ.real (e ⁻¹' {true}ᶜ) = 1 - μ.real (e ⁻¹' {true}) := by
    rw [preimage_compl, probReal_compl_eq_one_sub (he (measurableSet_singleton _))]
  rw [split, measureReal_union hd ((hx.measurable hB).inter (he (measurableSet_singleton _))),
    ← hc, ← hx.measureReal_preimage hA.nullMeasurableSet,
    ← hx.measureReal_preimage hB.nullMeasurableSet]
  simp only [measureReal_def, hi.measure_inter_preimage_eq_mul A _ hA
    (measurableSet_singleton true).compl, hi.measure_inter_preimage_eq_mul B _ hB
    (measurableSet_singleton true), ENNReal.toReal_mul]

/-- **Recovering a clean query probability from noisy labels.** Let $x$ have law $D$ on a
nonempty measurable space $X$. Let $f : X \to \{0,1\}$ be a measurable target and
$\chi : X \times \{0,1\} \to \{0,1\}$ a measurable test. Flip $f(x)$ when a measurable bit
$e$, independent of $x$, is true, with probability $0 \le \eta < 1/2$. Write $Y$ for the
resulting label and $Q = \Pr[\chi(x,Y)=1]$.

The first marginal of $(x,Y)$ is $D$. With $a = \Pr[\chi(x,0) \ne \chi(x,1)]$ and
$b = \Pr[\chi(x,0) = \chi(x,1) = 1]$ both taken under this marginal,

$$
\Pr[\chi(x,f(x))=1] = \frac{Q - \eta a - 2\eta b}{1 - 2\eta}.
$$

Source: M. Kearns, "Efficient Noise-Tolerant Learning from Statistical Queries", Journal of
the ACM 45(6) (November 1998), 983–1006, Section 5, Lemma 2, pp. 990–992, equation (4).
https://homepages.math.uic.edu/~lreyzin/papers/kearns98.pdf (not read; unverified). -/
public lemma recover_clean_query_probability [IsProbabilityMeasure D]
    {f : X → Bool} {χ : X × Bool → Bool} {η : ℝ} (hx : MeasurePreserving x μ D)
    (hf : Measurable f) (hχ : Measurable χ) (he : Measurable e) (hi : IndepFun x e μ)
    (hflip : μ.real (e ⁻¹' {true}) = η) (hη : η ∈ Ico 0 (1 / 2)) :
    let Y := fun ω => if e ω then !(f (x ω)) else f (x ω)
    let Q := μ.real {ω | χ (x ω, Y ω) = true}
    let a := D.real {z | χ (z, false) ≠ χ (z, true)}
    let b := D.real {z | χ (z, false) = true ∧ χ (z, true) = true}
    (μ.map fun ω => (x ω, Y ω)).fst = D ∧
      D.real {z | χ (z, f z) = true} = (Q - η * a - 2 * η * b) / (1 - 2 * η) := by
  intro Y Q a b
  have hnot : Measurable fun z => !(f z) := (measurable_of_finite Bool.not).comp hf
  have hY : Measurable Y := Measurable.ite (he (measurableSet_singleton true))
    (hnot.comp hx.measurable) (hf.comp hx.measurable)
  refine ⟨(Measure.fst_map_prodMk hx.measurable hY).trans hx.map_eq, ?_⟩
  let A := {z | χ (z, f z) = true}
  let B := {z | χ (z, !(f z)) = true}
  have hA : MeasurableSet A := (hχ.comp (measurable_id.prodMk hf)) (measurableSet_singleton _)
  have hB : MeasurableSet B := (hχ.comp (measurable_id.prodMk hnot)) (measurableSet_singleton _)
  have hQ : Q = D.real A * (1 - η) + D.real B * η := by
    rw [← hflip, ← measureReal_ite_of_indepFun hx he hi hA hB]
    unfold Q
    congr 1
    ext ω
    cases h : e ω <;> simp [h, Y, A, B]
  have hboth : D.real (A ∩ B) = b := by
    unfold b
    congr 1
    ext z
    cases h : f z <;> simp [A, B, h, and_comm]
  have hone : D.real ((A ∪ B) \ (A ∩ B)) = a := by
    unfold a
    congr 1
    ext z
    cases h : f z <;> cases h₀ : χ (z, false) <;> cases h₁ : χ (z, true) <;>
      simp [A, B, h, h₀, h₁]
  rw [measureReal_sdiff (show A ∩ B ⊆ A ∪ B from fun _ h => Or.inl h.1) (hA.inter hB)] at hone
  change D.real A = _
  rw [hQ, eq_div_iff (show 1 - 2 * η ≠ 0 by linarith [hη.2])]
  have hadd := measureReal_union_add_inter (μ := D) (s := A) hB
  linear_combination η * hadd - η * hone - 2 * η * hboth

end Cslib.MachineLearning.PACLearning
