/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import MathlibExt.MeasureTheory.Constructions.Polish.Semianalytic

/-!
# Sums of upper semianalytic functions

Strict superlevel sets on an analytic domain are viewed in the ambient Polish space.
-/

open MeasureTheory Set

namespace UpperSums

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

private theorem upperSemianalytic_add {D : Set X} {hD : AnalyticSet D} (f g : D → ℝ)
    (hf : UpperSemianalytic hD (fun x => ↑(f x))) (hg : UpperSemianalytic hD (fun x => ↑(g x))) :
    UpperSemianalytic hD (fun x => ↑(f x + g x)) := by
  intro c
  have hcut : {x : D | (c : EReal) < ↑(f x + g x)} =
      ⋃ r : ℚ, {x : D | ((r : ℝ) : EReal) < ↑(f x)} ∩
        {x : D | ((c - r : ℝ) : EReal) < ↑(g x)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, EReal.coe_lt_coe_iff]
    constructor
    · intro h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr h)
      exact ⟨r, hr', sub_lt_comm.mp hr⟩
    · rintro ⟨r, hr, hr'⟩
      exact sub_lt_iff_lt_add.mp ((sub_lt_comm.mp hr').trans hr)
  rw [hcut, image_iUnion]
  refine AnalyticSet.iUnion fun r => ?_
  rw [image_inter Subtype.val_injective, inter_eq_iInter]
  apply AnalyticSet.iInter
  rintro (_ | _)
  · exact hg (c - r)
  · exact hf r

/-- **Sums of upper semianalytic functions.** Let $X$ be a Polish space with its Borel
σ-algebra and let $D \subseteq X$ be analytic. Every Borel-measurable function $X \to \mathbb R$
is upper semianalytic on $X$, by `MeasurableSet.subtype_image` and `MeasurableSet.analyticSet`.
If $f,g : D \to \mathbb R$ are upper semianalytic, then so is their pointwise sum. In both
statements, upper semianalyticity means that each strict superlevel set is analytic in $X$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978, republished by Athena Scientific, 1996, §7.7, before Definition 7.21 for
measurable functions and Lemma 7.30(4), first part and proof, pp. 178–179, for the lower
semianalytic version with extended real values (not read; unverified)

Source: [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*
(§1.1, measurable functions on a Polish space)][bouchard2015arbitrage] (not read; unverified)

Source: [The Mathlib Community, *Mathlib* (v4.36.0,
Mathlib.MeasureTheory.Constructions.Polish.Basic: MeasurableSet.analyticSet,
MeasureTheory.AnalyticSet.iUnion and
MeasureTheory.AnalyticSet.iInter)][mathlib-v4-36-0] (not read; unverified) -/
public theorem both [MeasurableSpace X] [BorelSpace X] (D : Set X) (hD : AnalyticSet D) :
    (∀ b : X → ℝ, Measurable b → UpperSemianalytic
      (MeasurableSet.univ.analyticSet : AnalyticSet (univ : Set X)) (fun x => ↑(b x.val))) ∧
    (∀ f g : D → ℝ, UpperSemianalytic hD (fun x => ↑(f x)) →
      UpperSemianalytic hD (fun x => ↑(g x)) → UpperSemianalytic hD (fun x => ↑(f x + g x))) := by
  refine ⟨?_, upperSemianalytic_add (hD := hD)⟩
  intro b hb c
  exact (MeasurableSet.univ.subtype_image
    ((hb.comp measurable_subtype_coe).coe_real_ereal measurableSet_Ioi)).analyticSet

end UpperSums
