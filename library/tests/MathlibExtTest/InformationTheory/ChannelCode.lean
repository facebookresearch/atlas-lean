/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ChannelCode

/-!
# Tests for codes with `M` messages

The examples check, for `InformationTheory.ChannelCode` and its joint law:
* the page's formula for the probability that $W = m$, $X \in A$, $Y \in B$ and $\hat W = \hat m$;
* the message is uniform on $[M]$ under the joint law, for a Markov channel;
* for a deterministic code with codewords $c_m = f(m)$ and decoding regions $D_m = g^{-1}(m)$,
  the probability that $W = m$ and $\hat W = m$ is $P_{Y \mid X}(D_m \mid c_m) / M$;
* with no messages, the joint law is the zero measure;
* for the zero kernel, which is s-finite but not a Markov kernel, the joint law is the zero measure.
-/

open MeasureTheory ProbabilityTheory _root_.InformationTheory

namespace MathlibExtTest.InformationTheory.ChannelCode

variable {M : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The page's formula: the probability that $W = m$, $X \in A$, $Y \in B$ and $\hat W = \hat m$
is $\frac 1M \int_A \int_B g(\{\hat m\} \mid y) \, P_{Y \mid X}(dy \mid x) \, f(dx \mid m)$. -/
example (c : ChannelCode M X Y) (P : Kernel X Y) [IsMarkovKernel P] (m : Fin M)
    (m' : Fin M ⊕ Unit) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    c.jointLaw P ({m} ×ˢ A ×ˢ B ×ˢ {m'}) =
      (M : ENNReal)⁻¹ * ∫⁻ x in A, ∫⁻ y in B, c.decoder y {m'} ∂(P x) ∂(c.encoder m) := by
  have hm' : MeasurableSet ({m'} : Set (Fin M ⊕ Unit)) :=
    measurableSet_sum_iff.2 ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
  rw [ChannelCode.jointLaw, Measure.compProd_apply_prod (measurableSet_singleton m)
    (hA.prod (hB.prod hm')), lintegral_singleton, Kernel.compProd_apply_prod hA (hB.prod hm')]
  simp_rw [Kernel.prodMkLeft_apply, Kernel.compProd_apply_prod hB hm', Kernel.prodMkLeft_apply]
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, mul_comm, one_div]

/-- For a Markov channel, the message $W$ is uniform on $[M]$ under the joint law. -/
example (c : ChannelCode M X Y) (P : Kernel X Y) [IsMarkovKernel P] :
    (c.jointLaw P).fst = uniformOn Set.univ := by
  rw [ChannelCode.jointLaw, Measure.fst_compProd]

/-- For a deterministic code with encoder $f$ and decoding map $g$, the probability that $W = m$
and $\hat W = m$ is the channel's mass of the decoding region $D_m = g^{-1}(m)$ at the codeword
$f(m)$, divided by $M$. -/
example (P : Kernel X Y) [IsMarkovKernel P] (f : Fin M → X) (g : Y → Fin M ⊕ Unit)
    (hg : Measurable g) (m : Fin M) :
    let c : ChannelCode M X Y :=
      ⟨Kernel.deterministic f (measurable_of_finite f), Kernel.deterministic g hg⟩
    c.jointLaw P ({m} ×ˢ Set.univ ×ˢ Set.univ ×ˢ {Sum.inl m}) =
      (M : ENNReal)⁻¹ * P (f m) (g ⁻¹' {Sum.inl m}) := by
  intro c
  have hm : MeasurableSet ({Sum.inl m} : Set (Fin M ⊕ Unit)) :=
    measurableSet_sum_iff.2 ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
  rw [ChannelCode.jointLaw, Measure.compProd_apply_prod (measurableSet_singleton m)
    (MeasurableSet.univ.prod (MeasurableSet.univ.prod hm)), lintegral_singleton,
    Kernel.compProd_apply_prod MeasurableSet.univ (MeasurableSet.univ.prod hm)]
  simp_rw [Kernel.prodMkLeft_apply, Kernel.compProd_apply_prod MeasurableSet.univ hm,
    Kernel.prodMkLeft_apply, Measure.restrict_univ]
  simp only [c, Kernel.deterministic_apply, Measure.dirac_apply' _ hm]
  have h1 (x : X) : ∫⁻ y, ({Sum.inl m} : Set (Fin M ⊕ Unit)).indicator 1 (g y) ∂(P x) =
      P x (g ⁻¹' {Sum.inl m}) := by
    rw [← lintegral_indicator_one (hg hm)]
    congr 1
  simp_rw [h1]
  rw [lintegral_dirac' _ (Kernel.measurable_coe P (hg hm)), uniformOn_univ,
    Measure.count_singleton, Fintype.card_fin, mul_comm, one_div]

/-- With no messages, the joint law is the zero measure. -/
example (c : ChannelCode 0 X Y) (P : Kernel X Y) : c.jointLaw P = 0 :=
  Subsingleton.elim _ _

/-- For the zero kernel, which is s-finite but not a Markov kernel, the joint law is the zero
measure, so it is not a probability measure even when $M \ge 1$. -/
example (c : ChannelCode M X Y) : c.jointLaw 0 = 0 := by
  simp [ChannelCode.jointLaw]

end MathlibExtTest.InformationTheory.ChannelCode
