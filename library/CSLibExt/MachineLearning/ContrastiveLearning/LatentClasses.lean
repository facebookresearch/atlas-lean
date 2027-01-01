/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Latent classes for contrastive sampling

A latent-class model has a probability law $\rho$ on a space $\mathcal C$ of classes and, for each
class $c$, a probability law $\mathcal D_c$ on a common space $\mathcal X$ of inputs
(`Cslib.MachineLearning.ContrastiveLearning.LatentClassModel`). A contrastive triple
$(x, x^+, x^-)$ draws two classes $c^+, c^-$ independently from $\rho$, then $x$ and $x^+$ from
$\mathcal D_{c^+}$ and $x^-$ from $\mathcal D_{c^-}$
(`Cslib.MachineLearning.ContrastiveLearning.LatentClassModel.tripleLaw`). The class collision
probability is $\tau = \Pr(c^+ = c^-)$
(`Cslib.MachineLearning.ContrastiveLearning.LatentClassModel.collisionProbability`). A binary task
is a pair of classes drawn conditioned on $c^+ \ne c^-$
(`Cslib.MachineLearning.ContrastiveLearning.LatentClassModel.binaryTaskLaw`), and within a task the
label is uniform on its two classes and the input is drawn from the label's law
(`Cslib.MachineLearning.ContrastiveLearning.LatentClassModel.binaryTaskSampleLaw`).

## References

* As defined on the repository page `contrastive-latent-classes.md` in the folder
  `contrastive-and-metric-representation-learning/` of
  `graph/roadmap/ComputerScience/machine-learning/unsupervised-learning/`, which credits
  [N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A Theoretical Analysis of
  Contrastive Unsupervised Representation Learning*][saunshi2019theoretical] (ICML 2019, PMLR 97,
  §2, equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1)
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.ContrastiveLearning

open MeasureTheory ProbabilityTheory

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]

/-- **Latent-class model for contrastive sampling.** Let $\mathcal C$ be a measurable space of
classes and $\mathcal X$ a measurable space of inputs. A latent-class model consists of a
probability law $\rho$ on $\mathcal C$ and, for each class $c$, a probability law
$\mathcal D_c$ on $\mathcal X$, such that $c \mapsto \mathcal D_c(A)$ is measurable for each
measurable set $A$ of inputs, and such that equality of two classes is a measurable event: the set
of pairs $(c, c')$ with $c = c'$ is measurable in $\mathcal C \times \mathcal C$. The laws
$\mathcal D_c$ may overlap.

The family $(\mathcal D_c)_c$ is a Markov kernel from classes to inputs; this encoding is
introduced here.

Source: as defined on the repository page `contrastive-latent-classes.md` in the folder
`contrastive-and-metric-representation-learning/` of
`graph/roadmap/ComputerScience/machine-learning/unsupervised-learning/`, which credits
[N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A Theoretical Analysis of
Contrastive Unsupervised Representation Learning*][saunshi2019theoretical] (ICML 2019, PMLR 97, §2,
equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1)
(not read; unverified). -/
structure LatentClassModel (C X : Type*) [MeasurableSpace C] [MeasurableSpace X] where
  /-- The probability law $\rho$ of the classes. -/
  classLaw : Measure C
  /-- $\rho$ is a probability law. -/
  isProbabilityMeasure_classLaw : IsProbabilityMeasure classLaw
  /-- The input laws $\mathcal D_c$ of the classes $c$. -/
  inputLaw : Kernel C X
  /-- Each $\mathcal D_c$ is a probability law. -/
  isMarkovKernel_inputLaw : IsMarkovKernel inputLaw
  /-- Equality of two classes is a measurable event. -/
  measurableSet_diagonal : MeasurableSet {p : C × C | p.1 = p.2}

namespace LatentClassModel

instance instIsProbabilityMeasureClassLaw (M : LatentClassModel C X) :
    IsProbabilityMeasure M.classLaw :=
  M.isProbabilityMeasure_classLaw

instance instIsMarkovKernelInputLaw (M : LatentClassModel C X) : IsMarkovKernel M.inputLaw :=
  M.isMarkovKernel_inputLaw

/-- **Law of a contrastive triple.** In a latent-class model with class law $\rho$ and input laws
$\mathcal D_c$, a contrastive triple $(x, x^+, x^-)$ is drawn as follows: draw two classes
$c^+, c^-$ independently from $\rho$; given those classes, draw the three inputs independently,
$x$ and $x^+$ from $\mathcal D_{c^+}$ and $x^-$ from $\mathcal D_{c^-}$. Its law on
$\mathcal X \times \mathcal X \times \mathcal X$ is the mixture, over $(c^+, c^-)$ drawn from the
product law $\rho \otimes \rho$, of the product laws
$\mathcal D_{c^+} \otimes \mathcal D_{c^+} \otimes \mathcal D_{c^-}$.

Independent draws are written as product laws; this encoding is introduced here.

Source: as defined on the repository page `contrastive-latent-classes.md` in the folder
`contrastive-and-metric-representation-learning/` of
`graph/roadmap/ComputerScience/machine-learning/unsupervised-learning/`, which credits
[N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A Theoretical Analysis of
Contrastive Unsupervised Representation Learning*][saunshi2019theoretical] (ICML 2019, PMLR 97, §2,
equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1)
(not read; unverified). -/
noncomputable def tripleLaw (M : LatentClassModel C X) : Measure (X × X × X) :=
  ((M.inputLaw.comap Prod.fst measurable_fst) ×ₖ
      ((M.inputLaw.comap Prod.fst measurable_fst) ×ₖ (M.inputLaw.comap Prod.snd measurable_snd))) ∘ₘ
    (M.classLaw.prod M.classLaw)

/-- **Class collision probability.** In a latent-class model with class law $\rho$, the class
collision probability is $\tau = \Pr_{(c^+, c^-) \sim \rho^2}(c^+ = c^-)$, the probability that
two classes drawn independently from $\rho$ are equal, as a real number.

Source: as defined on the repository page `contrastive-latent-classes.md` in the folder
`contrastive-and-metric-representation-learning/` of
`graph/roadmap/ComputerScience/machine-learning/unsupervised-learning/`, which credits
[N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A Theoretical Analysis of
Contrastive Unsupervised Representation Learning*][saunshi2019theoretical] (ICML 2019, PMLR 97, §2,
equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1)
(not read; unverified). -/
noncomputable def collisionProbability (M : LatentClassModel C X) : ℝ :=
  (M.classLaw.prod M.classLaw).real {p : C × C | p.1 = p.2}

/-- **Law of a binary task.** In a latent-class model with class law $\rho$ and class collision
probability $\tau < 1$, a binary task is the unordered pair $T = \{c^+, c^-\}$ of two classes
$c^+, c^-$ drawn independently from $\rho$ and conditioned on $c^+ \ne c^-$. Its law is the law of
the pair $(c^+, c^-)$ under $\rho \otimes \rho$ conditioned on the event $c^+ \ne c^-$.

The unordered pair is represented by the ordered pair $(c^+, c^-)$; this encoding is introduced
here. Allowing $\tau = 1$ is introduced here; the range $\tau < 1$ above is the intended one.

Source: as defined on the repository page `contrastive-latent-classes.md` in the folder
`contrastive-and-metric-representation-learning/` of
`graph/roadmap/ComputerScience/machine-learning/unsupervised-learning/`, which credits
[N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A Theoretical Analysis of
Contrastive Unsupervised Representation Learning*][saunshi2019theoretical] (ICML 2019, PMLR 97, §2,
equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1)
(not read; unverified). -/
noncomputable def binaryTaskLaw (M : LatentClassModel C X) : Measure (C × C) :=
  (M.classLaw.prod M.classLaw)[|{p : C × C | p.1 ≠ p.2}]

/-- **Labelled inputs of a binary task.** In a latent-class model with input laws
$\mathcal D_c$, within a binary task with classes $c_1$ and $c_2$ the label $y$ is drawn uniformly
from the two classes and then the input $x$ is drawn from $\mathcal D_y$. Its law on
$\mathcal C \times \mathcal X$ is
$\frac12 (\delta_{c_1} \otimes \mathcal D_{c_1}) + \frac12 (\delta_{c_2} \otimes \mathcal D_{c_2})$,
where $\delta_c$ is the point mass at $c$.

The labelled input is the pair $(y, x)$; this encoding is introduced here. Allowing $c_1 = c_2$ is
introduced here; the two distinct classes of a task are the intended ones.

Source: as defined on the repository page `contrastive-latent-classes.md` in the folder
`contrastive-and-metric-representation-learning/` of
`graph/roadmap/ComputerScience/machine-learning/unsupervised-learning/`, which credits
[N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A Theoretical Analysis of
Contrastive Unsupervised Representation Learning*][saunshi2019theoretical] (ICML 2019, PMLR 97, §2,
equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1)
(not read; unverified). -/
noncomputable def binaryTaskSampleLaw (M : LatentClassModel C X) (c₁ c₂ : C) : Measure (C × X) :=
  (2⁻¹ : ENNReal) • (Measure.dirac c₁).prod (M.inputLaw c₁) +
    (2⁻¹ : ENNReal) • (Measure.dirac c₂).prod (M.inputLaw c₂)

end LatentClassModel

end Cslib.MachineLearning.ContrastiveLearning
