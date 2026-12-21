/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DobrushinContraction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Distance accumulates additively along probabilistic loops

* `MathlibExt.Probability.ProbabilisticLoopDistance.totalVariationDist_foldl_comp_le`: running
  $t$ steps of two families of Markov kernels $K_i$ and $K'_i$ from the same initial law, if
  $\Delta(K_i(x), K'_i(x)) \le \varepsilon_i$ for every state $x$, the final laws are within
  $\sum_i \varepsilon_i$ in total variation distance $\Delta$.
* `MathlibExt.Probability.ProbabilisticLoopDistance.totalVariationDist_foldl_comp_le_mul`: with a
  common step-wise bound $\varepsilon$, the final laws are within $t\varepsilon$.
-/

public section

namespace MathlibExt.Probability.ProbabilisticLoopDistance

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance MathlibExt.InformationTheory.MeasurePinsker
  MathlibExt.InformationTheory.DobrushinContraction

variable {X : Type*} [MeasurableSpace X]

/-- One step with two Markov kernels that are pointwise within `e` moves a common law to two laws
within `e`. -/
private lemma totalVariationDist_comp_le_of_forall {κ κ' : Kernel X X} [IsMarkovKernel κ]
    [IsMarkovKernel κ'] (ν : Measure X) [IsProbabilityMeasure ν] {e : ℝ}
    (h : ∀ x, totalVariationDist (κ x) (κ' x) ≤ e) :
    totalVariationDist (κ ∘ₘ ν) (κ' ∘ₘ ν) ≤ e := by
  apply ciSup_le
  rintro ⟨B, hB⟩
  change |(κ ∘ₘ ν).real B - (κ' ∘ₘ ν).real B| ≤ e
  have hf : ∀ η : Kernel X X, [IsMarkovKernel η] →
      (η ∘ₘ ν).real B = ∫ x, (η x).real B ∂ν ∧ Integrable (fun x => (η x).real B) ν := by
    intro η _
    refine ⟨?_, Integrable.of_bound (η.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)⟩
    · rw [measureReal_def, Measure.bind_apply hB η.aemeasurable,
        ← integral_toReal (η.measurable_coe hB).aemeasurable
          (Filter.Eventually.of_forall fun x => measure_lt_top (η x) B)]
      rfl
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  obtain ⟨h₁, i₁⟩ := hf κ
  obtain ⟨h₂, i₂⟩ := hf κ'
  rw [h₁, h₂, ← integral_sub i₁ i₂]
  calc |∫ x, ((κ x).real B - (κ' x).real B) ∂ν|
      ≤ ∫ x, |(κ x).real B - (κ' x).real B| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _x, e ∂ν :=
        integral_mono (i₁.sub i₂).abs (integrable_const e)
          fun x => (abs_sub_le_totalVariationDist hB).trans (h x)
    _ = e := by rw [integral_const, probReal_univ, one_smul]

/-- If every step moves two laws at distance $d$ to two laws at distance at most $d + e_i$, then
$t$ steps move them to laws at distance at most $d + \sum_i e_i$. -/
private lemma totalVariationDist_foldl_le {t : ℕ}
    (f g : ProbabilityMeasure X → Fin t → ProbabilityMeasure X) (e : Fin t → ℝ)
    (h : ∀ i (ν ν' : ProbabilityMeasure X), totalVariationDist (f ν i : Measure X) (g ν' i) ≤
      totalVariationDist (ν : Measure X) ν' + e i) (μ ν : ProbabilityMeasure X) :
    totalVariationDist ((Fin.foldl t f μ : ProbabilityMeasure X) : Measure X)
        ((Fin.foldl t g ν : ProbabilityMeasure X) : Measure X) ≤
      totalVariationDist (μ : Measure X) ν + ∑ i, e i := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    have := ih (fun ν i => f ν i.castSucc) (fun ν i => g ν i.castSucc) (fun i => e i.castSucc)
      (fun i => h i.castSucc)
    exact (h (Fin.last n) _ _).trans (by linarith)

/-- **Distance accumulates additively along probabilistic loops.** Let $X$ be a measurable space,
the state space of a loop, let $t \in \mathbb{N}$ and $\varepsilon_1, \dots, \varepsilon_t \in
\mathbb{R}$, and let $K_1, \dots, K_t$ and
$K'_1, \dots, K'_t$ be Markov kernels from $X$ to $X$, the bodies of the loop, with
$\Delta(K_i(x), K'_i(x)) \le \varepsilon_i$ for every $i$ and every state $x \in X$, that is,
$\sup_x \Delta(K_i(x), K'_i(x)) \le \varepsilon_i$, where $\Delta$ is the total variation distance.
Then for every initial probability distribution $\mu$ on $X$,

$$
\Delta\bigl(\mu K_1 \cdots K_t,\ \mu K'_1 \cdots K'_t\bigr) \le \sum_{i=1}^{t} \varepsilon_i .
$$

For $t = 0$ both laws are $\mu$ and both sides are $0$.

Conventions: $\Delta(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ over the measurable sets $B$;
$\mu K$ is the law $B \mapsto \int K(x)(B) \, d\mu(x)$ of one step from $\mu$, so that
$\mu K_1 \cdots K_t$ applies $K_1$ first; in Lean the kernels and bounds are indexed from $0$.

Source: as stated on the repository page [Distance accumulates additively along probabilistic
loops](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/ComputerScience/randomized-algorithms/sampling-from-fair-coins-and-oracle-stability/probabilistic-loop-distance-accumulation.md),
which credits [S. P. Vadhan, *Pseudorandomness*][vadhan2012pseudorandomness] (not read;
unverified) -/
theorem totalVariationDist_foldl_comp_le {t : ℕ} (K K' : Fin t → Kernel X X)
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (K' i)] (ε : Fin t → ℝ)
    (hε : ∀ i x, totalVariationDist (K i x) (K' i x) ≤ ε i) (μ : ProbabilityMeasure X) :
    totalVariationDist
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) i =>
          (⟨K i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X)
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) i =>
          (⟨K' i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X) ≤
      ∑ i, ε i := by
  refine (totalVariationDist_foldl_le _ _ ε (fun i ν ν' => ?_) μ μ).trans_eq
    (by rw [totalVariationDist_self, zero_add])
  change totalVariationDist (K i ∘ₘ (ν : Measure X)) (K' i ∘ₘ (ν' : Measure X)) ≤ _
  calc totalVariationDist (K i ∘ₘ (ν : Measure X)) (K' i ∘ₘ (ν' : Measure X))
      ≤ totalVariationDist (K i ∘ₘ (ν : Measure X)) (K i ∘ₘ (ν' : Measure X)) +
          totalVariationDist (K i ∘ₘ (ν' : Measure X)) (K' i ∘ₘ (ν' : Measure X)) :=
        totalVariationDist_triangle
    _ ≤ totalVariationDist (ν : Measure X) ν' + ε i :=
        add_le_add (totalVariationDist_comp_le_self _ _ _)
          (totalVariationDist_comp_le_of_forall _ (hε i))

-- The additive bound `totalVariationDist_foldl_comp_le` with every `ε i` equal to `ε`.
/-- **A loop with an $\varepsilon$-close body changes its output law by at most $t\varepsilon$.**
Let $X$ be a measurable space, the state space of a loop, let $t \in \mathbb{N}$ and
$\varepsilon \in \mathbb{R}$, and let $K_1, \dots, K_t$ and $K'_1, \dots, K'_t$ be Markov kernels
from $X$ to $X$ with $\Delta(K_i(x), K'_i(x)) \le \varepsilon$ for every $i$ and every state
$x \in X$, where $\Delta$ is the total variation distance. Then for every initial probability
distribution $\mu$ on $X$,

$$
\Delta\bigl(\mu K_1 \cdots K_t,\ \mu K'_1 \cdots K'_t\bigr) \le t \varepsilon .
$$

For $t = 0$ both laws are $\mu$ and both sides are $0$. So a bounded adaptive probabilistic
iteration of $t$ steps whose body is replaced by an $\varepsilon$-close body changes its output
law by at most $t\varepsilon$. This is the bound
$\Delta(\mu K_1 \cdots K_t, \mu K'_1 \cdots K'_t) \le \sum_i \varepsilon_i$ with
$\varepsilon_1 = \dots = \varepsilon_t = \varepsilon$.

Conventions: $\Delta(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ over the measurable sets $B$;
$\mu K$ is the law $B \mapsto \int K(x)(B) \, d\mu(x)$ of one step from $\mu$, so that
$\mu K_1 \cdots K_t$ applies $K_1$ first.

Source: as stated on the repository page [Distance accumulates additively along probabilistic
loops](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/ComputerScience/randomized-algorithms/sampling-from-fair-coins-and-oracle-stability/probabilistic-loop-distance-accumulation.md),
which credits [S. P. Vadhan, *Pseudorandomness*][vadhan2012pseudorandomness] (not read;
unverified) -/
theorem totalVariationDist_foldl_comp_le_mul {t : ℕ} (K K' : Fin t → Kernel X X)
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (K' i)] {ε : ℝ}
    (hε : ∀ i x, totalVariationDist (K i x) (K' i x) ≤ ε) (μ : ProbabilityMeasure X) :
    totalVariationDist
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) i =>
          (⟨K i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X)
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) i =>
          (⟨K' i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X) ≤
      t * ε := by
  refine (totalVariationDist_foldl_comp_le K K' (fun _ => ε) hε μ).trans_eq ?_
  simp

end MathlibExt.Probability.ProbabilisticLoopDistance
