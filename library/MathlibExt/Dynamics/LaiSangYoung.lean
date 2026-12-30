/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Shared definitions and statement of Young's entropy–dimension–Lyapunov formula

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e,
module `LeanEval.Dynamics.LaiSangYoung`, manifest
`manifests/problems/entropy_dimension_lyapunov.toml`, rev 1, submitter Kim Morrison,
status archived. Distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. The definitions and statement were placed in the namespace
`MathlibExt.Dynamics.LaiSangYoungWanted` and moved here unchanged from
`WantedExt.Dynamics.LaiSangYoungWanted`. The proof is new.
-/

module

public import Mathlib
import MathlibExt.Analysis.CoveringNumbers
import MathlibExt.Dynamics.Ergodic.Birkhoff
import MathlibExt.Dynamics.Ergodic.KingmanSigned
import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
import MathlibExt.MeasureTheory.Function.Lusin
import MathlibExt.Probability.Statistics.GoodnessOfFit.Pearson

/-!
# Young's entropy–dimension formula in the plane

Write `a` and `b` for the forward and backward growth rates. The two-sided windows have
lengths asymptotic to `p * r` and `q * r` at distance scale `exp (-r)`. The lower dimension
bound uses `a * p < 1` and `b * q < 1`, and the upper bound uses the reverse strict
inequalities. Letting the lengths approach the critical values gives the formula when
both rates are positive. A negative rate implies an atom, and a nonpositive rate allows
arbitrarily long windows in the lower bound, forcing zero entropy.
-/

@[expose] public section

namespace MathlibExt.Dynamics.LaiSangYoungWanted
namespace Dynamics

/-! ## Shared definitions -/

open scoped ENNReal
open _root_.MeasureTheory Filter Topology Real

/-- **Euclidean plane.** The Euclidean plane $\mathbb{R}^2$ with its Euclidean inner product and
norm. The theorems of this module model a compact surface by a compact invariant subset of
this plane. -/
abbrev EucPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- **Hausdorff dimension of a measure.** For a measure $\mu$ on an extended metric space $M$
equipped with a σ-algebra, the Hausdorff dimension of $\mu$ is the infimum, in $[0, \infty]$, of
the Hausdorff dimensions of the measurable sets $s \subseteq M$ with $\mu(M \setminus s) = 0$. -/
noncomputable def dimMeasure {M : Type*} [EMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ |
    ∃ s : Set M, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = d}

/-- **Measurable partition modulo null sets.** Let $\mu$ be a measure on a measurable space $M$.
A finite family $P$ of subsets of $M$ is a measurable partition of $M$ modulo $\mu$-null sets
when every member of $P$ is measurable, the complement of the union of the members of $P$ has
$\mu$-measure $0$, and any two distinct members $A \ne B$ of $P$ satisfy $\mu(A \cap B) = 0$. -/
structure IsMeasurablePartition {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (P : Finset (Set M)) : Prop where
  measurable : ∀ A ∈ P, MeasurableSet A
  cover : μ (⋃ A ∈ P, A)ᶜ = 0
  disjoint : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → μ (A ∩ B) = 0

/-- **Shannon entropy of a finite family of sets.** For a measure $\mu$ on a measurable space $M$
and a finite collection $P$ of subsets of $M$, the entropy of $P$ is
$H_\mu(P) = \sum_{A \in P} -\mu(A) \log \mu(A)$, where $\log$ is the natural logarithm, with the
convention $0 \log 0 = 0$. Here $\mu(A)$ is taken as a real number, so a set of infinite measure
contributes $0$.

It is applied to finite measurable partitions $P$. -/
noncomputable def partitionEntropy {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (P : Finset (Set M)) : ℝ :=
  ∑ A ∈ P, Real.negMulLog (μ A).toReal

/-- **Iterated join of a partition.** For a map $T : M \to M$, a finite family $P$ of subsets of
$M$ and $n \in \mathbb{N}$, the iterated join $\bigvee_{k=0}^{n-1} T^{-k} P$ is the finite family
of all sets $\bigcap_{k=0}^{n-1} T^{-k}(A_k)$ with $A_0, \dots, A_{n-1} \in P$, where $T^{-k}(A)$
is the preimage of $A$ under the $k$-th iterate $T^k$. For $n = 0$ it is $\{M\}$. -/
noncomputable def iteratedJoin {M : Type*} (T : M → M)
    (P : Finset (Set M)) (n : ℕ) : Finset (Set M) :=
  (Fintype.piFinset (fun _ : Fin n => P)).image
    (fun f : Fin n → Set M => ⋂ k : Fin n, T^[(k : ℕ)] ⁻¹' f k)

/-- **Entropy of a map relative to a partition.** Let $\mu$ be a measure on a measurable space
$M$, let $T : M \to M$ be a map and let $P$ be a finite family of subsets of $M$. The entropy of
$T$ relative to $P$ is
$$h_\mu(T, P) = \limsup_{n \to \infty} \frac{1}{n} H_\mu\Big(\bigvee_{k=0}^{n-1} T^{-k} P\Big),$$
where $\bigvee_{k=0}^{n-1} T^{-k} P$ is the iterated join of $P$ under $T$; the Shannon entropy
of a finite family $Q$ of sets is $H_\mu(Q) = \sum_{A \in Q} -\mu(A) \log \mu(A)$, with
$0 \log 0 = 0$ and with $\mu(A)$ replaced by $0$ when $\mu(A) = \infty$; and the limit superior
is taken to be $0$ when it is $+\infty$ or $-\infty$. -/
noncomputable def entropyW {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (T : M → M) (P : Finset (Set M)) : ℝ :=
  Filter.limsup
    (fun n : ℕ => partitionEntropy μ (iteratedJoin T P n) / n) atTop

/-- **Kolmogorov–Sinai entropy.** Let $\mu$ be a measure on a measurable space $M$ and let
$T : M \to M$ be a map. The Kolmogorov–Sinai entropy $h_\mu(T)$ is the supremum of the
entropies $h_\mu(T, P)$ of $T$ relative to $P$ over all finite measurable partitions $P$ of $M$
modulo $\mu$-null sets, taken to be $0$ when these entropies are not bounded above. -/
noncomputable def kolmogorovSinaiEntropy {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (T : M → M) : ℝ :=
  sSup {h | ∃ P : Finset (Set M), IsMeasurablePartition μ P ∧ entropyW μ T P = h}

/-- **Upper Lyapunov exponent.** For a map $T : \mathbb{R}^2 \to \mathbb{R}^2$ of the Euclidean
plane and a point $x \in \mathbb{R}^2$, the upper Lyapunov exponent of $T$ at $x$ is
$$\overline{\lambda}(T, x) = \limsup_{n \to \infty} \frac{1}{n} \log \|D(T^n)_x\|,$$
where $D(T^n)_x$ is the derivative at $x$ of the $n$-th iterate $T^n$, taken to be $0$ when
$T^n$ is not differentiable at $x$; $\|\cdot\|$ is the operator norm; $\log 0 = 0$; and the
limit superior is taken to be $0$ when it is $+\infty$ or $-\infty$. -/
noncomputable def lyapunovUpperAt
    (T : EucPlane → EucPlane) (x : EucPlane) : ℝ :=
  Filter.limsup
    (fun n : ℕ => Real.log ‖fderiv ℝ (T^[n]) x‖ / n) atTop

/-- **Lower Lyapunov exponent.** For a map $T : \mathbb{R}^2 \to \mathbb{R}^2$ of the Euclidean
plane and a point $x \in \mathbb{R}^2$, the lower Lyapunov exponent of $T$ at $x$ is
$$\underline{\lambda}(T, x) = -\limsup_{n \to \infty} \frac{1}{n} \log \|(D(T^n)_x)^{-1}\|,$$
where $D(T^n)_x$ is the derivative at $x$ of the $n$-th iterate $T^n$, taken to be $0$ when
$T^n$ is not differentiable at $x$; the inverse $(D(T^n)_x)^{-1}$ is taken to be $0$ when
$D(T^n)_x$ is not invertible; $\|\cdot\|$ is the operator norm; $\log 0 = 0$; and the limit
superior is taken to be $0$ when it is $+\infty$ or $-\infty$. -/
noncomputable def lyapunovLowerAt
    (T : EucPlane → EucPlane) (x : EucPlane) : ℝ :=
  -Filter.limsup
    (fun n : ℕ => Real.log ‖(fderiv ℝ (T^[n]) x).inverse‖ / n) atTop

/-- **Harmonic mean of Lyapunov exponents.** For real numbers $\lambda_1$ and $\lambda_2$, this
is the harmonic mean $\frac{2 \lambda_1 (-\lambda_2)}{\lambda_1 - \lambda_2}$ of $\lambda_1$ and
$-\lambda_2$, taken to be $0$ when $\lambda_1 = \lambda_2$. -/
noncomputable def harmonicMeanLyapunov (lam1 lam2 : ℝ) : ℝ :=
  2 * lam1 * (-lam2) / (lam1 - lam2)

end Dynamics

end MathlibExt.Dynamics.LaiSangYoungWanted

end

/-!
## Information in finite orbit names

The inverse images of the labels are an exact partition. This allows repeated empty or
null cells without requiring that the map to the alphabet be surjective.
-/

namespace MathlibExt.Dynamics.OrbitNames

open _root_.MeasureTheory Filter Topology Real Set

variable {X ι : Type*} [MeasurableSpace X] {T : X → X} {f : X → ι}
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- A fiber of an observation map. -/
private def cell (f : X → ι) (i : ι) := {x | f x = i}

/-- Measurability of all level sets, for a discrete alphabet. -/
private def Observable (f : X → ι) : Prop := ∀ i, MeasurableSet (cell f i)

/-- The length `n` forward name, starting at time zero. -/
private def word (T : X → X) (f : X → ι) (n : ℕ) (x : X) (i : Fin n) := f (T^[i.val] x)

/-- Information of the observed symbol, taken to be zero on null fibers. -/
private noncomputable def info (μ : Measure X) (f : X → ι) (x : X) := -log (μ.real (cell f (f x)))

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy (iterateJoin measurableSet_iterateJoin)

omit [MeasurableSpace X] in
private lemma cell_word (T : X → X) (f : X → ι) (n : ℕ) (w : Fin n → ι) :
    cell (word T f n) w = iterateJoin T (cell f) n w := by
  ext x
  simp only [cell, mem_ofPred_eq, iterateJoin, mem_iInter, mem_preimage, funext_iff, word]

private lemma Observable.word (hf : Observable f) (hT : Measurable T) (n : ℕ) :
    Observable (word T f n) := by
  intro w
  rw [cell_word]
  exact measurableSet_iterateJoin hT hf n w

private lemma Observable.comp (hf : Observable f) (hT : Measurable T) : Observable (f ∘ T) :=
  fun i => (hf i).preimage hT

omit [MeasurableSpace X] in
private lemma cell_succ (T : X → X) (f : X → ι) (n : ℕ) (x : X) :
    cell (word T f (n+1)) (word T f (n+1) x) =
      cell (word T f n ∘ T) (word T f n (T x)) ∩ cell f (f x) := by
  have he : word T f (n+1) x = Fin.cons (f x) (word T f n (T x)) := by
    funext i
    cases i using Fin.cases <;> simp [word, Function.iterate_succ_apply]
  rw [he, cell_word, MathlibExt.Dynamics.KolmogorovSinaiWanted.iterateJoin_cons,
    inter_comm, ← cell_word]
  rfl

private lemma info_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ι) (x : X) :
    0 ≤ info μ f x := by
  apply neg_nonneg.mpr (log_nonpos measureReal_nonneg _)
  simp

section Finite

variable [Finite ι]

private lemma Observable.preimage (hf : Observable f) (s : Set ι) : MeasurableSet (f ⁻¹' s) := by
  have h : f ⁻¹' s = ⋃ i ∈ s, cell f i := by ext; simp [cell]
  rw [h]
  exact .iUnion fun i => .iUnion fun _ => hf i

private lemma Observable.measurable_comp (hf : Observable f) (b : ι → ℝ) :
    Measurable (fun x => b (f x)) := fun s _ => hf.preimage (b ⁻¹' s)

private lemma Observable.integrable_comp (hf : Observable f) (b : ι → ℝ) :
    Integrable (fun x => b (f x)) μ := by
  let : MeasurableSpace ι := ⊤
  have hm : Measurable f := fun s _ => hf.preimage s
  exact (ProbabilityTheory.memLp_comp_of_discrete (P := μ) hm.aemeasurable b).integrable
    (by norm_num)

omit [Finite ι] in
private lemma Observable.integral_comp [Fintype ι] (hf : Observable f) (b : ι → ℝ) :
    (∫ x, b (f x) ∂μ) = ∑ i, μ.real (cell f i) * b i := by
  let : MeasurableSpace ι := ⊤
  have hm : Measurable f := fun s _ => hf.preimage s
  exact ProbabilityTheory.integral_comp_eq_sum_of_measureReal_preimage (P := μ) hm.aemeasurable
    (p := fun i => μ.real (cell f i)) (fun _ => rfl) b

omit [Finite ι] in
private lemma Observable.mass_sum [Fintype ι] (hf : Observable f) : ∑ i, μ.real (cell f i) = 1 := by
  simpa using (hf.integral_comp (μ := μ) (fun _ => 1)).symm

private lemma positive_ae (f : X → ι) : ∀ᵐ x ∂μ, 0 < μ.real (cell f (f x)) := by
  have h (i : ι) : ∀ᵐ x ∂μ, f x = i → 0 < μ.real (cell f i) := by
    by_cases hi : μ (cell f i) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hi] with x hx
      exact fun hi' => (hx hi').elim
    exact Eventually.of_forall fun _ _ => ENNReal.toReal_pos hi (measure_ne_top _ _)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx _ rfl

private lemma Observable.integrable_info (hf : Observable f) : Integrable (info μ f) μ :=
  hf.integrable_comp (fun i => -log (μ.real (cell f i)))

omit [Finite ι] in
private lemma Observable.integral_info [Fintype ι] (hf : Observable f) :
    (∫ x, info μ f x ∂μ) = ∑ i, negMulLog (μ.real (cell f i)) := by
  simp only [info, negMulLog, neg_mul]
  simpa only [mul_neg] using
    hf.integral_comp (μ := μ) (fun i => -log (μ.real (cell f i)))

end Finite
end MathlibExt.Dynamics.OrbitNames

/-!
## Conditional information given a finite future

Conditional probabilities converge along the increasing filtration generated by future
names. Clipping them below at `z` gives a bounded information function and costs at most
`z` times the alphabet size in the mean, uniformly in the length of the conditioning word.
-/

namespace MathlibExt.Dynamics.OrbitNames

open _root_.MeasureTheory Filter Topology Real Set

variable {X ι : Type*} [m : MeasurableSpace X] {T : X → X} {f : X → ι}
  {μ : Measure X} [IsProbabilityMeasure μ] {z : ℝ}

private def future (hT : Measurable T) [Finite ι] (hf : Observable f) : Filtration ℕ m where
  seq n := MeasurableSpace.comap (word T f n ∘ T) ⊤
  mono' := by
    intro i j hij A hA
    obtain ⟨s, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨(fun w : Fin j → ι => fun k : Fin i => w (Fin.castLE hij k)) ⁻¹' s,
        MeasurableSpace.measurableSet_top, rfl⟩
  le' := by
    intro n A hA
    obtain ⟨s, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact ((hf.word hT n).comp hT).preimage s

private lemma conditional_cell {κ : Type*} {g : X → κ} (hg : MeasurableSpace.comap g ⊤ ≤ m)
    {s : Set X} (hs : MeasurableSet s) (x : X) (hx : 0 < μ.real (cell g (g x))) :
    μ[s.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap g ⊤] x =
      μ.real (cell g (g x) ∩ s) / μ.real (cell g (g x)) := by
  let F := MeasurableSpace.comap g ⊤
  let u := s.indicator (fun _ => (1 : ℝ))
  let V := cell g (g x)
  have hV : MeasurableSet[F] V := MeasurableSpace.measurableSet_comap.mpr
    ⟨{g x}, MeasurableSpace.measurableSet_top, rfl⟩
  have hc : EqOn (μ[u | F]) (fun _ => μ[u | F] x) V := by
    have hm : Measurable[F] (μ[u | F]) := stronglyMeasurable_condExp.measurable
    obtain ⟨b, _, he⟩ := MeasurableSpace.measurableSet_comap.mp (hm (measurableSet_singleton
      (μ[u | F] x)))
    intro y hy
    change y ∈ μ[u | F] ⁻¹' {μ[u | F] x}
    rw [← he, mem_preimage, show g y = g x from hy]
    exact (show x ∈ g ⁻¹' b by rw [he]; rfl)
  have hi := setIntegral_condExp (μ := μ) hg ((integrable_const (1 : ℝ)).indicator hs) hV
  rw [setIntegral_congr_fun (hg _ hV) hc, setIntegral_const, smul_eq_mul, setIntegral_indicator hs,
    setIntegral_const, smul_eq_mul, mul_one] at hi
  exact (eq_div_iff hx.ne').mpr ((mul_comm _ _).trans hi)

/-- Probability of the current symbol conditional on the following `n` observations,
with value zero when the denominator vanishes. -/
private noncomputable def chance (μ : Measure X) (T : X → X) (f : X → ι) (n : ℕ) (x : X) :=
  μ.real (cell (word T f (n+1)) (word T f (n+1) x)) /
    μ.real (cell (word T f n) (word T f n (T x)))

/-- Information from the current symbol, with the conditional probability bounded below. -/
private noncomputable def clipped (μ : Measure X) (T : X → X) (f : X → ι) (z : ℝ)
    (n : ℕ) (x : X) := -log (max z (chance μ T f n x))

variable (hT : MeasurePreserving T μ μ) (hf : Observable f)

include hT hf in
omit [IsProbabilityMeasure μ] in
private lemma tail_mass (n : ℕ) (w : Fin n → ι) :
    μ.real (cell (word T f n ∘ T) w) = μ.real (cell (word T f n) w) :=
  hT.measureReal_preimage ((hf.word hT.measurable n) w).nullMeasurableSet

include hT hf in
private lemma mass_le_tail (n : ℕ) (x : X) :
    μ.real (cell (word T f (n+1)) (word T f (n+1) x)) ≤
      μ.real (cell (word T f n) (word T f n (T x))) := by
  rw [cell_succ, ← tail_mass hT hf]
  exact measureReal_mono inter_subset_left

include hT hf in
private lemma clipped_bounds (hz : 0 < z) (hz' : z ≤ 1) (n : ℕ) (x : X) :
    0 ≤ clipped μ T f z n x ∧ clipped μ T f z n x ≤ -log z := by
  have hu : chance μ T f n x ≤ 1 := by
    unfold chance
    exact div_le_one_of_le₀ (mass_le_tail hT hf n x) measureReal_nonneg
  exact ⟨neg_nonneg.mpr (log_nonpos (hz.le.trans (le_max_left _ _)) (max_le hz' hu)),
    neg_le_neg (log_le_log hz (le_max_left _ _))⟩

section
variable [Finite ι]
include hT hf

omit [IsProbabilityMeasure μ] in
private lemma clipped_measurable (z : ℝ) (n : ℕ) : Measurable (clipped μ T f z n) := by
  have hm (n : ℕ) := (hf.word hT.measurable n).measurable_comp
    (fun w => μ.real (cell (word T f n) w))
  exact (measurable_const.max ((hm (n+1)).div ((hm n).comp hT.measurable))).log.neg

private lemma clipped_tendsto (hz : 0 < z) :
    ∀ᵐ x ∂μ, ∃ b : ℝ, Tendsto (fun n => clipped μ T f z n x) atTop (𝓝 b) := by
  let F := future hT.measurable hf
  have hpos := ae_all_iff.mpr fun n : ℕ => positive_ae (μ := μ) (word T f n ∘ T)
  have ht := ae_all_iff.mpr fun i : ι => tendsto_ae_condExp (μ := μ) (ℱ := F)
    ((cell f i).indicator (fun _ => (1 : ℝ)))
  filter_upwards [hpos, ht] with x hx htx
  have e (n : ℕ) : μ[(cell f (f x)).indicator (fun _ => (1 : ℝ)) | F n] x =
      chance μ T f n x := by
    refine (conditional_cell (g := word T f n ∘ T) (F.le n) (hf (f x)) x (hx n)).trans ?_
    unfold chance
    rw [cell_succ, tail_mass hT hf]
    rfl
  have hv := (htx (f x)).congr e
  exact ⟨_, ((tendsto_const_nhds.max hv).log (lt_of_lt_of_le hz (le_max_left _ _)).ne').neg⟩

end
end MathlibExt.Dynamics.OrbitNames

/-!
## A bounded lower approximation to name information

For a positive-mass name, its information dominates a Birkhoff sum up to a constant.
The integral of the summand can be made arbitrarily close to the entropy rate from below.
-/

namespace MathlibExt.Dynamics.OrbitNames

open _root_.MeasureTheory Filter Topology Real Set

variable {X ι : Type*} [MeasurableSpace X] {T : X → X} {f : X → ι}
  {μ : Measure X} [IsProbabilityMeasure μ] {z : ℝ}

/-- Entropy rate written as a limsup of mean name information per symbol. -/
private noncomputable def rate (μ : Measure X) (T : X → X) (f : X → ι) : ℝ :=
  limsup (fun n : ℕ => (∫ x, info μ (word T f n) x ∂μ) / n) atTop

variable (hT : MeasurePreserving T μ μ) (hf : Observable f)

include hT hf in
private lemma increment (hz : 0 < z) (n : ℕ) (x : X)
    (hx : 0 < μ.real (cell (word T f (n + 1)) (word T f (n + 1) x))) :
    clipped μ T f z n x ≤ info μ (word T f (n + 1)) x - info μ (word T f n) (T x) ∧
    info μ (word T f (n + 1)) x - info μ (word T f n) (T x) ≤
      clipped μ T f z n x + z / chance μ T f n x := by
  have hy := hx.trans_le (mass_le_tail hT hf n x)
  have hp : 0 < chance μ T f n x := div_pos hx hy
  have he : info μ (word T f (n + 1)) x - info μ (word T f n) (T x) =
      -log (chance μ T f n x) := by
    unfold info chance
    rw [log_div hx.ne' hy.ne']; ring
  rw [he]
  unfold clipped
  refine ⟨neg_le_neg (log_le_log hp (le_max_right _ _)), ?_⟩
  rcases le_total z (chance μ T f n x) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (div_pos hz hp).le
  · rw [max_eq_left h]
    have hlog := log_le_self (div_pos hz hp).le
    rw [log_div hz.ne' hp.ne'] at hlog
    linarith only [hlog]

include hT hf in
private lemma cost [Fintype ι] (hz : 0 < z) (n : ℕ) :
    Integrable (fun x => z / chance μ T f n x) μ ∧
    (∫ x, z / chance μ T f n x ∂μ) ≤ Fintype.card ι * z := by
  let W := word T f (n + 1)
  let b (w : Fin (n + 1) → ι) := z / (μ.real (cell W w) /
    μ.real (cell (word T f n) (fun j => w j.succ)))
  have hW := hf.word hT.measurable (n + 1)
  change Integrable (fun x => b (W x)) μ ∧ (∫ x, b (W x) ∂μ) ≤ _
  refine ⟨hW.integrable_comp b, ?_⟩
  rw [hW.integral_comp b]
  let e := Fin.consEquiv (n := n) (fun _ => ι)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : ι, ∑ w : Fin n → ι, z * μ.real (cell (word T f n) w) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro w _
      have he : (fun j : Fin n => e (i, w) j.succ) = w := by
        funext j; simp [e]
      unfold b
      rw [he, div_div_eq_mul_div]
      by_cases h : μ.real (cell W (e (i, w))) = 0
      · rw [show word T f (n + 1) = W from rfl, h, zero_mul]
        exact mul_nonneg hz.le measureReal_nonneg
      exact (mul_div_cancel₀ _ h).le
    _ = _ := by simp [← Finset.mul_sum, (hf.word hT.measurable n).mass_sum (μ := μ)]

include hT hf in
private lemma step [Fintype ι] (hz : 0 < z) (hz' : z ≤ 1) (n : ℕ) :
    (∫ x, info μ (word T f (n + 1)) x ∂μ) - (∫ x, info μ (word T f n) x ∂μ) ≤
      (∫ x, clipped μ T f z n x ∂μ) + Fintype.card ι * z := by
  have hi (k : ℕ) := (hf.word hT.measurable k).integrable_info (μ := μ)
  have he := StatMech.Kingman.integral_comp_measurePreserving T hT _ (hi n).aestronglyMeasurable
  have hc : Integrable (clipped μ T f z n) μ := by
    apply (integrable_const (-log z)).mono' (clipped_measurable hT hf z n).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (clipped_bounds hT hf hz hz' n x).1]
    exact (clipped_bounds hT hf hz hz' n x).2
  obtain ⟨hr, hr'⟩ := cost hT hf hz n
  refine le_trans ?_ (add_le_add le_rfl hr')
  have hit : Integrable (fun x => info μ (word T f n) (T x)) μ :=
    hT.integrable_comp_of_integrable (hi n)
  rw [← he, ← integral_sub (hi _) hit, ← integral_add hc hr]
  apply integral_mono_ae ((hi _).sub hit) (hc.add hr)
  filter_upwards [positive_ae (μ := μ) (word T f (n + 1))] with x hx
  exact (increment hT hf hz n x hx).2

open Finset

private lemma lower_limit {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hp : ∀ i, 0 ≤ u i) : Tendsto (fun j : ℕ => ⨅ i : ℕ, u (j+i)) atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    obtain ⟨N, hn⟩ := eventually_atTop.mp (hu.eventually_const_le hd)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hcd.trans_le (le_ciInf fun i => hn (j+i) (by omega))
  · intro c hc
    filter_upwards [hu.eventually (gt_mem_nhds hc)] with j hj
    have hb : BddBelow (Set.range (fun i => u (j+i))) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hp _⟩
    exact (ciInf_le hb 0).trans_lt (by simpa using hj)

include hT hf in
private lemma clipped_limits [Finite ι] (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ a : ℝ, Tendsto (fun n => ∫ x, clipped μ T f z n x ∂μ) atTop (𝓝 a) ∧
      Tendsto (fun n => ∫ x, ⨅ k : ℕ, clipped μ T f z (n + k) x ∂μ) atTop (𝓝 a) := by
  let u := clipped μ T f z
  let g (x : X) := limsup (fun n => u n x) atTop
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (g x)) := by
    filter_upwards [clipped_tendsto hT hf hz] with x hx
    obtain ⟨a, ha⟩ := hx
    unfold g u
    rw [ha.limsup_eq]
    exact ha
  have hpos (n : ℕ) (x : X) : 0 ≤ u n x := (clipped_bounds hT hf hz hz' n x).1
  have hbd (n : ℕ) (x : X) : u n x ≤ -log z := (clipped_bounds hT hf hz hz' n x).2
  refine ⟨∫ x, g x ∂μ, ?_, ?_⟩
  · exact tendsto_integral_of_dominated_convergence (fun _ => -log z)
      (fun n => (clipped_measurable hT hf z n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hpos n x)]; exact hbd n x) ht
  · apply tendsto_integral_of_dominated_convergence (fun _ => -log z)
      (fun n => (Measurable.iInf fun k => clipped_measurable hT hf z (n + k)).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      filter_upwards with x
      have hb : BddBelow (Set.range fun k => u (n+k) x) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact hpos _ x⟩
      rw [Real.norm_of_nonneg (le_ciInf fun k => hpos (n+k) x)]
      exact (ciInf_le hb 0).trans (hbd _ _)
    · filter_upwards [ht] with x hx
      exact lower_limit hx (fun n => hpos n x)

include hT hf in
private lemma rate_bound [Fintype ι] (hz : 0 < z) (hz' : z ≤ 1) {a : ℝ}
    (ha : Tendsto (fun n => ∫ x, clipped μ T f z n x ∂μ) atTop (𝓝 a)) :
    rate μ T f ≤ a + Fintype.card ι * z ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (∫ x, info μ (word T f n) x ∂μ) / n) := by
  let H (n : ℕ) := ∫ x, info μ (word T f n) x ∂μ
  have he : H 0 = 0 := by
    have hh (x : X) : cell (word T f 0) (word T f 0 x) = Set.univ := by
      ext y; exact iff_of_true (Subsingleton.elim _ _) (mem_univ _)
    simp [H, info, hh]
  have ht := (ha.add_const (Fintype.card ι * z)).cesaro
  have hb (n : ℕ) : H n / n ≤ (n⁻¹ : ℝ) * ∑ i ∈ range n,
      ((∫ x, clipped μ T f z i x ∂μ) + Fintype.card ι * z) := by
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      H n = ∑ i ∈ range n, (H (i+1) - H i) := by rw [sum_range_sub, he, sub_zero]
      _ ≤ _ := sum_le_sum fun i _ => step hT hf hz hz' i
  have hnn (n : ℕ) : 0 ≤ H n / n :=
    div_nonneg (integral_nonneg (info_nonneg μ _)) (Nat.cast_nonneg _)
  refine ⟨?_, isBoundedUnder_of_eventually_le (a := a + Fintype.card ι * z + 1) ?_⟩
  · rw [← ht.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall hb)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall hnn)).isCoboundedUnder_le
      ht.isBoundedUnder_le
  · exact (ht.eventually_le_const (lt_add_one _)).mono fun n hn => (hb n).trans hn

include hT hf in
private lemma rate_finite [Finite ι] :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (∫ x, info μ (word T f n) x ∂μ) / n) := by
  let := Fintype.ofFinite ι
  obtain ⟨a, ha, _⟩ := clipped_limits hT hf zero_lt_one le_rfl
  exact (rate_bound hT hf zero_lt_one le_rfl ha).2

include hT hf in
private lemma rate_nonneg [Finite ι] : 0 ≤ rate μ T f := by
  apply le_limsup_of_le (rate_finite hT hf)
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  exact le_trans (div_nonneg (integral_nonneg (info_nonneg μ _)) (Nat.cast_nonneg _)) hn

include hT hf in
/-- Up to a length-independent cost, a Birkhoff sum bounds the information of every
positive-mass orbit name from below. The integral can approach the full rate. -/
private theorem lower_sum [Finite ι] {r : ℝ} (hr : r < rate μ T f) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g μ ∧ r < (∫ x, g x ∂μ) ∧ ∃ C : ℝ, ∀ n : ℕ, ∀ x,
      0 < μ.real (cell (word T f n) (word T f n x)) →
        birkhoffSum T g n x ≤ info μ (word T f n) x + C := by
  let := Fintype.ofFinite ι
  obtain ⟨z, hz, hz', he⟩ : ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ r + Fintype.card ι * z < rate μ T f := by
    let q : ℝ := Fintype.card ι
    have hq : 0 ≤ q := Nat.cast_nonneg _
    have hpos : 0 < (rate μ T f - r) / (q + 1) := div_pos (sub_pos.mpr hr) (by positivity)
    let z := min 1 ((rate μ T f - r) / (q + 1))
    have hz : 0 < z := lt_min zero_lt_one hpos
    refine ⟨z, hz, min_le_left _ _, ?_⟩
    have hh : z * (q + 1) ≤ rate μ T f - r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    change r + q * z < _
    linarith only [hh, hz]
  obtain ⟨a, ha, ha'⟩ := clipped_limits hT hf hz hz'
  have hr' : r < a := by linarith [(rate_bound hT hf hz hz' ha).1]
  obtain ⟨J, hJ⟩ := (ha'.eventually (lt_mem_nhds hr')).exists
  let g := fun x => ⨅ k : ℕ, clipped μ T f z (J+k) x
  have hg (x : X) : 0 ≤ g x := le_ciInf fun k => (clipped_bounds hT hf hz hz' _ x).1
  have hle (x : X) (n : ℕ) (hn : J ≤ n) : g x ≤ clipped μ T f z n x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (clipped_bounds hT hf hz hz' _ x).1⟩ k
  have hb (x : X) := (hle x J le_rfl).trans (clipped_bounds hT hf hz hz' J x).2
  have hm : Measurable g := Measurable.iInf fun k => clipped_measurable hT hf z (J + k)
  have hi : Integrable g μ := by
    apply (integrable_const (-log z)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun x => (Real.norm_of_nonneg (hg x)).le.trans (hb x)
  refine ⟨g, hm, hi, hJ, J * (-log z), ?_⟩
  intro n x hx
  induction n generalizing x with
  | zero =>
    rw [birkhoffSum_zero_apply]
    exact add_nonneg (info_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _)
      (neg_nonneg.mpr (log_nonpos hz.le hz')))
  | succ n ih =>
    by_cases hn : J ≤ n
    · rw [birkhoffSum_succ_apply']
      have hu := ih (T x) (hx.trans_le (mass_le_tail hT hf n x))
      linarith only [hu, (hle x n hn).trans (increment hT hf hz n x hx).1]
    · have hb' : birkhoffSum T g (n + 1) x ≤ ((n + 1 : ℕ) : ℝ) * (-log z) := by
        simpa only [birkhoffSum, sum_const, card_range, nsmul_eq_mul] using
          (sum_le_sum (s := range (n + 1)) fun i _ => hb (T^[i] x))
      refine hb'.trans (le_add_of_nonneg_of_le (info_nonneg _ _ _) ?_)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_le.mp hn))
        (neg_nonneg.mpr (log_nonpos hz.le hz'))

end MathlibExt.Dynamics.OrbitNames

/-!
## Information of centered names

For growing past and future lengths, the information per letter has almost sure lower
limit at least the entropy rate. Its mean gives the matching upper estimate in measure.
-/

namespace MathlibExt.Dynamics.OrbitNames

open _root_.MeasureTheory Filter Topology Real Function Set
open MathlibExt.Dynamics.Ergodic.BirkhoffWanted

variable {X ι : Type*} [MeasurableSpace X] {T S : X → X} {f : X → ι}
  {μ : Measure X} [IsProbabilityMeasure μ] {m n : ℕ → ℕ}

omit [MeasurableSpace X] in
private lemma center_sum (hr : LeftInverse T S) (g : X → ℝ) (x : X) (i j : ℕ) :
    birkhoffSum T g (i+j) (S^[i] x) = birkhoffSum S (g ∘ S) i x + birkhoffSum T g j x := by
  rw [birkhoffSum_add_right_apply, hr.iterate i x]
  congr 1
  induction i with
  | zero => simp
  | succ i ih =>
    rw [birkhoffSum_succ_apply', iterate_succ_apply', hr _, ih, birkhoffSum_succ_apply]
    exact add_comm _ _

omit [MeasurableSpace X] in
private lemma eventual_sum_lt {g : X → ℝ} {x : X} {a : ℝ}
    (h : Tendsto (fun k => birkhoffAverage ℝ T g k x) atTop (𝓝 a))
    {b : ℝ} (hb : a < b) : ∀ᶠ k : ℕ in atTop, birkhoffSum T g k x ≤ b * k := by
  filter_upwards [eventually_gt_atTop 0, h.eventually_le_const hb] with k hk h'
  rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ (by positivity : 0 < (k : ℝ)),
    mul_comm] at h'
  exact h'

variable (he : Ergodic T μ) (he' : Ergodic S μ) (hr : LeftInverse T S)
    (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)

include he he' hr hm hn in
private lemma center_average {g : X → ℝ} (hi : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k => birkhoffSum T g (m k + n k) (S^[m k] x) /
      ((m k + n k : ℕ) : ℝ)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hrev := birkhoff_pointwise_ergodic he'
    (he'.toMeasurePreserving.integrable_comp_of_integrable hi)
  have heq : (∫ x, (g ∘ S) x ∂μ) = ∫ x, g x ∂μ :=
    StatMech.Kingman.integral_comp_measurePreserving S he'.toMeasurePreserving g
      hi.aestronglyMeasurable
  rw [heq] at hrev
  filter_upwards [hrev, birkhoff_pointwise_ergodic he hi] with x hx hy
  simp_rw [center_sum hr, Nat.cast_add]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hm.eventually (eventually_gt_atTop 0), hn.eventually (eventually_gt_atTop 0),
      hm.eventually (hx.eventually (lt_mem_nhds hb)),
      hn.eventually (hy.eventually (lt_mem_nhds hb))]
      with k h₁ h₂ h₃ h₄
    rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ (by positivity : 0 < (m k : ℝ))] at h₃
    rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ (by positivity : 0 < (n k : ℝ))] at h₄
    rw [lt_div_iff₀ (by positivity)]
    linarith only [h₃, h₄]
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    filter_upwards [hm.eventually (eventually_gt_atTop 0), hm.eventually (eventual_sum_lt hx hc),
      hn.eventually (eventual_sum_lt hy hc)] with k h₁ h₂ h₃
    refine lt_of_le_of_lt ?_ hcb
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₂, h₃]

/-- Information per letter of a length `i+j` name starting `i` steps in the past. -/
private noncomputable def perLetter (μ : Measure X) (T S : X → X) (f : X → ι)
    (i j : ℕ) (x : X) := info μ (word T f (i+j)) (S^[i] x) / ((i+j : ℕ) : ℝ)

variable [Finite ι] (hf : Observable f)

include hf in
omit [IsProbabilityMeasure μ] in
private lemma perLetter_measurable (hT : Measurable T) (hS : Measurable S) (i j : ℕ) :
    Measurable (perLetter μ T S f i j) := by
  have h : Measurable (info μ (word T f (i+j))) :=
    (hf.word hT _).measurable_comp fun w => -log (μ.real (cell (word T f (i+j)) w))
  exact (h.comp (hS.iterate i)).div_const _

private lemma length_top (hm : Tendsto m atTop atTop) (n : ℕ → ℕ) :
    Tendsto (fun k => m k + n k) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hm

include he he' hr hm hn hf in
private lemma perLetter_lower {r : ℝ} (h : r < rate μ T f) :
    ∀ᵐ x ∂μ, ∀ᶠ k in atTop, r < perLetter μ T S f (m k) (n k) x := by
  obtain ⟨g, _, hi, hg, C, hb⟩ := lower_sum he.toMeasurePreserving hf h
  have hpos := ae_all_iff.mpr fun k : ℕ =>
    (he'.toMeasurePreserving.iterate (m k)).quasiMeasurePreserving.ae
      (positive_ae (μ := μ) (word T f (m k + n k)))
  have hc := (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop.comp (length_top hm n) :
      Tendsto (fun k => ((m k + n k : ℕ) : ℝ)) atTop atTop)
  filter_upwards [center_average he he' hr hm hn hi, hpos] with x hx hpx
  have hx' := hx.sub hc
  rw [sub_zero] at hx'
  filter_upwards [hx'.eventually (lt_mem_nhds hg)] with k hk
  refine hk.trans_le ?_
  unfold perLetter
  rw [comp_apply, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (hb _ _ (hpx k))) (Nat.cast_nonneg _)

private lemma inMeasure_of_lower {u : ℕ → X → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ k, Integrable (u k) μ) (hu : ∀ k x, 0 ≤ u k x)
    (hl : ∀ r < a, ∀ᵐ x ∂μ, ∀ᶠ k in atTop, r < u k x)
    (hm : ∀ b > a, ∀ᶠ k in atTop, (∫ x, u k x ∂μ) < b) :
    TendstoInMeasure μ u atTop (fun _ => a) := by
  let v (k : ℕ) (x : X) := max 0 (a - u k x)
  have hv (k : ℕ) : AEStronglyMeasurable (v k) μ :=
    (aemeasurable_const.max (aemeasurable_const.sub (hi k).aemeasurable)).aestronglyMeasurable
  have hbd (k : ℕ) : ∀ᵐ x ∂μ, ‖v k x‖ ≤ a := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ v k x)]
    exact max_le ha (sub_le_self _ (hu k x))
  obtain ⟨s, _, hs, hs'⟩ := exists_seq_strictMono_tendsto a
  have ht : ∀ᵐ x ∂μ, Tendsto (fun k => v k x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr fun i => hl (s i) (hs i)] with x hx
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall fun k => hb.trans_le (le_max_left _ _), ?_⟩
    intro b hb
    obtain ⟨j, hj⟩ := (hs'.eventually (lt_mem_nhds (sub_lt_self a hb))).exists
    filter_upwards [hx j] with k hk
    exact max_lt hb (by linarith)
  have ht' := tendsto_integral_of_dominated_convergence (F := v) (f := fun _ => (0 : ℝ))
    (fun _ => a) hv (integrable_const _) hbd ht
  rw [integral_zero] at ht'
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun k => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  have hp : 0 < ε * b / 3 := by positivity
  filter_upwards [hm (a + ε * b / 3) (lt_add_of_pos_right _ hp),
    ht'.eventually (gt_mem_nhds hp)] with k hk hk'
  have hiv : Integrable (v k) μ := (integrable_const _).mono' (hv k) (hbd k)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => norm_nonneg (u k x - a))
    ((hi k).sub (integrable_const a)).norm ε
  have he (x : X) : ‖u k x - a‖ = u k x - a + 2 * v k x := by
    rw [Real.norm_eq_abs]
    unfold v
    rcases le_total (u k x) a with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsub : Integrable (fun x => u k x - a) μ := (hi k).sub (integrable_const a)
  change ε * μ.real {x | ε ≤ ‖u k x - a‖} ≤ ∫ x, ‖u k x - a‖ ∂μ at hmk
  conv_rhs at hmk => simp only [he]
  rw [integral_add hsub (hiv.const_mul 2), integral_sub (hi k) (integrable_const a),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmk
  apply lt_of_mul_lt_mul_left _ hε.le
  linarith only [hmk, hk, hk']

include he he' hr hm hn hf in
/-- Information per symbol converges in measure for arbitrary growing centered windows. -/
private theorem perLetter_inMeasure : TendstoInMeasure μ
    (fun k => perLetter μ T S f (m k) (n k)) atTop (fun _ => rate μ T f) := by
  have hi (k : ℕ) := (hf.word he.measurable (m k + n k)).integrable_info (μ := μ)
  apply inMeasure_of_lower (rate_nonneg he.toMeasurePreserving hf)
    (fun k => ((he'.toMeasurePreserving.iterate (m k)).integrable_comp_of_integrable
      (hi k)).div_const _) (fun _ _ => div_nonneg (info_nonneg _ _ _) (Nat.cast_nonneg _))
    (fun _ h => perLetter_lower he he' hr hm hn hf h)
  intro b hb
  have hev := eventually_lt_of_limsup_lt hb (rate_finite he.toMeasurePreserving hf)
  filter_upwards [(length_top hm n).eventually hev] with k hk
  simp only [Function.comp_apply]
  rw [integral_div, StatMech.Kingman.integral_comp_measurePreserving _
    (he'.toMeasurePreserving.iterate (m k)) _ (hi k).aestronglyMeasurable]
  exact hk

end MathlibExt.Dynamics.OrbitNames

/-!
## From partitions modulo null sets to finite observations

The entropy of a join is the mean information of a name. Duplicate join cells have zero
mass. Conversely, observations can be read as finite partitions by taking their fibers.
-/

namespace MathlibExt.Dynamics.OrbitNames

open _root_.MeasureTheory Filter Real Set
open MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics

variable {X ι : Type*} [MeasurableSpace X] {T : X → X} {f : X → ι}
  {μ : Measure X} [IsProbabilityMeasure μ] {P : Finset (Set X)}

open Classical in
omit [MeasurableSpace X] in
private lemma join_image [Fintype ι] (T : X → X) (s : ι → Set X) (n : ℕ) :
    iteratedJoin T (Finset.univ.image s) n = Finset.univ.image
      (fun w : Fin n → ι => ⋂ i : Fin n, T^[i.val] ⁻¹' s (w i)) := by
  ext U
  simp only [iteratedJoin, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    choose v hv using hw
    exact ⟨v, iInter_congr fun i => by rw [hv]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨s ∘ w, fun i => ⟨w i, rfl⟩, rfl⟩

open Classical in
private lemma entropy_eq [Fintype ι] (hT : MeasurePreserving T μ μ) (hf : Observable f)
    (s : ι → Set X) (hs : ∀ i, s i =ᵐ[μ] cell f i) :
    entropyW μ T (Finset.univ.image s) = rate μ T f := by
  unfold entropyW rate
  congr 1
  funext n
  congr 1
  rw [partitionEntropy, join_image, (hf.word hT.measurable n).integral_info]
  let A (w : Fin n → ι) := ⋂ i : Fin n, T^[i.val] ⁻¹' s (w i)
  have hA (w : Fin n → ι) : ∀ᵐ x ∂μ, x ∈ A w ↔ word T f n x = w := by
    have hall := ae_all_iff.mpr fun i : Fin n =>
      (hT.iterate i.val).quasiMeasurePreserving.ae (eventuallyEqSet_iff.mp (hs (w i)))
    filter_upwards [hall] with x hx
    rw [funext_iff]
    exact mem_iInter.trans (forall_congr' fun i => hx i)
  have hdup : (↑(Finset.univ : Finset (Fin n → ι)) : Set _).Pairwise
      (fun u v => A u = A v → negMulLog (μ (A u)).toReal = 0) := by
    intro u _ v _ huv he
    have h0 : μ (A u) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hA u, hA v] with x hu hv hx
      exact huv ((hu.mp hx).symm.trans (hv.mp (he ▸ hx)))
    simp [h0]
  rw [Finset.sum_image_of_pairwise_eq_zero hdup]
  exact Finset.sum_congr rfl fun w _ => congrArg negMulLog
    (measureReal_congr (eventuallyEqSet_iff.mpr (hA w)))

/-- A partition modulo null sets gives an exact finite observation with the same rate. -/
private theorem observable_of_partition (hT : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition μ P) :
    ∃ f : X → ↥P, Observable f ∧ entropyW μ T P = rate μ T f := by
  classical
  let s (i : ↥P) := (i : Set X)
  have hcov : ∀ᵐ x ∂μ, ∃ i : ↥P, x ∈ s i := by
    have hc : ∀ᵐ x ∂μ, x ∈ ⋃ A ∈ P, A := ae_iff.mpr hP.cover
    filter_upwards [hc] with x hx
    simpa [s] using hx
  obtain ⟨_, i₀, _⟩ := hcov.exists
  let pick (U : Set ↥P) := if h : U.Nonempty then h.choose else i₀
  let label (x : X) := {i : ↥P | x ∈ s i}
  let g := pick ∘ label
  have hlabel : Observable label := by
    intro U
    have he : cell label U = ⋂ i : ↥P, if i ∈ U then s i else (s i)ᶜ := by
      ext x
      simp only [cell, mem_ofPred_eq, Set.ext_iff, mem_iInter, label]
      apply forall_congr'
      intro i
      by_cases hi : i ∈ U <;> simp [hi]
    rw [he]
    exact .iInter fun i => by
      split
      · exact hP.measurable i i.property
      · exact (hP.measurable i i.property).compl
  have hobs : Observable g := fun i => hlabel.preimage (cell pick i)
  have hdis (i j : ↥P) : ∀ᵐ x ∂μ, x ∈ s i → x ∈ s j → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ => hij
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (hP.disjoint _ i.property _ j.property (fun h => hij (Subtype.ext h)))] with x hx
    exact fun hi hj => (hx ⟨hi, hj⟩).elim
  have hsg (i : ↥P) : s i =ᵐ[μ] cell g i := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hcov, ae_all_iff.mpr fun j => hdis j i] with x hx hx'
    have hne : (label x).Nonempty := hx
    have hm : x ∈ s (g x) := by
      change pick (label x) ∈ label x
      rw [show pick (label x) = hne.choose by exact dite_eq_left hne]
      exact hne.choose_spec
    exact ⟨hx' _ hm, fun he => (show g x = i from he) ▸ hm⟩
  have him : Finset.univ.image s = P := by ext; simp [s]
  have he := entropy_eq hT hobs s hsg
  rw [him] at he
  exact ⟨g, hobs, he⟩

/-- Every finite observation supplies a partition in the defining supremum. -/
private theorem partition_of_observable [Finite ι] (hT : MeasurePreserving T μ μ)
    (hf : Observable f) : ∃ P, IsMeasurablePartition μ P ∧ entropyW μ T P = rate μ T f := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.image (cell f), ?_, entropy_eq hT hf (cell f)
    (fun _ => eventuallyEqSet_iff.mpr (Eventually.of_forall fun _ => Iff.rfl))⟩
  constructor
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact hf i
  · apply (ae_iff (p := fun x => x ∈ ⋃ A ∈ Finset.univ.image (cell f), A)).mp
    exact Eventually.of_forall fun x => mem_iUnion₂.mpr
      ⟨cell f (f x), Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact Eventually.of_forall fun x hx => hne (congrArg (cell f)
      ((show f x = i from hx.1).symm.trans hx.2))

end MathlibExt.Dynamics.OrbitNames

/-!
## Counting nearby names

Weighting each changed letter by `exp (-t)` gives an upper bound on the number of names
with few changes. Lusin's theorem applied to an integer encoding of the alphabet ensures
that sufficiently close points outside a small exceptional set have the same label.
-/

namespace MathlibExt.Dynamics.OrbitNames

open _root_.MeasureTheory Filter Topology Real Set Function

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T S : X → X} {δ t κ : ℝ} {f : X → ι}

/-- Number of visits to the complement, as a sum of indicators. -/
private noncomputable def misses (T : X → X) (D : Set X) (n : ℕ) (x : X) : ℝ :=
  birkhoffSum T (Dᶜ.indicator (fun _ => (1 : ℝ))) n x

private lemma misses_measurable (hT : Measurable T) {D : Set X} (hD : MeasurableSet D) (n : ℕ) :
    Measurable (misses T D n) := by
  let g := Dᶜ.indicator (fun _ => (1 : ℝ))
  exact Finset.measurable_fun_sum (Finset.range n) (f := fun i x => g (T^[i] x))
    fun i _ => (measurable_const.indicator hD.compl).comp (hT.iterate i)

private lemma letter_sum [Fintype ι] [DecidableEq ι] (t : ℝ) (i : ι) :
    ∑ j : ι, exp (-t * (if i = j then 0 else 1)) ≤ exp (Fintype.card ι * exp (-t)) := by
  calc
    _ ≤ ∑ j : ι, (exp (-t) + if i = j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · simp [hij, (exp_pos _).le]
      · simp [hij]
    _ = Fintype.card ι * exp (-t) + 1 := by simp [Finset.sum_add_distrib]
    _ ≤ _ := add_one_le_exp _

private lemma weighted [Fintype ι] [DecidableEq ι] {n : ℕ} (t : ℝ) (w : Fin n → ι) :
    ∑ v : Fin n → ι, exp (-t * ∑ i, (if w i = v i then 0 else 1 : ℝ)) ≤
      exp (n * (Fintype.card ι * exp (-t))) := by
  simp_rw [Finset.mul_sum, exp_sum]
  rw [← Fintype.prod_sum (fun i : Fin n => fun j : ι =>
    exp (-t * (if w i = j then 0 else 1 : ℝ))), exp_nat_mul]
  exact (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => letter_sum t (w i))).trans_eq (by simp)

open Classical in
/-- An arbitrarily small positive exponential rate covers the Hamming ball if its
relative radius is sufficiently small. -/
private lemma sparse [Finite ι] (hk : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, ∀ w : Fin n → ι, ∀ F : Finset (Fin n → ι),
      (∀ v ∈ F, (∑ i, (if w i = v i then (0 : ℝ) else 1)) ≤ 2 * δ * n) →
      (F.card : ℝ) ≤ exp (κ * n) := by
  classical
  let := Fintype.ofFinite ι
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul (Fintype.card ι : ℝ)
  rw [mul_zero] at ht
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const (half_pos hk))).exists
  refine ⟨κ / (4*t), by positivity, ?_⟩
  intro n w F hF
  have hl (v : Fin n → ι) (hv : v ∈ F) : exp (-(κ / 2 * n)) ≤
      exp (-t * ∑ i, (if w i = v i then 0 else 1 : ℝ)) := by
    apply exp_le_exp.mpr
    have he : -(κ / 2 * n) = -t * (2 * (κ / (4*t)) * n) := by field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonpos_left (hF v hv) (neg_nonpos.mpr ht.le)
  have hb := (Finset.sum_le_sum hl).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ F) (fun _ _ _ => (exp_pos _).le)).trans (weighted t w))
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_right _ (exp_pos (-(κ / 2 * n)))
  refine hb.trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

/-- A finite measurable observation is locally constant at a uniform scale on a set of
arbitrarily large measure. -/
private lemma cores [Finite ι] {f : EuclideanSpace ℝ (Fin 2) → ι}
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] (hf : Observable f)
    (hd : 0 < δ) : ∃ D, MeasurableSet D ∧ μ.real Dᶜ < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ D, ∀ y ∈ D, dist y x ≤ η → f x = f y := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let g (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ((e (f x)).val : ℝ)
  have hm : Measurable g := hf.measurable_comp (fun i => ((e i).val : ℝ))
  obtain ⟨D, hD, hμ, hcont⟩ := MathlibExt.MeasureTheory.Function.Lusin.lusin (μ := μ) hm hd
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hcont) 1 zero_lt_one
  refine ⟨D, hD.measurableSet, ENNReal.toReal_lt_of_lt_ofReal hμ, r/2, half_pos hr, ?_⟩
  intro x hx y hy hxy
  have h := hu y hy x hx (hxy.trans_lt (half_lt_self hr))
  rw [Real.dist_eq, abs_lt] at h
  unfold g at h
  apply e.injective
  apply Fin.ext
  have h₁ : (e (f y)).val < (e (f x)).val + 1 := by
    exact_mod_cast (show ((e (f y)).val : ℝ) < (e (f x)).val + 1 by linarith)
  have h₂ : (e (f x)).val < (e (f y)).val + 1 := by
    exact_mod_cast (show ((e (f x)).val : ℝ) < (e (f y)).val + 1 by linarith)
  omega

omit [MeasurableSpace X] in
private lemma changes [DecidableEq ι] {n : ℕ} {x y : X} {D : Set X}
    (h : ∀ i : Fin n, T^[i.val] x ∈ D → T^[i.val] y ∈ D →
      word T f n x i = word T f n y i) :
    (∑ i, (if word T f n x i = word T f n y i then 0 else 1 : ℝ)) ≤
      misses T D n x + misses T D n y := by
  classical
  unfold misses birkhoffSum
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : T^[i.val] x ∈ D <;> by_cases hy : T^[i.val] y ∈ D
  · simp [h i hx hy, hx, hy]
  all_goals simp [hx, hy]; split <;> norm_num

/-- A set of points with small individual name masses has small total mass if the
points have matching labels at times when both are in the core. -/
private theorem sparse_mass [Finite ι] (hk : 0 < κ) (hf : Observable f) (hT : Measurable T)
    (hS : MeasurePreserving S μ μ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (D : Set X) (m n : ℕ) (r : ℝ) (U : Set X),
      (∀ x ∈ U, misses T D n (S^[m] x) ≤ δ * n) →
      (∀ x ∈ U, μ.real (cell (word T f n) (word T f n (S^[m] x))) ≤ exp (-(r * n))) →
      (∀ x ∈ U, ∀ y ∈ U, ∀ i : Fin n, T^[i.val] (S^[m] x) ∈ D → T^[i.val] (S^[m] y) ∈ D →
        word T f n (S^[m] x) i = word T f n (S^[m] y) i) →
      μ.real U ≤ exp (-((r - κ) * n)) := by
  classical
  obtain ⟨δ, hd, hc⟩ := sparse (ι := ι) hk
  refine ⟨δ, hd, ?_⟩
  intro D m n r U hm hb he
  rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simpa [h] using (exp_pos (-((r - κ) * n))).le
  let W := word T f n ∘ S^[m]
  let F := (Set.toFinite (W '' U)).toFinset
  have hcard : (F.card : ℝ) ≤ exp (κ * n) := by
    apply hc n (W x)
    intro v hv
    obtain ⟨y, hy, rfl⟩ := (Set.Finite.mem_toFinset _).mp hv
    refine (changes (he x hx y hy)).trans ?_
    linarith only [hm x hx, hm y hy]
  have hsub : U ⊆ ⋃ v ∈ F, cell W v := fun y hy =>
    mem_iUnion₂.mpr ⟨W y, (Set.Finite.mem_toFinset _).mpr ⟨y, hy, rfl⟩, rfl⟩
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hmass (v) (hv : v ∈ F) : μ.real (cell W v) ≤ exp (-(r * n)) := by
    obtain ⟨y, hy, rfl⟩ := (Set.Finite.mem_toFinset _).mp hv
    exact ((hS.iterate m).measureReal_preimage ((hf.word hT n) (W y)).nullMeasurableSet).le.trans
      (hb y hy)
  refine (Finset.sum_le_card_nsmul F _ _ hmass).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith

end MathlibExt.Dynamics.OrbitNames

/-!
## Derivatives along planar orbits

A quadratic remainder bounded exponentially in the length of an orbit segment allows us
to transfer expansion to differences of points at a scale depending on the segment length.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open Metric Real Function Filter Topology

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D[" T "," n "]" => fderiv ℝ (T^[n])

variable {K : Set E} {T S : E → E} {R Q : ℝ} {x y : E}

/-- Common bounds on a map, its derivative and its first-order error on an invariant set. -/
private structure Bounds (T : E → E) (K : Set E) (R : ℝ) : Prop where
  one : 1 ≤ R
  smooth : ContDiff ℝ 2 T
  maps : Set.MapsTo T K K
  deriv : ∀ x ∈ K, ‖fderiv ℝ T x‖ ≤ R
  lip : ∀ x ∈ K, ∀ y ∈ K, ‖T y - T x‖ ≤ R * ‖y - x‖
  error : ∀ x ∈ K, ∀ y ∈ K, ‖T y - T x - fderiv ℝ T x (y - x)‖ ≤ R * ‖y - x‖ ^ 2

/-- A single bound works for all pairs of points in a compact invariant set. -/
private theorem exists_bounds (hK : IsCompact K) (hT : ContDiff ℝ 2 T) (hm : Set.MapsTo T K K) :
    ∃ R, Bounds T K R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hc := isCompact_closedBall (0 : E) r
  have hv := convex_closedBall (0 : E) r
  obtain ⟨d, hd⟩ := hc.exists_bound_of_continuousOn
    (hT.continuous_fderiv (by norm_num)).continuousOn
  have hD : ContDiff ℝ 1 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  obtain ⟨c, hcl⟩ := hD.contDiffOn.exists_lipschitzOnWith one_ne_zero hv hc
  let R := max 1 (max d (c : ℝ))
  have hdR : d ≤ R := le_max_of_le_right (le_max_left _ _)
  have hcR : (c : ℝ) ≤ R := le_max_of_le_right (le_max_right _ _)
  have hdiff := hT.differentiable (by norm_num)
  refine ⟨R, le_max_left _ _, hT, hm, fun x hx => (hd x (hr hx)).trans hdR, ?_, ?_⟩
  · intro x hx y hy
    exact hv.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z)
      (fun z hz => (hd z hz).trans hdR) (hr hx) (hr hy)
  · intro x hx y hy
    rw [sq, ← mul_assoc]
    apply (hv.inter (convex_closedBall x (dist y x))).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hdiff z) _ ⟨hr hx, mem_closedBall_self dist_nonneg⟩
      ⟨hr hy, mem_closedBall.mpr le_rfl⟩
    intro z hz
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hcl.dist_le_mul z hz.1 x (hr hx)).trans
      (mul_le_mul hcR (mem_closedBall.mp hz.2) dist_nonneg (by positivity))

namespace Bounds

variable (h : Bounds T K R)
include h

private lemma pos : 0 < R := lt_of_lt_of_le zero_lt_one h.one

private lemma mono (hRQ : R ≤ Q) : Bounds T K Q where
  one := h.one.trans hRQ
  smooth := h.smooth
  maps := h.maps
  deriv x hx := (h.deriv x hx).trans hRQ
  lip x hx y hy := (h.lip x hx y hy).trans (by gcongr)
  error x hx y hy := (h.error x hx y hy).trans (by gcongr)

private lemma iter_smooth (n : ℕ) : ContDiff ℝ 2 (T^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => rw [iterate_succ']; exact h.smooth.comp ih

private lemma deriv_add (m n : ℕ) (x : E) :
    D[T,m + n] x = (D[T,n] (T^[m] x)).comp (D[T,m] x) := by
  rw [Nat.add_comm, iterate_add]
  exact fderiv_comp x ((h.iter_smooth n).differentiable (by norm_num) _)
    ((h.iter_smooth m).differentiable (by norm_num) _)

private lemma deriv_succ (n : ℕ) (x : E) :
    D[T,n+1] x = (fderiv ℝ T (T^[n] x)).comp (D[T,n] x) := by
  rw [h.deriv_add, iterate_one]

private lemma deriv_left (hs : Bounds S K Q) (hl : LeftInverse S T) (n : ℕ) (x : E) :
    (D[S,n] (T^[n] x)).comp (D[T,n] x) = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_comp x ((hs.iter_smooth n).differentiable (by norm_num) _)
    ((h.iter_smooth n).differentiable (by norm_num) _), (hl.iterate n).comp_eq_id, fderiv_id]

private lemma deriv_inverse (hs : Bounds S K Q) (hl : LeftInverse S T) (hr : LeftInverse T S)
    (n : ℕ) (x : E) : (D[T,n] x).inverse = D[S,n] (T^[n] x) := by
  apply ContinuousLinearMap.inverse_eq _ (h.deriv_left hs hl n x)
  simpa only [hl.iterate n x] using hs.deriv_left h hr n (T^[n] x)

private lemma norm_mul_ge_one (hs : Bounds S K Q) (hl : LeftInverse S T) (n : ℕ) (x : E) :
    1 ≤ ‖D[S,n] (T^[n] x)‖ * ‖D[T,n] x‖ := by
  simpa only [h.deriv_left hs hl n x, ContinuousLinearMap.norm_id] using
    (D[S,n] (T^[n] x)).opNorm_comp_le (D[T,n] x)

private lemma deriv_pos (hs : Bounds S K Q) (hl : LeftInverse S T) (n : ℕ) (x : E) :
    0 < ‖D[T,n] x‖ := by
  by_contra! hn
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hn)
    (zero_lt_one.trans_le (h.norm_mul_ge_one hs hl n x))

private lemma deriv_le (hx : x ∈ K) (n : ℕ) : ‖D[T,n] x‖ ≤ R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h.deriv_succ, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h.deriv _ (h.maps.iterate n hx)) ih (norm_nonneg _) h.pos.le)

private lemma lip_iterate (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
    ‖T^[n] y - T^[n] x‖ ≤ R ^ n * ‖y - x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.lip _ (h.maps.iterate n hx) _ (h.maps.iterate n hy)).trans
      (mul_le_mul_of_nonneg_left ih h.pos.le)

/-- Growth of the Taylor remainder for all lengths, without a uniform smallness assumption. -/
private theorem error_iterate (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
    ‖T^[n] y - T^[n] x - D[T,n] x (y - x)‖ ≤ (2 * R ^ 2) ^ n * ‖y - x‖ ^ 2 := by
  have hR := h.one
  have hp := h.pos
  induction n with
  | zero => simp
  | succ n ih =>
    let z := T^[n] x
    let w := T^[n] y
    let A := fderiv ℝ T z
    have hz : z ∈ K := h.maps.iterate n hx
    have hw : w ∈ K := h.maps.iterate n hy
    rw [iterate_succ_apply', iterate_succ_apply', h.deriv_succ, ContinuousLinearMap.comp_apply]
    have he : T w - T z - A (D[T,n] x (y - x)) =
        (T w - T z - A (w - z)) + A (w - z - D[T,n] x (y - x)) := by
      rw [map_sub A (w - z)]; abel
    rw [he]
    refine (norm_add_le_of_le (h.error z hz w hw) ((A.le_opNorm _).trans
      (mul_le_mul (h.deriv z hz) ih (norm_nonneg _) hp.le))).trans ?_
    have hs : ‖w - z‖ ^ 2 ≤ (2 * R ^ 2) ^ n * ‖y - x‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (h.lip_iterate hx hy n) 2).trans ?_
      rw [mul_pow, pow_right_comm]
      gcongr
      nlinarith [sq_nonneg R]
    rw [pow_succ' (2 * R ^ 2) n]
    calc
      _ ≤ R * ((2 * R ^ 2) ^ n * ‖y - x‖ ^ 2) + R * ((2 * R ^ 2) ^ n * ‖y - x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hs hp.le) le_rfl
      _ = 2 * R * (2 * R ^ 2) ^ n * ‖y - x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith

end Bounds
end MathlibExt.Dynamics.PlanarExpansion

/-!
## Limiting rates for the derivative and its inverse

Apply the subadditive ergodic theorem to both products. Invariance equates the averages
of the inverse product with those of the derivative along the reverse orbit.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open Real Function Filter Topology _root_.MeasureTheory
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D[" T "," n "]" => fderiv ℝ (T^[n])

variable {K : Set E} {T S : E → E} {R a b : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]

private lemma kingman_bound {X : ℕ → E → ℝ} (he : Ergodic T μ) (hs : μ Kᶜ = 0)
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ n, Measurable (X n))
    (hb : ∀ n, ∀ x ∈ K, |X n x| ≤ (n : ℝ) * C)
    (hsub : ∀ m n x, X (m + n) x ≤ X m x + X n (T^[m] x)) :
    ∃ a : ℝ, (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => X n x / n) atTop (𝓝 a)) ∧
      Tendsto (fun n : ℕ => (∫ x, X n x ∂μ) / n) atTop (𝓝 a) := by
  have hk : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hs
  let Y (n : ℕ) (x : E) := X n x + n * C
  have hint (n : ℕ) : Integrable (X n) μ := by
    apply (integrable_const ((n : ℝ) * C)).mono' (hm n).aestronglyMeasurable
    filter_upwards [hk] with x hx
    simpa only [Real.norm_eq_abs] using hb n x hx
  have hY (n : ℕ) : Integrable (Y n) μ := (hint n).add (integrable_const _)
  have hn (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ Y n x := by
    filter_upwards [hk] with x hx
    unfold Y
    linarith [(abs_le.mp (hb n x hx)).1]
  have ha (m n : ℕ) : ∀ᵐ x ∂μ, Y (m + n) x ≤ Y m x + Y n (T^[m] x) := by
    filter_upwards with x
    simp only [Y, Nat.cast_add]
    linarith [hsub m n x]
  obtain ⟨g, hg, hgi, hg'⟩ := StatMech.KingmanSigned.exists_invariant_limit_of_nonneg
    he.toMeasurePreserving hY hn ha
  obtain ⟨c, hgc⟩ := he.ae_eq_const_of_ae_eq_comp_ae hg.aestronglyMeasurable hgi
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => X n x / n) atTop (𝓝 (c - C)) := by
    filter_upwards [hg', hgc] with x hx heq
    change g x = c at heq
    rw [heq] at hx
    apply (hx.sub_const C).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    unfold Y
    field_simp
    ring
  refine ⟨c - C, ht, ?_⟩
  have hbd (n : ℕ) : ∀ᵐ x ∂μ, ‖X n x / (n : ℝ)‖ ≤ C := by
    filter_upwards [hk] with x hx
    by_cases hn : n = 0
    · simpa [hn]
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), mul_comm C]
    exact hb n x hx
  simpa only [integral_div, integral_const, probReal_univ, one_smul] using
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((hint n).div_const (n : ℝ)).aestronglyMeasurable) (integrable_const C) hbd ht

/-- Almost sure and mean exponential growth of a derivative, together with the same
almost sure rate for the derivative evaluated after traversing the reverse orbit. -/
private structure Rate (μ : Measure E) (T S : E → E) (a : ℝ) : Prop where
  direct : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => log ‖D[T,n] x‖ / n) atTop (𝓝 a)
  average : Tendsto (fun n : ℕ => (∫ x, log ‖D[T,n] x‖ ∂μ) / n) atTop (𝓝 a)
  reverse : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => log ‖D[T,n] (S^[n] x)‖ / n) atTop (𝓝 a)

namespace Bounds

variable (h : Bounds T K R) (hs : Bounds S K R) (hl : LeftInverse S T) (hr : LeftInverse T S)

include h in
private lemma meas_log (n : ℕ) : Measurable (fun x => log ‖D[T,n] x‖) :=
  ((h.iter_smooth n).continuous_fderiv (by norm_num)).norm.measurable.log

include h hs hl hr in
private lemma log_bound (n : ℕ) (x : E) (hx : x ∈ K) :
    |log ‖D[T,n] x‖| ≤ (n : ℝ) * log R := by
  rw [← log_pow]
  refine abs_le.mpr ⟨?_, log_le_log (h.deriv_pos hs hl n x) (h.deriv_le hx n)⟩
  have he := log_nonneg (h.norm_mul_ge_one hs hl n x)
  have hp := hs.deriv_pos h hr n (T^[n] x)
  rw [log_mul hp.ne' (h.deriv_pos hs hl n x).ne'] at he
  linarith [log_le_log hp (hs.deriv_le (h.maps.iterate n hx) n)]

include h hs hl hr in
private lemma integrable_log (hμ : μ Kᶜ = 0) (n : ℕ) : Integrable (fun x => log ‖D[T,n] x‖) μ := by
  apply (integrable_const ((n : ℝ) * log R)).mono' (h.meas_log n).aestronglyMeasurable
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ K from ae_iff.mpr hμ] with x hx
  rw [Real.norm_eq_abs]
  exact h.log_bound hs hl hr n x hx

include h hs hl in
private lemma subadd (m n : ℕ) (x : E) :
    log ‖D[T,m + n] x‖ ≤ log ‖D[T,m] x‖ + log ‖D[T,n] (T^[m] x)‖ := by
  rw [add_comm (log _), ← log_mul (h.deriv_pos hs hl _ _).ne' (h.deriv_pos hs hl _ _).ne']
  apply log_le_log (h.deriv_pos hs hl _ _)
  rw [h.deriv_add]
  exact ContinuousLinearMap.opNorm_comp_le _ _

include h hs hl hr in
/-- Existence and agreement of forward and reverse evaluations of the growth rate. -/
private theorem exists_rate (hμ : μ Kᶜ = 0) (he : Ergodic T μ) (he' : Ergodic S μ) :
    ∃ a, Rate μ T S a := by
  obtain ⟨a, ha, hav⟩ := kingman_bound he hμ (log_nonneg h.one) (h.meas_log)
    (h.log_bound hs hl hr) (h.subadd hs hl)
  let X (n : ℕ) (x : E) := log ‖D[T,n] (S^[n] x)‖
  have hm (n : ℕ) : Measurable (X n) := (h.meas_log n).comp (he'.measurable.iterate n)
  have hb (n : ℕ) (x : E) (hx : x ∈ K) : |X n x| ≤ n * log R :=
    h.log_bound hs hl hr n _ (hs.maps.iterate n hx)
  have hsub (m n : ℕ) (x : E) : X (m+n) x ≤ X m x + X n (S^[m] x) := by
    unfold X
    rw [Nat.add_comm m n, iterate_add_apply, add_comm (log _)]
    simpa only [hr.iterate n _] using h.subadd hs hl n m (S^[n] (S^[m] x))
  obtain ⟨b, hbr, hbv⟩ := kingman_bound he' hμ (log_nonneg h.one) hm hb hsub
  have hcomp (n : ℕ) : (∫ x, X n x ∂μ) = ∫ x, log ‖D[T,n] x‖ ∂μ :=
    StatMech.Kingman.integral_comp_measurePreserving _ (he'.toMeasurePreserving.iterate n) _
      (h.meas_log n).aestronglyMeasurable
  simp_rw [hcomp] at hbv
  obtain rfl := tendsto_nhds_unique hav hbv
  exact ⟨a, ha, hav, hbr⟩

end Bounds
end MathlibExt.Dynamics.PlanarExpansion

/-!
## Comparing expansion in the plane

We compare the expansion of a vector with the operator norm. The area formula bounds
both the change in this ratio on adding one factor and the loss in a product of two maps.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Op" => E →L[ℝ] E
local instance planeRank : Fact (Module.finrank ℝ E = 2) := ⟨finrank_euclideanSpace_fin⟩

private noncomputable def orient := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
local notation "ω" => orient.areaForm
local notation "J" => orient.rightAngleRotation

private lemma area_image (A : Op) (x y : E) :
    |ω (A x) (A y)| = |LinearMap.det A.toLinearMap| * |ω x y| := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [orient.areaForm_to_volumeForm, orient.areaForm_to_volumeForm,
    orient.volumeForm_robust' b, orient.volumeForm_robust' b, ← abs_mul,
    ← b.toBasis.det_comp]
  have h : ![A x, A y] = A.toLinearMap ∘ ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private lemma norm_mul_le (A : Op) (x y : E) :
    ‖A x‖ * ‖y‖ ≤ ‖x‖ * ‖A y‖ + ‖A‖ * |ω y x| := by
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖y‖ ^ 2 • x = ⟪y, x⟫ • y + ω y x • J y := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      orient.inner_rightAngleRotation_left, orient.inner_mul_inner_add_areaForm_mul_areaForm]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  calc
    _ = ‖A (‖y‖ ^ 2 • x)‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      ring
    _ ≤ |⟪y, x⟫| * ‖A y‖ + |ω y x| * ‖A (J y)‖ := by
      rw [h, map_add, map_smul, map_smul]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (⟪y, x⟫ • A y) (ω y x • A (J y))
    _ ≤ ‖y‖ * ‖x‖ * ‖A y‖ + |ω y x| * (‖A‖ * ‖J y‖) := by
      gcongr
      · exact abs_real_inner_le_norm y x
      · exact A.le_opNorm _
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring

private lemma op_bound (A : Op) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ x : E, ‖A x‖ * c ≤ d * ‖x‖) : ‖A‖ * c ≤ d := by
  rw [mul_comm, ← Real.norm_of_nonneg hc, ← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  rw [smul_apply, norm_smul, Real.norm_of_nonneg hc, mul_comm]
  exact h x

private lemma det_le (A D : Op) (hAD : ∀ x, A (D x) = x) (hD : 0 < ‖D‖) :
    |LinearMap.det A.toLinearMap| ≤ ‖A‖ / ‖D‖ := by
  rw [le_div_iff₀ hD, mul_comm]
  apply op_bound D (abs_nonneg _) (norm_nonneg _)
  intro x
  by_cases hx : D x = 0
  · simp [hx, mul_nonneg]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  calc
    _ = |ω (A (D x)) (A (J (D x)))| := by
      rw [area_image, orient.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq,
        abs_of_nonneg (sq_nonneg ‖D x‖)]
      ring
    _ ≤ ‖x‖ * (‖A‖ * ‖J (D x)‖) := by
      rw [hAD]
      exact (orient.abs_areaForm_le _ _).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring

/-- A large norm for the product `A ∘ B⁻¹` ensures that every vector expands in at least
one of the two directions relative to the operator norms of `A` and `B`. -/
private theorem product_le (A B D : Op) (hDB : ∀ x, D (B x) = x) (v : E)
    (hA : 0 < ‖A‖) (hB : 0 < ‖B‖) (hD : 0 < ‖D‖) :
    ‖A.comp D‖ / (‖A‖ * ‖D‖) * ‖v‖ ≤ ‖A v‖ / ‖A‖ + ‖B v‖ / ‖B‖ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply op_bound _ (norm_nonneg _) (by positivity)
  intro x
  have ha : |ω v (D x)| ≤ ‖D‖ / ‖B‖ * (‖B v‖ * ‖x‖) := by
    calc
      _ = |LinearMap.det D.toLinearMap| * |ω (B v) x| := by rw [← area_image, hDB]
      _ ≤ _ := mul_le_mul (det_le D B hDB hB) (orient.abs_areaForm_le _ _)
        (abs_nonneg _) (by positivity)
  refine (norm_mul_le A (D x) v).trans ?_
  calc
    _ ≤ ‖D‖ * ‖x‖ * ‖A v‖ + ‖A‖ * (‖D‖ / ‖B‖ * (‖B v‖ * ‖x‖)) := by
      gcongr
      exact D.le_opNorm _
    _ = _ := by field_simp

/-- Appending `L` to `A` decreases the relative expansion of `v` by at most an error
controlled by the norm of the inverse `D` of `A` and the norm of the longer product. -/
private theorem step_le (A D L : Op) (hAD : ∀ x, A (D x) = x) (v : E)
    (hA : 0 < ‖A‖) (hD : 0 < ‖D‖) (hLA : 0 < ‖L.comp A‖) :
    ‖A v‖ / ‖A‖ ≤ ‖(L.comp A) v‖ / ‖L.comp A‖ + ‖L‖ / (‖L.comp A‖ * ‖D‖) * ‖v‖ := by
  have hb : ‖L.comp A‖ * ‖A v‖ ≤ ‖A‖ * ‖(L.comp A) v‖ + ‖L‖ * (‖A‖ / ‖D‖ * ‖v‖) := by
    apply op_bound _ (norm_nonneg _) (by positivity)
    intro x
    refine (norm_mul_le L (A x) (A v)).trans ?_
    rw [area_image]
    calc
      _ ≤ ‖A‖ * ‖x‖ * ‖L (A v)‖ + ‖L‖ * (‖A‖ / ‖D‖ * (‖v‖ * ‖x‖)) := by
        gcongr
        · exact A.le_opNorm _
        · exact det_le A D hAD hD
        · exact orient.abs_areaForm_le _ _
      _ = _ := by rw [ContinuousLinearMap.comp_apply]; ring
  field_simp at hb ⊢
  linarith only [hb]

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Choice of an expanding time direction

If both derivative products have the expected growth, one test across the origin suffices
to choose a direction of expansion. The same choice works at all subsequent lengths,
provided that the initial distance is small enough for the length in question.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open Real Function Filter Topology
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D[" T "," n "]" => fderiv ℝ (T^[n])

variable {K : Set E} {T S : E → E} {R a b ε : ℝ} {x y : E} {N : ℕ}

/-- The finite precision required for all lengths in the chosen direction. -/
private def Expands (T : E → E) (a c : ℝ) (N : ℕ) (x y : E) : Prop :=
  ∀ n : ℕ, N ≤ n → dist y x ≤ exp (-(c * n)) →
    exp (a * n) * dist y x ≤ dist (T^[n] y) (T^[n] x)

private def SmallLoss (R ε : ℝ) (N : ℕ) : Prop := ∀ n : ℕ, N ≤ n →
  2 ≤ exp (ε * n) ∧ R * exp (-(ε * n)) ≤ 1 - exp (-(5 * ε))

private lemma eventually_smallLoss (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, SmallLoss R ε N := by
  have ht : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have hm := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul R
  rw [mul_zero] at hm
  have hp : 0 < 1 - exp (-(5 * ε)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_exp_atTop.comp ht).eventually
    (eventually_ge_atTop 2)).and (hm.eventually_le_const hp))
  exact eventually_atTop.mpr ⟨N, fun m hm n hn => hN n (hm.trans hn)⟩

private lemma ratio_loss (hn : SmallLoss R ε N) {n : ℕ} (h : N ≤ n) :
    exp (-(5 * ε * (↑n + 1))) + R / exp (6 * ε * n) ≤ exp (-(5 * ε * n)) := by
  have hv := mul_le_mul_of_nonneg_left (hn n h).2 (exp_pos (-(5 * ε * n))).le
  rw [mul_sub, mul_one, ← exp_add, ← mul_assoc, mul_comm _ R, mul_assoc, ← exp_add] at hv
  rw [div_eq_mul_inv, ← exp_neg, show -(5 * ε * (↑n + 1)) = -(5 * ε * n) + -(5 * ε) by ring,
    show -(6 * ε * n) = -(5 * ε * n) + -(ε * n) by ring]
  linarith only [hv]

private lemma propagates (h : Bounds T K R) (hs : Bounds S K R)
    (hl : LeftInverse S T) (hr : LeftInverse T S) (hx : x ∈ K)
    (hε : 0 < ε) (ha : 7 * ε ≤ a) (hn : SmallLoss R ε N)
    (hF : ∀ n : ℕ, N ≤ n → exp ((a - ε) * n) ≤ ‖D[T,n] x‖)
    (hI : ∀ n : ℕ, N ≤ n → exp (3 * ε * n) ≤ ‖D[S,n] (T^[n] x)‖)
    (v : E) (hv : exp (-(5 * ε * N)) * ‖v‖ ≤ ‖D[T,N] x v‖ / ‖D[T,N] x‖) :
    ∀ n : ℕ, N ≤ n → exp (-(5 * ε * n)) * ‖v‖ ≤ ‖D[T,n] x v‖ / ‖D[T,n] x‖ := by
  intro n hN
  induction n, hN using Nat.le_induction with
  | base => exact hv
  | succ n hN ih =>
    have hinv : ∀ z, D[T,n] x (D[S,n] (T^[n] x) z) = z := by
      intro z
      have he := hs.deriv_left h hr n (T^[n] x)
      rw [hl.iterate n x] at he
      exact DFunLike.congr_fun he z
    have hp := h.deriv_pos hs hl (n+1) x
    rw [h.deriv_succ] at hp
    have hv' := step_le _ _ _ hinv v (h.deriv_pos hs hl n x)
      (hs.deriv_pos h hr n (T^[n] x)) hp
    rw [← h.deriv_succ] at hv'
    have hden : exp (6 * ε * n) ≤ ‖D[T,n+1] x‖ * ‖D[S,n] (T^[n] x)‖ := by
      refine le_trans ?_ (mul_le_mul (hF _ (Nat.le_succ_of_le hN)) (hI _ hN)
        (exp_pos _).le (norm_nonneg _))
      rw [← exp_add, exp_le_exp, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
        mul_nonneg hε.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have hcoef := div_le_div₀ h.pos.le (h.deriv _ (h.maps.iterate n hx)) (exp_pos _) hden
    have he := mul_le_mul_of_nonneg_right (ratio_loss hn hN) (norm_nonneg v)
    rw [Nat.cast_succ]
    linarith only [he, ih, hv', mul_le_mul_of_nonneg_right hcoef (norm_nonneg v)]

private lemma expands_of_ratio (h : Bounds T K R) (hs : Bounds S K R)
    (hl : LeftInverse S T) (hr : LeftInverse T S) (hx : x ∈ K) (hy : y ∈ K)
    (hε : 0 < ε) (ha : 7 * ε ≤ a) (hn : SmallLoss R ε N)
    (hF : ∀ n : ℕ, N ≤ n → exp ((a - ε) * n) ≤ ‖D[T,n] x‖)
    (hI : ∀ n : ℕ, N ≤ n → exp (3 * ε * n) ≤ ‖D[S,n] (T^[n] x)‖)
    (hv : exp (-(5 * ε * N)) * ‖y - x‖ ≤ ‖D[T,N] x (y - x)‖ / ‖D[T,N] x‖) :
    Expands T (a - 7 * ε) (log (2 * R ^ 2)) N x y := by
  intro n hn' hd
  rw [dist_eq_norm] at hd
  rw [dist_eq_norm, dist_eq_norm]
  have hR := h.pos
  have ht : (2 * R ^ 2) ^ n * ‖y - x‖ ≤ 1 := by
    rw [mul_comm _ (n : ℝ), exp_neg, exp_nat_mul, exp_log (by positivity)] at hd
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 * R ^ 2) ^ n)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have he := h.error_iterate hx hy n
  rw [sq ‖y - x‖, ← mul_assoc] at he
  have her := he.trans (mul_le_of_le_one_left (norm_nonneg _) ht)
  have hh := (le_div_iff₀ (h.deriv_pos hs hl n x)).mp
    (propagates h hs hl hr hx hε ha hn hF hI _ hv n hn')
  have he' : (exp ((a - 7 * ε) * n) + 1) * ‖y - x‖ ≤ ‖D[T,n] x (y - x)‖ := by
    refine le_trans ?_ hh
    rw [mul_right_comm _ ‖y - x‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hF n hn') (exp_pos _).le)
    rw [← exp_add, show -(5 * ε * n) + (a - ε) * n = ε * n + (a - 7 * ε) * n by ring,
      exp_add]
    have hp : 1 ≤ exp ((a - 7 * ε) * n) :=
      one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg _))
    nlinarith only [hp, mul_le_mul_of_nonneg_right (hn n hn').1 (exp_pos ((a - 7 * ε) * n)).le]
  have hh' := norm_le_norm_add_norm_sub (T^[n] y - T^[n] x) (D[T,n] x (y - x))
  linarith only [he', hh', her]

private lemma initial (h : Bounds T K R) (hs : Bounds S K R)
    (hl : LeftInverse S T) (hr : LeftInverse T S) (hn : SmallLoss R ε N)
    (hF : ‖D[T,N] x‖ ≤ exp ((a + ε) * N))
    (hI : ‖D[T,N] (S^[N] x)‖ ≤ exp ((a + ε) * N))
    (hcross : exp ((a - ε) * ((N + N : ℕ) : ℝ)) ≤ ‖D[T,N + N] (S^[N] x)‖) (v : E) :
    exp (-(5 * ε * N)) * ‖v‖ ≤ ‖D[T,N] x v‖ / ‖D[T,N] x‖ ∨
    exp (-(5 * ε * N)) * ‖v‖ ≤ ‖D[S,N] x v‖ / ‖D[S,N] x‖ := by
  have hh := product_le (D[T,N] x) (D[S,N] x) (D[T,N] (S^[N] x))
    (fun z => DFunLike.congr_fun (hs.deriv_left h hr N x) z) v
    (h.deriv_pos hs hl N x) (hs.deriv_pos h hr N x) (h.deriv_pos hs hl N _)
  rw [h.deriv_add, hr.iterate N x] at hcross
  have hh' := div_le_div₀ (le_trans (exp_pos _).le hcross) hcross
    (mul_pos (h.deriv_pos hs hl N x) (h.deriv_pos hs hl N (S^[N] x)))
    (mul_le_mul hF hI (norm_nonneg _) (exp_pos _).le)
  rw [← exp_add, ← exp_sub, Nat.cast_add,
    show (a - ε) * (↑N + ↑N) - ((a + ε) * ↑N + (a + ε) * ↑N) =
      ε * N + -(5 * ε * N) by ring, exp_add] at hh'
  have h2 := (mul_le_mul_of_nonneg_right (hn N le_rfl).1 (exp_pos _).le).trans hh'
  have h3 := (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)).trans hh
  by_contra! hf
  linarith only [h3, hf.1, hf.2]

/-- At each sufficiently long scale, two-sided derivative bounds together with a single
estimate for the doubled interval imply a consistent direction of expansion for each pair. -/
private theorem eventually_expands (h : Bounds T K R) (hs : Bounds S K R)
    (hl : LeftInverse S T) (hr : LeftInverse T S) (hε : 0 < ε)
    (ha : 7 * ε ≤ a) (hb : 7 * ε ≤ b) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ K,
      (∀ n : ℕ, N ≤ n → exp ((a - ε) * n) ≤ ‖D[T,n] x‖) →
      (∀ n : ℕ, N ≤ n → exp ((b - ε) * n) ≤ ‖D[S,n] x‖) →
      (∀ n : ℕ, N ≤ n → exp (3 * ε * n) ≤ ‖D[S,n] (T^[n] x)‖) →
      (∀ n : ℕ, N ≤ n → exp (3 * ε * n) ≤ ‖D[T,n] (S^[n] x)‖) →
      ‖D[T,N] x‖ ≤ exp ((a + ε) * N) → ‖D[T,N] (S^[N] x)‖ ≤ exp ((a + ε) * N) →
      exp ((a - ε) * ((N + N : ℕ) : ℝ)) ≤ ‖D[T,N + N] (S^[N] x)‖ →
      ∀ y ∈ K, Expands T (a - 7 * ε) (log (2 * R ^ 2)) N x y ∨
        Expands S (b - 7 * ε) (log (2 * R ^ 2)) N x y := by
  filter_upwards [eventually_smallLoss R hε] with N hn
  intro x hx hT hS hiT hiS hF hI hc y hy
  rcases initial h hs hl hr hn hF hI hc (y - x) with h₁ | h₂
  · exact Or.inl (expands_of_ratio h hs hl hr hx hy hε ha hn hT hiT h₁)
  · exact Or.inr (expands_of_ratio hs h hr hl hx hy hε hb hn hS hiS h₂)

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Uniform estimates on sets of large measure

A segment of twice the test length starting at a typical past point gives the product
estimate across the origin. The choice of scale for the Taylor estimate is independent
of the exceptional measure.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open Real Function Filter Topology _root_.MeasureTheory Set
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D[" T "," n "]" => fderiv ℝ (T^[n])

variable {K : Set E} {T S : E → E} {R a b ε δ : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]

/-- Uniformize an almost sure eventual bound on a measurable set of arbitrarily large mass. -/
private lemma uniform_tail {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {P : ℕ → α → Prop} (hm : ∀ n, MeasurableSet {x | P n x})
    (he : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, P n x) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ G : Set α, MeasurableSet G ∧ ν.real Gᶜ < δ ∧
      ∀ x ∈ G, ∀ n, N ≤ n → P n x := by
  let A (N : ℕ) := {x | ∀ n, N ≤ n → P n x}
  have hm' (N : ℕ) : MeasurableSet (A N) := by
    simp only [A, ofPred_forall]
    exact .iInter fun n => .iInter fun _ => hm n
  have hmono : Antitone fun N => (A N)ᶜ := fun _ _ h =>
    compl_subset_compl.mpr fun _ hx n hn => hx n (le_trans h hn)
  have he' : ν (⋂ n, (A n)ᶜ) = 0 := by
    rw [← compl_iUnion]
    apply (ae_iff (p := fun x => x ∈ ⋃ i, A i)).mp
    filter_upwards [he] with x hx
    exact mem_iUnion.mpr (eventually_atTop.mp hx)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hm' n).compl.nullMeasurableSet)
    hmono ⟨0, measure_ne_top _ _⟩
  rw [he'] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds hd)] with N hN
  exact ⟨A N, hm' N, hN, fun _ h => h⟩

private lemma eventual_norm {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (ht : Tendsto (fun n : ℕ => log (u n) / n) atTop (𝓝 a)) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp ((a - ε) * n) ≤ u n ∧ u n ≤ exp ((a + ε) * n) := by
  filter_upwards [eventually_gt_atTop 0, ht.eventually_const_le (sub_lt_self a he),
    ht.eventually_le_const (lt_add_of_pos_right a he)] with n hn h₁ h₂
  have hp : 0 < (n : ℝ) := by positivity
  exact ⟨(le_log_iff_exp_le (hu n)).mp ((le_div_iff₀ hp).mp h₁),
    (log_le_iff_le_exp (hu n)).mp ((div_le_iff₀ hp).mp h₂)⟩

/-- A measurable set on which every pair admits a consistent choice of expanding direction
for all sufficiently long segments, at the stated length-dependent precision. -/
private theorem exists_expanding_set (h : Bounds T K R) (hs : Bounds S K R)
    (hl : LeftInverse S T) (hr : LeftInverse T S) (hK : IsCompact K)
    (hμ : μ Kᶜ = 0) (hp : MeasurePreserving S μ μ) (ha : Rate μ T S a) (hb : Rate μ S T b)
    (he : 0 < ε) (hea : 7 * ε ≤ a) (heb : 7 * ε ≤ b) (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ G ⊆ K, MeasurableSet G ∧ μ.real Gᶜ < δ ∧ ∀ x ∈ G, ∀ y ∈ K,
      Expands T (a - 7 * ε) (log (2 * R ^ 2)) N x y ∨
      Expands S (b - 7 * ε) (log (2 * R ^ 2)) N x y := by
  let P (n : ℕ) (x : E) := x ∈ K ∧ exp ((a - ε) * n) ≤ ‖D[T,n] x‖ ∧
    ‖D[T,n] x‖ ≤ exp ((a + ε) * n) ∧ exp ((b - ε) * n) ≤ ‖D[S,n] x‖ ∧
    exp (3 * ε * n) ≤ ‖D[T,n] (S^[n] x)‖ ∧ ‖D[T,n] (S^[n] x)‖ ≤ exp ((a + ε) * n) ∧
    exp (3 * ε * n) ≤ ‖D[S,n] (T^[n] x)‖
  have hm (n : ℕ) : MeasurableSet {x | P n x} := by
    have hmT := ((h.iter_smooth n).continuous_fderiv (by norm_num)).norm.measurable
    have hmS := ((hs.iter_smooth n).continuous_fderiv (by norm_num)).norm.measurable
    have hmT' := hmT.comp (hs.iter_smooth n).continuous.measurable
    have hmS' := hmS.comp (h.iter_smooth n).continuous.measurable
    exact hK.measurableSet.inter ((measurableSet_le measurable_const hmT).inter
      ((measurableSet_le hmT measurable_const).inter ((measurableSet_le measurable_const hmS).inter
        ((measurableSet_le measurable_const hmT').inter
          ((measurableSet_le hmT' measurable_const).inter
          (measurableSet_le measurable_const hmS'))))))
  have hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, P n x := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ K from ae_iff.mpr hμ, ha.direct, hb.direct,
      ha.reverse, hb.reverse] with x hx h₁ h₂ h₃ h₄
    filter_upwards [eventual_norm (fun n => h.deriv_pos hs hl n x) h₁ he,
      eventual_norm (fun n => hs.deriv_pos h hr n x) h₂ he,
      eventual_norm (fun n => h.deriv_pos hs hl n (S^[n] x)) h₃ he,
      eventual_norm (fun n => hs.deriv_pos h hr n (T^[n] x)) h₄ he] with n h₁ h₂ h₃ h₄
    refine ⟨hx, h₁.1, h₁.2, h₂.1, le_trans ?_ h₃.1, h₃.2, le_trans ?_ h₄.1⟩ <;>
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  obtain ⟨N, hN, ⟨U, hu, hmass, ht⟩, hsep⟩ := ((eventually_gt_atTop 0).and
    ((uniform_tail hm hev (half_pos hd)).and (eventually_expands h hs hl hr he hea heb))).exists
  refine ⟨N, hN, U ∩ S^[N] ⁻¹' U, fun x hx => (ht x hx.1 N le_rfl).1,
    hu.inter (hu.preimage (hp.iterate N).measurable), ?_, ?_⟩
  · rw [compl_inter, ← preimage_compl]
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    rw [(hp.iterate N).measureReal_preimage hu.compl.nullMeasurableSet]
    linarith
  · intro x hx
    have hx' := ht x hx.1
    exact hsep x (hx' N le_rfl).1 (fun n hn => (hx' n hn).2.1)
      (fun n hn => (hx' n hn).2.2.2.1) (fun n hn => (hx' n hn).2.2.2.2.2.2)
      (fun n hn => (hx' n hn).2.2.2.2.1) (hx' N le_rfl).2.2.1 (hx' N le_rfl).2.2.2.2.2.1
      (ht _ hx.2 (N + N) (Nat.le_add_right _ _)).2.1

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Upper estimates for distances along orbits

Summing the log distance increments over all starting times for a fixed block length
leaves only two short sums at the ends. The Taylor estimate requires closeness at the
start of a block, not throughout it.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open Real Function Filter Topology _root_.MeasureTheory Finset
open MathlibExt.Dynamics.Ergodic.BirkhoffWanted
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D[" T "," n "]" => fderiv ℝ (T^[n])

variable {K : Set E} {T S : E → E} {R a A δ η : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]

private lemma slide (u : ℕ → ℝ) (l n : ℕ) :
    ∑ i ∈ range n, (u (l + i) - u i) = ∑ j ∈ range l, (u (n + j) - u j) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  have he := sum_range_add u l n
  rw [Nat.add_comm, sum_range_add u n l] at he
  linarith

private lemma sliding_bound (u g : ℕ → ℝ) {l n : ℕ} (hl : 0 < l) {c r t : ℝ}
    (hr : 0 ≤ r) (hb : ∀ i j : ℕ, |u (i+j) - u i| ≤ j * r)
    (hstep : ∀ i < n, u (l+i) - u i ≤ g i + t * l)
    (havg : ∑ i ∈ range n, g i ≤ c * l * n) :
    u n ≤ u 0 + (c + t) * n + 2 * l * r := by
  have hh : (l : ℝ) * (u n - u 0 - 2 * l * r) ≤ c * l * n + n * (t * l) := by
    calc
      _ = ∑ _i ∈ range l, (u n - u 0 - 2 * l * r) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range l, (u (n+j) - u j) := by
        apply sum_le_sum
        intro j hj
        have hj' : (j : ℝ) ≤ l := by exact_mod_cast (mem_range.mp hj).le
        have hu := (abs_le.mp (hb 0 j)).2
        rw [zero_add] at hu
        linarith [(abs_le.mp (hb n j)).1, mul_le_mul_of_nonneg_right hj' hr]
      _ = ∑ i ∈ range n, (u (l+i) - u i) := (slide _ _ _).symm
      _ ≤ ∑ i ∈ range n, (g i + t * l) := sum_le_sum fun i hi => hstep i (mem_range.mp hi)
      _ ≤ _ := by simpa [sum_add_distrib] using add_le_add_left havg (n * (t * l))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (l : ℝ))
  linarith only [hh]

namespace Bounds

variable (h : Bounds T K R) (hs : Bounds S K R) (hl : LeftInverse S T)
  (hr : LeftInverse T S) {x y : E}

include h hs hl in
private lemma distance_increment (hx : x ∈ K) (hy : y ∈ K) (hne : y ≠ x) (i j : ℕ) :
    |log ‖T^[i+j] y - T^[i+j] x‖ - log ‖T^[i] y - T^[i] x‖| ≤ j * log R := by
  have hp := h.pos
  have hu (k : ℕ) := norm_sub_pos_iff.mpr ((hl.iterate k).injective.ne hne)
  have hu' := hu (i+j)
  have h₁ := h.lip_iterate (h.maps.iterate i hx) (h.maps.iterate i hy) j
  have h₂ := hs.lip_iterate (h.maps.iterate (i+j) hx) (h.maps.iterate (i+j) hy) j
  rw [Nat.add_comm, iterate_add_apply, iterate_add_apply] at hu' h₂ ⊢
  rw [hl.iterate j _, hl.iterate j _] at h₂
  have h₃ := log_le_log hu' h₁
  have h₄ := log_le_log (hu i) h₂
  rw [log_mul (by positivity) (hu i).ne', log_pow] at h₃
  rw [log_mul (by positivity) hu'.ne', log_pow] at h₄
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

include h hs hl in
private lemma block_estimate {l : ℕ} (hl' : 0 < l) {t : ℝ} (ht : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ y ∈ K, y ≠ x → ‖y - x‖ ≤ η →
      log ‖T^[l] y - T^[l] x‖ - log ‖y - x‖ ≤ log ‖D[T,l] x‖ + t * l := by
  have hp := h.pos
  have he : 0 < exp (t * l) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  refine ⟨(exp (t * l) - 1) / R ^ l / (2 * R ^ 2) ^ l, by positivity, ?_⟩
  intro x hx y hy hne hd
  have hyx := norm_sub_pos_iff.mpr hne
  have ha := h.deriv_pos hs hl l x
  have hu := norm_sub_pos_iff.mpr ((hl.iterate l).injective.ne hne)
  have hi : 1 / R ^ l ≤ ‖D[T,l] x‖ := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (h.norm_mul_ge_one hs hl l x).trans
      (mul_le_mul_of_nonneg_right (hs.deriv_le (h.maps.iterate l hx) l) ha.le)
  have he' : (2 * R ^ 2) ^ l * ‖y - x‖ ≤ (exp (t * l) - 1) * ‖D[T,l] x‖ := by
    rw [mul_comm]
    refine ((le_div_iff₀ (by positivity)).mp hd).trans ?_
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi he.le
  rw [sub_le_iff_le_add, log_le_iff_le_exp hu, exp_add, exp_add, exp_log ha, exp_log hyx]
  have herr := h.error_iterate hx hy l
  have hnorm := norm_le_norm_add_norm_sub (D[T,l] x (y - x)) (T^[l] y - T^[l] x)
  rw [norm_sub_rev (D[T,l] x (y - x))] at hnorm
  linarith only [herr, hnorm, (D[T,l] x).le_opNorm (y - x),
    mul_le_mul_of_nonneg_right he' hyx.le]

include h hs hl in
private lemma control (hx : x ∈ K) (hy : y ∈ K) (hne : y ≠ x)
    {l N : ℕ} (hl' : 0 < l) {c t : ℝ} (hct : c + t = A)
    (hstep : ∀ z ∈ K, ∀ w ∈ K, w ≠ z → ‖w - z‖ ≤ η →
      log ‖T^[l] w - T^[l] z‖ - log ‖w - z‖ ≤ log ‖D[T,l] z‖ + t * l)
    (hav : ∀ n : ℕ, N ≤ n → birkhoffAverage ℝ T (fun z => log ‖D[T,l] z‖) n x ≤ c * l)
    (hN : 0 < N) (n : ℕ) (hd : ∀ i < n, ‖T^[i] y - T^[i] x‖ ≤ η) :
    log ‖T^[n] y - T^[n] x‖ ≤ log ‖y - x‖ + A * n +
      (2 * l * log R + N * (log R + |A|)) := by
  have hlog := log_nonneg h.one
  let u (i : ℕ) := log ‖T^[i] y - T^[i] x‖
  have hb := h.distance_increment hs hl hx hy hne
  by_cases hn : N ≤ n
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn
    have hav' := hav n hn
    rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ hn', mul_comm, birkhoffSum] at hav'
    have ht := sliding_bound u (fun i => log ‖D[T,l] (T^[i] x)‖) hl' hlog hb
      (fun i hi => by
        dsimp [u]
        rw [iterate_add_apply, iterate_add_apply]
        exact hstep _ (h.maps.iterate i hx) _ (h.maps.iterate i hy)
          ((hl.iterate i).injective.ne hne) (hd i hi)) hav'
    rw [hct] at ht
    have hnn : 0 ≤ (N : ℝ) * (log R + |A|) := by positivity
    exact ht.trans (by simp only [u, iterate_zero_apply]; linarith)
  · have hv := (abs_le.mp (hb 0 n)).2
    simp only [zero_add, iterate_zero_apply] at hv
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (not_le.mp hn).le
    linarith only [hv, mul_le_mul_of_nonneg_right hn' (add_nonneg hlog (abs_nonneg A)),
      mul_le_mul_of_nonneg_left (neg_le_abs A) (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
      mul_nonneg (Nat.cast_nonneg l : 0 ≤ (l : ℝ)) hlog]

include h hs hl hr in
/-- At any rate strictly above the Lyapunov exponent, points starting sufficiently close
track the orbit at that rate. The prefactor is uniform outside an arbitrarily small set. -/
private theorem distance_on (hμ : μ Kᶜ = 0) (he : Ergodic T μ) (ha : Rate μ T S a)
    (hA : a < A) (hd : 0 < δ) :
    ∃ G : Set E, MeasurableSet G ∧ μ.real Gᶜ < δ ∧ ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ x ∈ G, x ∈ K → ∀ y ∈ K, ∀ n : ℕ, C * exp (max 0 A * n) * dist y x ≤ η →
        dist (T^[n] y) (T^[n] x) ≤ C * exp (A * n) * dist y x := by
  obtain ⟨c, hac, hcA⟩ := exists_between hA
  obtain ⟨l, hl', hmean⟩ := ((eventually_gt_atTop 0).and
    (ha.average.eventually (gt_mem_nhds hac))).exists
  obtain ⟨η, hη, hstep⟩ := h.block_estimate hs hl hl' (sub_pos.mpr hcA)
  let g (x : E) := log ‖D[T,l] x‖
  have hmean' : (∫ x, g x ∂μ) < c * l := (div_lt_iff₀ (by positivity)).mp hmean
  have hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, birkhoffAverage ℝ T g n x ≤ c * l := by
    filter_upwards [birkhoff_pointwise_ergodic he (h.integrable_log hs hl hr hμ l)] with x hx
    exact hx.eventually_le_const hmean'
  have hm (n : ℕ) : MeasurableSet {x | birkhoffAverage ℝ T g n x ≤ c * l} :=
    measurableSet_le (StatMech.BirkhoffAE.measurable_birkhoffAverage he.measurable
      (h.meas_log l) n) measurable_const
  obtain ⟨N, hN, G, hG, hmass, hav⟩ := ((eventually_gt_atTop 0).and (uniform_tail hm hev hd)).exists
  let B := 2 * l * log R + N * (log R + |A|)
  refine ⟨G, hG, hmass, exp B, η, exp_pos _, hη, ?_⟩
  intro x hx hx' y hy n
  by_cases hne : y = x
  · subst y; simp
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hd'
    have hsmall (i : ℕ) (hi : i < n) : ‖T^[i] y - T^[i] x‖ ≤ η := by
      have hm' : exp B * exp (max 0 A * i) * dist y x ≤ η := by
        refine le_trans ?_ hd'
        gcongr
      rw [← dist_eq_norm]
      refine (ih i hi hm').trans (le_trans ?_ hm')
      gcongr
      exact le_max_right _ _
    have hctl := h.control hs hl hx' hy hne hl' (show c + (A - c) = A by ring)
      hstep (hav x hx) hN n hsmall
    rw [dist_eq_norm, dist_eq_norm]
    have hh := exp_le_exp.mpr hctl
    rw [exp_log (norm_sub_pos_iff.mpr ((hl.iterate n).injective.ne hne)), exp_add, exp_add,
      exp_log (norm_sub_pos_iff.mpr hne)] at hh
    exact hh.trans_eq (by unfold B; ring)

include h hs hl hr in
/-- A strictly negative upper growth rate forces an atom. A neighborhood of a typical
support point shrinks under iteration while its measure is preserved. -/
private theorem atom_of_negative (hK : IsCompact K) (hμ : μ Kᶜ = 0) (he : Ergodic T μ)
    (ha : Rate μ T S a) (hn : a < 0) : ∃ z ∈ K, 0 < μ {z} := by
  obtain ⟨A, hA, hA'⟩ := exists_between hn
  obtain ⟨G, _, hm, C, η, hC, hη, hav⟩ := h.distance_on hs hl hr hμ he ha hA zero_lt_one
  have hex : ∃ x ∈ G, x ∈ K ∧ x ∈ μ.support := by
    by_contra! hbad
    have hg : ∀ᵐ x ∂μ, x ∈ Gᶜ := by
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ K from ae_iff.mpr hμ,
        show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae] with x hx hsup
      exact fun hG => hbad x hG hx hsup
    have hfull := measure_inter_conull (s := Set.univ) (t := Gᶜ) (μ := μ) (ae_iff.mp hg)
    rw [Set.univ_inter, measure_univ] at hfull
    simp [measureReal_def, hfull] at hm
  obtain ⟨x, hx, hxK, hxS⟩ := hex
  let r := η / C
  have hr' : 0 < r := by unfold r; positivity
  have hpos := (Measure.mem_support_iff_forall x).mp hxS _ (Metric.ball_mem_nhds x hr')
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => T^[n] x)
    (fun n => h.maps.iterate n hxK)
  refine ⟨z, hz, lt_of_lt_of_le hpos ?_⟩
  rw [Set.measure_eq_iInf_isOpen {z} μ]
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun ho => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hU (Set.mem_singleton z)))
  have hp : Tendsto (fun n => C * exp (A * (φ n : ℝ)) * r) atTop (𝓝 0) := by
    have ht := tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).const_mul_atTop_of_neg hA')
    simpa using (ht.const_mul C).mul_const r
  obtain ⟨n, hn₁, hn₂⟩ := ((hp.eventually (gt_mem_nhds (half_pos hε))).and
    (hlim.eventually (Metric.ball_mem_nhds z (half_pos hε)))).exists
  rw [← measure_inter_conull (s := Metric.ball x r) hμ,
    ← (he.toMeasurePreserving.iterate (φ n)).measure_preimage ho.measurableSet.nullMeasurableSet]
  apply measure_mono
  rintro y ⟨hy, hyK⟩
  have hy' := Metric.mem_ball.mp hy
  have hsmall : C * exp (max 0 A * (φ n : ℝ)) * dist y x ≤ η := by
    rw [max_eq_left hA'.le, zero_mul, exp_zero, mul_one, mul_comm]
    exact (le_div_iff₀ hC).mp hy'.le
  apply hball
  apply Metric.mem_ball.mpr
  refine (dist_triangle _ (T^[φ n] x) _).trans_lt ?_
  have h₁ := (hav x hx hxK y hyK (φ n) hsmall).trans
    (mul_le_mul_of_nonneg_left hy'.le (mul_pos hC (exp_pos _)).le)
  exact (add_lt_add (h₁.trans_lt hn₁) (Metric.mem_ball.mp hn₂)).trans_eq (add_halves ε)

end Bounds
end MathlibExt.Dynamics.PlanarExpansion

/-!
## Hausdorff dimension bounds at exponential scales

Positive mass is enough for the upper bound by ergodicity. For the lower bound we compare
the restricted measure with Hausdorff measure on every set of sufficiently small diameter.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Filter Metric Set Topology Real Function
open scoped ENNReal NNReal
open MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics

variable {μ : Measure EucPlane} [IsProbabilityMeasure μ] {G : Set EucPlane}
  {T S : EucPlane → EucPlane} {d : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma finite_dimension (μ : Measure EucPlane) : dimMeasure μ ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (sInf_le (show dimH (Set.univ : Set EucPlane) ∈
    {a | ∃ s : Set EucPlane, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = a} from
    ⟨_, MeasurableSet.univ, by simp, rfl⟩)) ?_)
  rw [Real.dimH_univ_eq_finrank]
  finiteness

/-- Every measurable set of positive mass has at least the dimension of the measure. -/
private lemma dim_of_positive (he : Ergodic T μ) (hl : LeftInverse S T)
    (hs : Differentiable ℝ S) (hG : MeasurableSet G) (hp : 0 < μ G) :
    dimMeasure μ ≤ dimH G := by
  let U := ⋃ n : ℕ, T^[n] ⁻¹' G
  have hu : MeasurableSet U := .iUnion fun n => hG.preimage (he.measurable.iterate n)
  have hsub : T ⁻¹' U ⊆ U := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show T x ∈ U from hx)
    exact mem_iUnion.mpr ⟨n+1, hn⟩
  have hf : μ Uᶜ = 0 := by
    rcases he.ae_empty_or_univ_of_preimage_ae_le hu.nullMeasurableSet
        (Eventually.of_forall hsub) with h0 | h1
    · have hle : μ G ≤ μ U := measure_mono (subset_iUnion_of_subset 0 (by simp))
      rw [measure_congr h0, measure_empty] at hle
      exact (hp.not_ge hle).elim
    · apply (ae_iff (p := fun x => x ∈ U)).mp
      filter_upwards [eventuallyEqSet_iff.mp h1] with x hx
      exact hx.mpr (mem_univ _)
  apply le_trans (sInf_le (show dimH U ∈ {a | ∃ s : Set EucPlane,
    MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = a} from ⟨U, hu, hf, rfl⟩))
  unfold U
  rw [dimH_iUnion]
  refine iSup_le fun n => (dimH_mono ?_).trans ((hs.iterate n).differentiableOn.dimH_image_le
    (t := G))
  exact fun x hx => ⟨T^[n] x, hx, hl.iterate n x⟩

private lemma scale_pow (x : ℝ) (hd : 0 ≤ d) :
    (ENNReal.ofReal (exp (-x))) ^ d = ENNReal.ofReal (exp (-(d*x))) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hd, ← exp_mul]
  ring_nf

/-- Mass decay on a fixed positive-mass set, tested at integer scales. -/
private theorem lower_dimension (hg : MeasurableSet G) (hp : 0 < μ G) (hd : 0 < d)
    (h : ∀ᶠ r : ℕ in atTop, ∀ U ⊆ G, (∀ x ∈ U, ∀ y ∈ U, dist y x ≤ exp (-(r : ℝ))) →
      μ.real U ≤ exp (-(d * (r + 1 : ℝ)))) : d ≤ (dimMeasure μ).toReal := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hh : μ.restrict G ≤ μH[d] := by
    apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (exp (-(N : ℝ))))
      (ENNReal.ofReal_pos.mpr (exp_pos _))
    intro U hU
    rw [Measure.restrict_apply' hg]
    by_contra! hb
    have hsmall (n : ℕ) (hn : N ≤ n) (hdiam : ediam U ≤ ENNReal.ofReal (exp (-(n : ℝ)))) :
        μ (U ∩ G) ≤ ENNReal.ofReal (exp (-(d * (n+1 : ℝ)))) := by
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mpr
      apply hN n hn _ inter_subset_right
      intro x hx y hy
      rw [← ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, ← edist_dist]
      exact (edist_le_ediam_of_mem hy.1 hx.1).trans hdiam
    have hall (n : ℕ) (hn : N ≤ n) : ediam U ≤ ENNReal.ofReal (exp (-(n : ℝ))) := by
      induction n, hn using Nat.le_induction with
      | base => exact hU
      | succ n hn ih =>
        by_contra! he
        have he' := ENNReal.rpow_le_rpow he.le hd.le
        rw [scale_pow _ hd.le, Nat.cast_succ] at he'
        exact hb.not_ge ((hsmall n hn ih).trans he')
    have ht : Tendsto (fun n : ℕ => d * (n + 1 : ℝ)) atTop atTop := by
      apply Tendsto.const_mul_atTop hd
      exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    have ht' := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp ht)
    rw [ENNReal.ofReal_zero] at ht'
    exact (lt_of_le_of_lt bot_le hb).not_ge (ge_of_tendsto ht'
      ((eventually_ge_atTop N).mono fun n hn => hsmall n hn (hall n hn)))
  let d' : ℝ≥0 := ⟨d, hd.le⟩
  have hl : (d' : ℝ≥0∞) ≤ dimMeasure μ := by
    apply le_sInf
    rintro _ ⟨s, _, hs, rfl⟩
    apply le_dimH_of_hausdorffMeasure_ne_zero
    have he : μ.restrict G s = μ G := by
      rw [Measure.restrict_apply' hg, inter_comm, measure_inter_conull hs]
    exact ne_of_gt (lt_of_lt_of_le (he.symm ▸ hp : 0 < μ.restrict G s) (hh s))
  exact ENNReal.toReal_mono (finite_dimension μ) hl

/-- Covering a positive-mass set by at most `exp (d * r)` sets of diameter at most
`exp (-r)` along any sequence of scales tending to infinity. -/
private theorem upper_dimension (he : Ergodic T μ) (hl : LeftInverse S T)
    (hs : Differentiable ℝ S) (hg : MeasurableSet G) (hp : 0 < μ G) (hd : 0 ≤ d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hc : ∀ᶠ k in atTop, ∃ F : Finset (Set EucPlane), (F.card : ℝ) ≤ exp (d * r k) ∧
      G ⊆ ⋃ U ∈ F, U ∧ ∀ U ∈ F, ∀ x ∈ U, ∀ y ∈ U, dist y x ≤ exp (-r k)) :
    (dimMeasure μ).toReal ≤ d := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  choose F hF hcov hdia using fun k => hN (k+N) (Nat.le_add_left N k)
  let v (k : ℕ) := ENNReal.ofReal (exp (-r (k+N)))
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v] using ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp
      (hr.comp (tendsto_add_atTop_nat N)))
  let t (k : ℕ) (U : ↥(F k)) := U.val
  have ht (k : ℕ) (U : ↥(F k)) : ediam (t k U) ≤ v k :=
    ediam_le_of_forall_dist_le fun x hx y hy => hdia k U.val U.property y hy x hx
  have hcov' (k : ℕ) : G ⊆ ⋃ U, t k U := by
    simpa only [t, Set.iUnion_subtype] using hcov k
  have hμ := Measure.hausdorffMeasure_le_liminf_sum d G v hv t
    (Eventually.of_forall ht) (Eventually.of_forall hcov')
  have hh : μH[d] G ≤ 1 := by
    refine hμ.trans (liminf_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => bot_le)) ?_)
    intro b hb
    obtain ⟨k, hk⟩ := hb.exists
    apply hk.trans
    calc
      _ ≤ ∑ _U : ↥(F k), (v k) ^ d := Finset.sum_le_sum fun U _ =>
        ENNReal.rpow_le_rpow (ht k U) hd
      _ = ENNReal.ofReal ((F k).card * exp (-(d * r (k+N)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← scale_pow _ hd]
      _ ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((div_le_one (exp_pos _)).mpr (hF k))
  let d' : ℝ≥0 := ⟨d, hd⟩
  have hu : dimH G ≤ (d' : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top
    (ne_of_lt (hh.trans_lt ENNReal.one_lt_top))
  exact ENNReal.toReal_mono ENNReal.coe_ne_top ((dim_of_positive he hl hs hg hp).trans hu)

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Centered windows and orbit tracking

Use lengths `⌊p * r⌋` and `⌊q * r⌋` in the two directions, where `r` is the negative
logarithm of the distance scale. Strict slack in the two rates absorbs fixed prefactors.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Filter Topology Real Function
open MathlibExt.Dynamics.OrbitNames
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {p q a δ : ℝ} {T S : E → E} {μ : Measure E} [IsProbabilityMeasure μ]
  {K : Set E} {R : ℝ}

/-- The length of a one-sided window at integer scale `r`. -/
private noncomputable def steps (p : ℝ) (r : ℕ) : ℕ := ⌊p * r⌋₊

private lemma steps_top (hp : 0 < p) : Tendsto (steps p) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)

private lemma length_ratio (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun r : ℕ => ((steps q r + steps p r : ℕ) : ℝ) / r) atTop (𝓝 (q + p)) := by
  simp_rw [steps, Nat.cast_add, add_div]
  exact ((tendsto_nat_floor_mul_div_atTop hq.le).add
    (tendsto_nat_floor_mul_div_atTop hp.le)).comp tendsto_natCast_atTop_atTop

private lemma large_inter {G H U : Set E} (hg : μ.real Gᶜ < 1 / 4) (hh : μ.real Hᶜ < 1 / 4)
    (hu : μ.real Uᶜ < 1 / 4) (hk : μ Kᶜ = 0) : 0 < μ (G ∩ H ∩ U ∩ K) := by
  rw [measure_inter_conull hk]
  by_contra! h
  have h0 := nonpos_iff_eq_zero.mp h
  have h1 : μ.real (G ∩ H ∩ U)ᶜ = 1 := by
    have ho : (G ∩ H ∩ U)ᶜ =ᵐ[μ] Set.univ := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
      exact iff_of_true hx (Set.mem_univ x)
    rw [measureReal_congr ho, probReal_univ]
  rw [Set.compl_inter, Set.compl_inter] at h1
  linarith [measureReal_union_le (μ := μ) Gᶜ Hᶜ, measureReal_union_le (μ := μ) (Gᶜ ∪ Hᶜ) Uᶜ]

/-- A subcritical one-sided window tracks any sufficiently close initial condition. -/
private lemma tracking (h : Bounds T K R) (hs : Bounds S K R) (hl : LeftInverse S T)
    (hr : LeftInverse T S) (hμ : μ Kᶜ = 0) (he : Ergodic T μ) (ha : Rate μ T S a)
    (hp : 0 < p) (hpa : a * p < 1) (hd : 0 < δ) :
    ∃ G : Set E, MeasurableSet G ∧ μ.real Gᶜ < 1 / 4 ∧ ∀ᶠ r : ℕ in atTop,
      ∀ x ∈ G, x ∈ K → ∀ y ∈ K, dist y x ≤ exp (-(r : ℝ)) →
        ∀ i ≤ steps p r, dist (T^[i] y) (T^[i] x) ≤ δ := by
  have hv : max 0 a < 1/p := max_lt (by positivity) ((lt_div_iff₀ hp).mpr hpa)
  obtain ⟨A, hA, hu⟩ := exists_between hv
  have hAp := (lt_div_iff₀ hp).mp hu
  have hA' := (le_max_left _ _).trans hA.le
  obtain ⟨G, hg, hm, C, η, hC, hη, ht⟩ := h.distance_on hs hl hr hμ he ha
    ((le_max_right _ _).trans_lt hA) (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨G, hg, hm, ?_⟩
  have he' := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hAp))).const_mul C
  rw [mul_zero] at he'
  filter_upwards [he'.eventually_le_const (lt_min hη hd)] with r hr'
  intro x hx hx' y hy hxy i hi
  have hit : C * exp (A * i) * dist y x ≤ min η δ := by
    refine le_trans ?_ hr'
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine (mul_le_mul_of_nonneg_left hxy (exp_pos _).le).trans ?_
    simp only [comp_apply, ← exp_add, exp_le_exp]
    have hi' := (Nat.cast_le.mpr hi : (i : ℝ) ≤ steps p r).trans (Nat.floor_le (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hi' hA']
  exact (ht x hx hx' y hy i (by rw [max_eq_right hA']; exact (le_min_iff.mp hit).1)).trans
    (le_min_iff.mp hit).2

/-- The two one-sided distance estimates control every index of the centered word. -/
private lemma track_window (hr : LeftInverse T S) {x y : E} {m n : ℕ}
    (hf : ∀ i ≤ n, dist (T^[i] y) (T^[i] x) ≤ δ)
    (hb : ∀ i ≤ m, dist (S^[i] y) (S^[i] x) ≤ δ) (i : Fin (m + n)) :
    dist (T^[i.val] (S^[m] y)) (T^[i.val] (S^[m] x)) ≤ δ := by
  obtain ⟨k, hk⟩ := i
  change dist (T^[k] (S^[m] y)) (T^[k] (S^[m] x)) ≤ δ
  rcases le_total m k with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, Nat.add_comm m j, iterate_add_apply, iterate_add_apply, hr.iterate m, hr.iterate m]
    exact hf _ (by omega)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, iterate_add_apply S, iterate_add_apply S, hr.iterate k, hr.iterate k]
    exact hb j (by omega)

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Lower dimension bound

At each sufficiently small scale the measure of a set of small diameter is controlled by
the number of names it meets and the largest mass of such a name. The bound is uniform
in the choice of the finite partition, so the real supremum defining entropy is bounded.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Filter Topology Real Function
open MathlibExt.Dynamics.OrbitNames MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {T S : E → E} {μ : Measure E} [IsProbabilityMeasure μ]
  {K : Set E} {R a b p q s δ : ℝ} {ι : Type*} [Finite ι] {f : E → ι}

omit [Finite ι] in
private lemma mass_of_info {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T S : X → X} {f : X → ι} {x : X} {m n : ℕ}
    (hl : 0 < m + n) (h : s < perLetter μ T S f m n x) :
    μ.real (cell (word T f (m+n)) (word T f (m+n) (S^[m] x))) ≤ exp (-(s * (m+n : ℕ))) := by
  rcases measureReal_nonneg (μ := μ)
    (s := cell (word T f (m+n)) (word T f (m+n) (S^[m] x))) |>.eq_or_lt with hv | hv
  · rw [← hv]; exact (exp_pos _).le
  unfold perLetter info at h
  rw [lt_div_iff₀ (by positivity)] at h
  exact (log_le_iff_le_exp hv).mp (by linarith)

private lemma typical (he : Ergodic T μ) (he' : Ergodic S μ) (hr : LeftInverse T S)
    (hp : 0 < p) (hq : 0 < q) (hf : Observable f) (hs : s < rate μ T f)
    {D : Set E} (hD : MeasurableSet D) (hd : μ.real Dᶜ < δ) :
    ∃ G, MeasurableSet G ∧ μ.real Gᶜ < 1 / 4 ∧ ∀ᶠ r : ℕ in atTop, ∀ x ∈ G,
      misses T D (steps q r + steps p r) (S^[steps q r] x) ≤ δ * (steps q r + steps p r : ℕ) ∧
      s < perLetter μ T S f (steps q r) (steps p r) x := by
  let L (r : ℕ) := steps q r + steps p r
  let P (r : ℕ) (x : E) := misses T D (L r) (S^[steps q r] x) ≤ δ * L r ∧
    s < perLetter μ T S f (steps q r) (steps p r) x
  have hm (r : ℕ) : MeasurableSet {x | P r x} :=
    (measurableSet_le ((misses_measurable he.measurable hD (L r)).comp
      (he'.measurable.iterate _)) measurable_const).inter
      (measurableSet_lt measurable_const (perLetter_measurable hf he.measurable he'.measurable _ _))
  have hlim := center_average he he' hr (steps_top hq) (steps_top hp)
    ((integrable_const (1 : ℝ)).indicator hD.compl)
  rw [integral_indicator_const _ hD.compl, smul_eq_mul, mul_one] at hlim
  have hv : ∀ᵐ x ∂μ, ∀ᶠ r in atTop, P r x := by
    filter_upwards [hlim, perLetter_lower he he' hr (steps_top hq) (steps_top hp) hf hs]
      with x hx hy
    filter_upwards [(steps_top hp).eventually (eventually_gt_atTop 0),
        hx.eventually_le_const hd, hy] with r h₁ h₂ h₃
    exact ⟨(div_le_iff₀ (by positivity)).mp h₂, h₃⟩
  obtain ⟨N, G, hg, hgm, hgp⟩ := (uniform_tail hm hv (by norm_num : (0 : ℝ) < 1 / 4)).exists
  exact ⟨G, hg, hgm, (eventually_ge_atTop N).mono fun r h x hx => hgp x hx r h⟩

private lemma lower_observation (h : Bounds T K R) (h' : Bounds S K R) (hl : LeftInverse S T)
    (hr : LeftInverse T S) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (he : Ergodic T μ)
    (he' : Ergodic S μ) (ha : Rate μ T S a) (hb : Rate μ S T b)
    (hp : 0 < p) (hq : 0 < q) (hpa : a * p < 1) (hqb : b * q < 1) (hf : Observable f) :
    rate μ T f * (q + p) ≤ (dimMeasure μ).toReal := by
  by_contra! hbad
  obtain ⟨d, hdim, hd⟩ := exists_between hbad
  have hd' := lt_of_le_of_lt ENNReal.toReal_nonneg hdim
  have hqp : 0 < q + p := by positivity
  obtain ⟨s, hds, hs⟩ := exists_between ((div_lt_iff₀ hqp).mpr hd)
  obtain ⟨t, hdt, ht⟩ := exists_between hds
  obtain ⟨δ, hδ, hmass⟩ := sparse_mass (sub_pos.mpr ht) hf he.measurable he'.toMeasurePreserving
  obtain ⟨D, hD, hdm, η, hη, hcore⟩ := cores μ hf hδ
  obtain ⟨G, hg, hgm, hgp⟩ := typical he he' hr hp hq hf hs hD hdm
  obtain ⟨F, hF, hfm, hft⟩ := tracking h h' hl hr hμ he ha hp hpa hη
  obtain ⟨B, hB, hbm, hbt⟩ := tracking h' h hr hl hμ he' hb hq hqb hη
  apply hdim.not_ge
  apply lower_dimension (((hg.inter hF).inter hB).inter hK.measurableSet)
    (large_inter hgm hfm hbm hμ) hd'
  have hr' := (length_ratio hp hq).const_mul t
  have hc := (tendsto_const_nhds (x := d)).div_atTop
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have ht' : d < t * (q + p) - 0 := by rw [sub_zero]; exact (div_lt_iff₀ hqp).mp hdt
  filter_upwards [hgp, hft, hbt, (hr'.sub hc).eventually_const_le ht',
    eventually_gt_atTop 0, (steps_top hp).eventually (eventually_gt_atTop 0)]
    with r h₁ h₂ h₃ h₄ hr₀ hpr
  intro U hU hdist
  have hv (x : E) (hx : x ∈ U) := h₁ x (hU hx).1.1.1
  refine le_trans (hmass D (steps q r) (steps q r + steps p r) s U
    (fun x hx => (hv x hx).1) (fun x hx => mass_of_info (by positivity) (hv x hx).2) ?_) ?_
  · intro x hx y hy i hxi hyi
    have hf' := h₂ x (hU hx).1.1.2 (hU hx).2 y (hU hy).2 (hdist x hx y hy)
    have hb' := h₃ x (hU hx).1.2 (hU hx).2 y (hU hy).2 (hdist x hx y hy)
    exact hcore _ hxi _ hyi (track_window hr hf' hb' i)
  · rw [exp_le_exp, neg_le_neg_iff]
    rw [← mul_div_assoc, ← sub_div, le_div_iff₀ (by positivity)] at h₄
    linarith only [h₄]

/-- Bounds for the literal real supremum: all finite observations are below it, and it
satisfies the same dimension bound as each individual observation. -/
private theorem entropy_bounds (h : Bounds T K R) (h' : Bounds S K R) (hl : LeftInverse S T)
    (hr : LeftInverse T S) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (he : Ergodic T μ)
    (he' : Ergodic S μ) (ha : Rate μ T S a) (hb : Rate μ S T b) :
    0 ≤ kolmogorovSinaiEntropy μ T ∧
    (∀ {ι : Type} [Finite ι] {f : E → ι}, Observable f → rate μ T f ≤ kolmogorovSinaiEntropy μ T) ∧
    ∀ p q : ℝ, 0 < p → 0 < q → a * p < 1 → b * q < 1 →
      kolmogorovSinaiEntropy μ T * (q + p) ≤ (dimMeasure μ).toReal := by
  let H := {s : ℝ | ∃ P, IsMeasurablePartition μ P ∧ entropyW μ T P = s}
  have hup (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpa : a * p < 1) (hqb : b * q < 1)
      (s : ℝ) (hs : s ∈ H) : s ≤ (dimMeasure μ).toReal / (q + p) := by
    obtain ⟨P, hP, rfl⟩ := hs
    obtain ⟨f, hf, heq⟩ := observable_of_partition he.toMeasurePreserving hP
    rw [heq, le_div_iff₀ (by positivity)]
    exact lower_observation h h' hl hr hK hμ he he' ha hb hp hq hpa hqb hf
  have small (c : ℝ) : ∃ p : ℝ, 0 < p ∧ c * p < 1 := by
    refine ⟨1 / (|c| + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith [le_abs_self c]
  obtain ⟨p, hp, hpa⟩ := small a
  obtain ⟨q, hq, hqb⟩ := small b
  have hbd : BddAbove H := ⟨_, fun s hs => hup p q hp hq hpa hqb s hs⟩
  have hmem {ι : Type} [Finite ι] {f : E → ι} (hf : Observable f) : rate μ T f ∈ H :=
    partition_of_observable he.toMeasurePreserving hf
  have hone : Observable (fun _ : E => ()) := by intro i; simp [cell]
  refine ⟨(rate_nonneg he.toMeasurePreserving hone).trans (le_csSup hbd (hmem hone)),
    fun {_} _ {_} hf => le_csSup hbd (hmem hf), ?_⟩
  intro p q hp hq hpa hqb
  rw [← le_div_iff₀ (by positivity)]
  exact csSup_le ⟨_, hmem hone⟩ (hup p q hp hq hpa hqb)

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Coarse labels and variable precision grids

The fixed finite observation records both a measurable event and membership of balls in
a cover. In a second encoding, a positive integer charge buys exponentially fine precision
for a cost exponential in that charge, with one possible code at zero charge.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Real Metric Set
open MathlibExt.Dynamics.OrbitNames
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {K G : Set E} {D : ℝ}

/-- Finite measurable labels determining both an event and positions up to distance `d`. -/
private theorem coarse (hK : IsCompact K) (hG : MeasurableSet G) {d : ℝ} (hd : 0 < d) :
    ∃ (ι : Type) (_ : Finite ι) (f : E → ι), Observable f ∧
      ∀ x ∈ K, ∀ y ∈ K, f x = f y → (x ∈ G ↔ y ∈ G) ∧ dist y x ≤ d := by
  classical
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C, _, hc, _⟩ := euclidean_ball_net (m := 2) (le_max_left 0 r) (half_pos hd)
  let A : Option ↥C → Set E
    | none => G
    | some z => closedBall z.val (d / 2)
  have hm (i) : MeasurableSet (A i) := by
    cases i
    · exact hG
    · exact isClosed_closedBall.measurableSet
  let f (x : E) := {i | x ∈ A i}
  refine ⟨Set (Option ↥C), inferInstance, f, ?_, ?_⟩
  · intro U
    have he : cell f U = ⋂ i, if i ∈ U then A i else (A i)ᶜ := by
      ext x
      simp only [cell, mem_ofPred_eq, Set.ext_iff, mem_iInter, f]
      apply forall_congr'
      intro i
      by_cases hi : i ∈ U <;> simp [hi]
    rw [he]
    exact .iInter fun i => by
      split
      · exact hm i
      · exact (hm i).compl
  · intro x hx y _ he
    have he' := Set.ext_iff.mp he
    refine ⟨he' none, ?_⟩
    have hxr : ‖x‖ ≤ r := by simpa using mem_closedBall.mp (hr hx)
    obtain ⟨z, hz, hxz⟩ := hc x (hxr.trans (le_max_right _ _))
    have hyz : dist y z ≤ d / 2 := (he' (some ⟨z, hz⟩)).mp hxz
    exact (dist_triangle_right y x z).trans ((add_le_add hyz hxz).trans_eq (add_halves d))

/-- A finite range for each precision and an arbitrary choice of approximating center.
Only positive charges require the approximation property. -/
private structure Grid (K : Set E) (D L : ℝ) where
  centers : ℕ → Finset E
  point : ℕ → E → E
  mem : ∀ k, ∀ x ∈ K, point k x ∈ centers k
  approx : ∀ k : ℕ, 0 < k → ∀ x ∈ K, dist x (point k x) ≤ exp (-(D * k)) / 2
  count : ∀ k : ℕ, ((centers k).card : ℝ) ≤ exp (L * k)

private lemma net_size {M : ℝ} (hM : 0 < M) (hD : 0 ≤ D) {k : ℕ} (hk : 0 < k) :
    (1 + 2 * M / (exp (-(D * k)) / 2)) ^ 2 ≤ exp (2 * (log (1 + 4*M) + D) * k) := by
  have h1 : 1 ≤ exp (D * k) := one_le_exp_iff.mpr (by positivity)
  have h2 : log (1 + 4*M) ≤ log (1 + 4*M) * k :=
    le_mul_of_one_le_right (log_nonneg (by linarith)) (by exact_mod_cast hk)
  have h3 : 1 + 2 * M / (exp (-(D * k)) / 2) ≤ exp ((log (1 + 4*M) + D) * k) := by
    rw [exp_neg, div_div_eq_mul_div, div_inv_eq_mul]
    calc
      _ ≤ (1 + 4*M) * exp (D * k) := by linarith
      _ = exp (log (1 + 4*M) + D * k) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  rw [mul_assoc (2 : ℝ), two_mul ((log (1 + 4*M) + D) * k), exp_add, ← sq]
  exact pow_le_pow_left₀ (by positivity) h3 _

/-- Exponential resolution on a compact part of the plane costs linearly many nats. -/
private theorem exists_grid (hK : IsCompact K) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ Nonempty (Grid K D L) := by
  classical
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  let M := max 1 r
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let L := 2 * (log (1 + 4*M) + D)
  have hL : 0 ≤ L := mul_nonneg (by norm_num)
    (add_nonneg (log_nonneg (by linarith)) hD)
  have hs (k : ℕ) : ∃ C : Finset E, (C.card : ℝ) ≤ exp (L * k) ∧
      ∀ x ∈ K, ∃ z ∈ C, 0 < k → dist x z ≤ exp (-(D * k)) / 2 := by
    by_cases hk : k = 0
    · subst k; exact ⟨{0}, by simp, fun _ _ => ⟨0, by simp, by simp⟩⟩
    obtain ⟨C, _, hc, hn⟩ := euclidean_ball_net (m := 2) hM.le (half_pos (exp_pos (-(D * k))))
    refine ⟨C, hn.trans (net_size hM hD (Nat.pos_of_ne_zero hk)), ?_⟩
    intro x hx
    have hxr : ‖x‖ ≤ r := by simpa using mem_closedBall.mp (hr hx)
    obtain ⟨z, hz, h⟩ := hc x (hxr.trans (le_max_right _ _))
    exact ⟨z, hz, fun _ => h⟩
  choose C hC hpt using hs
  choose! point hm ha using hpt
  exact ⟨L, hL, ⟨C, point, hm, fun k hk x hx => ha k x hx hk, hC⟩⟩

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Expansion across gaps between good times

At a good time charge the preceding run of bad times. The charge pays for a finer grid
at that endpoint. The inverse Lipschitz bound then gives the required precision at the
other endpoint, even for a gap with no a priori upper bound.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Real Function Finset
open MathlibExt.Dynamics.OrbitNames
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Classical in
private noncomputable def lag (g : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i+1 => if g i then 0 else lag g i + 1

open Classical in
/-- Number of bad times immediately preceding a good time. Bad times receive no charge. -/
private noncomputable def charge (g : ℕ → Prop) (i : ℕ) : ℕ :=
  if g i then lag g i else 0

variable {g : ℕ → Prop} {n i t N : ℕ} {K G : Set E} {T S : E → E}
    {x y : E} {R A B c : ℝ}

private lemma lag_ge (hi : ∀ j, i ≤ j → j < t → ¬g j) : t ≤ i + lag g t := by
  classical
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    by_cases ht : i ≤ t
    · have hprev := ih fun j hj h => hi j hj (by omega)
      rw [lag, ite_eq_right (hi t ht (by omega))]
      omega
    · omega

private lemma charge_congr {g' : ℕ → Prop} (h : ∀ j < n, g j ↔ g' j) (hi : i < n) :
    charge g i = charge g' i := by
  have he : lag g i = lag g' i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      by_cases hg : g i
      · simp [lag, hg, (h i (by omega)).mp hg]
      · simp [lag, hg, mt (h i (by omega)).mpr hg, ih (by omega)]
  by_cases hg : g i
  · simp [charge, hg, (h i hi).mp hg, he]
  · simp [charge, hg, mt (h i hi).mpr hg]

private lemma account (T : E → E) (G : Set E) (x : E) (n : ℕ) :
    (∑ i ∈ range n, (charge (fun j => T^[j] x ∈ G) i : ℝ)) +
      lag (fun j => T^[j] x ∈ G) n = misses T G n x := by
  classical
  induction n with
  | zero => simp [lag, misses]
  | succ n ih =>
    unfold misses at ih ⊢
    rw [sum_range_succ, birkhoffSum_succ_apply, ← ih]
    by_cases h : T^[n] x ∈ G <;> simp [lag, charge, h]
    ring

private lemma sum_charge_le (T : E → E) (G : Set E) (x : E) (n : ℕ) :
    (∑ i : Fin n, (charge (fun j => T^[j] x ∈ G) i.val : ℝ)) ≤ misses T G n x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (charge (fun j => T^[j] x ∈ G) i : ℝ)),
    ← account]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- Agreement at the coarse precision everywhere and at the finer precision paid for by
nonzero charges. -/
private def Linked (T : E → E) (G : Set E) (N n : ℕ) (c R : ℝ) (x y : E) : Prop :=
  ∀ i : ℕ, i < n → dist (T^[i] y) (T^[i] x) ≤ exp (-(c * (2 * N))) ∧
    let k := charge (fun j => T^[j] x ∈ G) i
    0 < k → dist (T^[i] y) (T^[i] x) ≤ exp (-(2 * (c + log R) * k))

private lemma bridge (h : Bounds S K R) (hm : Set.MapsTo T K K) (hl : LeftInverse S T)
    (hx : x ∈ K) (hy : y ∈ K) (hc : 0 ≤ c) (hn : Linked T G N n c R x y)
    (hi : i < n) (ht : t < n) (hgt : T^[t] x ∈ G) (hit : i + N ≤ t)
    (hgap : ∀ j, i + N ≤ j → j < t → T^[j] x ∉ G) :
    dist (T^[i] y) (T^[i] x) ≤ exp (-(c * ((t-i : ℕ) : ℝ))) ∧
    dist (T^[t] y) (T^[t] x) ≤ exp (-(c * ((t-i : ℕ) : ℝ))) := by
  by_cases hshort : t - i ≤ 2 * N
  · have hu : exp (-(c * (2 * N))) ≤ exp (-(c * ((t-i : ℕ) : ℝ))) := by
      rw [exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hshort) hc
    exact ⟨(hn i hi).1.trans hu, (hn t ht).1.trans hu⟩
  let k := charge (fun j => T^[j] x ∈ G) t
  have hk : t ≤ i + N + k := by
    unfold k charge
    rw [ite_eq_left hgt]
    exact lag_ge hgap
  have hlog := log_nonneg h.one
  have hj : ((t-i : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast (show t-i ≤ 2*k by omega)
  have hb : dist (T^[t] y) (T^[t] x) ≤ exp (-((c + log R) * ((t-i : ℕ) : ℝ))) := by
    refine ((hn t ht).2 (show 0 < k by omega)).trans ?_
    rw [exp_le_exp, neg_le_neg_iff]
    change _ ≤ 2 * (c + log R) * k
    linarith only [mul_le_mul_of_nonneg_left hj (add_nonneg hc hlog)]
  constructor
  · have hs := h.lip_iterate (hm.iterate t hx) (hm.iterate t hy) (t-i)
    have he (z : E) : S^[t-i] (T^[t] z) = T^[i] z := by
      have hv : T^[t] z = T^[t-i] (T^[i] z) := by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ t)]
      rw [hv, hl.iterate (t-i)]
    rw [he, he, ← dist_eq_norm, ← dist_eq_norm] at hs
    refine hs.trans ((mul_le_mul_of_nonneg_left hb (pow_nonneg h.pos.le _)).trans ?_)
    have hp : R ^ (t-i) = exp (((t-i : ℕ) : ℝ) * log R) := by rw [exp_nat_mul, exp_log h.pos]
    rw [hp, ← exp_add, exp_le_exp]
    linarith
  · refine hb.trans ?_
    rw [exp_le_exp, neg_le_neg_iff]
    gcongr
    exact le_add_of_nonneg_right hlog

private lemma last_time (h : Bounds S K R) (hm : Set.MapsTo T K K) (hl : LeftInverse S T)
    (hx : x ∈ K) (hy : y ∈ K) (hxG : x ∈ G) (hne : y ≠ x) (hc : 0 ≤ c)
    (ha : 0 < A) (hb : 0 < B) (hN : 0 < N) (hn : 0 < n) (hcode : Linked T G N n c R x y)
    (hsep : ∀ x ∈ G, ∀ y ∈ K, Expands T A c N x y ∨ Expands S B c N x y)
    (hstart : Expands T A c N x y) :
    ∃ i : ℕ, (n : ℝ) ≤ i + N + misses T G n x ∧
      exp (A * i) * dist y x ≤ dist (T^[i] y) (T^[i] x) := by
  classical
  let P (i : ℕ) := T^[i] x ∈ G ∧ Expands T A c N (T^[i] x) (T^[i] y) ∧
    exp (A * i) * dist y x ≤ dist (T^[i] y) (T^[i] x)
  let I := (range n).filter P
  have hI : I.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hn, hxG, hstart, by simp⟩⟩
  let i := I.max' hI
  obtain ⟨hi, hix, hdir, hdist⟩ := mem_filter.mp (I.max'_mem hI)
  have hin : i < n := mem_range.mp hi
  change Expands T A c N (T^[i] x) (T^[i] y) at hdir
  change exp (A * i) * dist y x ≤ dist (T^[i] y) (T^[i] x) at hdist
  refine ⟨i, ?_, hdist⟩
  have hstop : ∀ j, i + N ≤ j → j < n → T^[j] x ∉ G := by
    by_contra! he
    let t := Nat.find he
    obtain ⟨hit, htn, htG⟩ := Nat.find_spec he
    change i + N ≤ t at hit
    change t < n at htn
    change T^[t] x ∈ G at htG
    have hgap : ∀ j, i + N ≤ j → j < t → T^[j] x ∉ G := fun j hij hjt hj =>
      Nat.find_min he hjt ⟨hij, hjt.trans htn, hj⟩
    obtain ⟨hb₁, hb₂⟩ := bridge h hm hl hx hy hc hcode hin htn htG hit hgap
    have hj : N ≤ t-i := by omega
    have hj' : 0 < t-i := by omega
    have hh := hdir (t-i) hj hb₁
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ t)] at hh
    have ht : Expands T A c N (T^[t] x) (T^[t] y) := by
      refine (hsep _ htG _ (hm.iterate t hy)).resolve_right ?_
      intro hback
      have hbk := hback (t-i) hj hb₂
      have heq (z : E) : S^[t-i] (T^[t] z) = T^[i] z := by
        have hv : T^[t] z = T^[t-i] (T^[i] z) := by
          rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ t)]
        rw [hv, hl.iterate (t-i)]
      rw [heq, heq] at hbk
      have hp := dist_pos.mpr ((hl.iterate i).injective.ne hne)
      have h₁ := (lt_mul_of_one_lt_left hp (one_lt_exp_iff.mpr
        (by positivity : 0 < A * ((t-i : ℕ) : ℝ)))).trans_le hh
      have h₂ := (le_mul_of_one_le_left dist_nonneg (one_le_exp_iff.mpr
        (by positivity : 0 ≤ B * ((t-i : ℕ) : ℝ)))).trans hbk
      exact h₁.not_ge h₂
    have hti : t ∈ I := by
      refine mem_filter.mpr ⟨mem_range.mpr htn, htG, ht, ?_⟩
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hdist (exp_pos _).le).trans hh)
      rw [← mul_assoc, ← exp_add, ← mul_add, ← Nat.cast_add, Nat.sub_add_cancel (by omega : i ≤ t)]
    exact (not_le_of_gt (by omega : i < t)) (le_max' _ _ hti)
  have hu := lag_ge (g := fun j => T^[j] x ∈ G) hstop
  rw [← account]
  have hv : (n : ℝ) ≤ i + N + lag (fun j => T^[j] x ∈ G) n := by exact_mod_cast hu
  exact hv.trans (by gcongr; exact le_add_of_nonneg_left (by positivity))

/-- The final selected time leaves a tail of at most `N` plus the number of misses.
The bound does not depend on how long any individual gap was. -/
private theorem linked_distance (h : Bounds S K R) (hm : Set.MapsTo T K K) (hl : LeftInverse S T)
    (hK : IsCompact K) (hx : x ∈ K) (hy : y ∈ K) (hxG : x ∈ G) (hc : 0 ≤ c)
    (ha : 0 < A) (hb : 0 < B) (hN : 0 < N) (hn : 0 < n) (hcode : Linked T G N n c R x y)
    (hsep : ∀ x ∈ G, ∀ y ∈ K, Expands T A c N x y ∨ Expands S B c N x y)
    (hstart : Expands T A c N x y) {δ r : ℝ} (hmiss : misses T G n x ≤ δ * n)
    (hr : Metric.diam K ≤ exp (A * ((1 - δ) * n - N) - r)) : dist y x ≤ exp (-r) := by
  by_cases hne : y = x
  · subst y; simpa using (exp_pos (-r)).le
  obtain ⟨i, hi, hv⟩ := last_time h hm hl hx hy hxG hne hc ha hb hN hn hcode hsep hstart
  apply le_of_mul_le_mul_left _ (exp_pos (A * i))
  refine (hv.trans (Metric.dist_le_diam_of_mem hK.isBounded (hm.iterate i hy)
    (hm.iterate i hx))).trans (hr.trans ?_)
  rw [← exp_add, exp_le_exp, sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hi, hmiss]) ha.le) le_rfl

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Counting refined names

For each coarse word the locations of all extra observations, and their precisions, are
known. Multiply the cardinalities of their finite ranges before summing over coarse words.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Real Function Finset
open MathlibExt.Dynamics.OrbitNames
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {T S : E → E} {G K U : Set E} {x y : E} {D L R c a δ : ℝ} {n m N : ℕ}
  {ι : Type*} {f : E → ι} {μ : Measure E} [IsProbabilityMeasure μ]

private noncomputable def codeRange (grid : Grid K D L) (T : E → E) (G : Set E) (n : ℕ) (x : E) :=
  Fintype.piFinset fun i : Fin n => grid.centers (charge (fun j => T^[j] x ∈ G) i.val)

private noncomputable def code (grid : Grid K D L) (T : E → E) (G : Set E) (n : ℕ) (x : E)
    (i : Fin n) := grid.point (charge (fun j => T^[j] x ∈ G) i.val) (T^[i.val] x)

private lemma codeRange_bound (grid : Grid K D L) (hL : 0 ≤ L) (T : E → E) (G : Set E)
    (n : ℕ) (x : E) (h : misses T G n x ≤ δ * n) :
    ((codeRange grid T G n x).card : ℝ) ≤ exp (L * δ * n) := by
  let k (i : Fin n) := charge (fun j => T^[j] x ∈ G) i.val
  rw [codeRange, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ i : Fin n, exp (L * k i) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun i _ => grid.count (k i))
    _ ≤ _ := by
      rw [← exp_sum, ← Finset.mul_sum, exp_le_exp, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((sum_charge_le T G x n).trans h) hL

private lemma charge_eq (hm : Set.MapsTo T K K) (hx : x ∈ K) (hy : y ∈ K)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, f x = f y → (x ∈ G ↔ y ∈ G))
    (he : ∀ i < n, f (T^[i] x) = f (T^[i] y)) {i : ℕ} (hi : i < n) :
    charge (fun j => T^[j] x ∈ G) i = charge (fun j => T^[j] y ∈ G) i :=
  charge_congr (fun j hj => hlabel _ (hm.iterate j hx) _ (hm.iterate j hy) (he j hj)) hi

private lemma code_mem (grid : Grid K D L) (hm : Set.MapsTo T K K) (hx : x ∈ K) (hy : y ∈ K)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, f x = f y → (x ∈ G ↔ y ∈ G))
    (he : ∀ i < n, f (T^[i] x) = f (T^[i] y)) :
    code grid T G n y ∈ codeRange grid T G n x := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [charge_eq hm hx hy hlabel he i.isLt]
  exact grid.mem _ _ (hm.iterate i.val hy)

private lemma linked_of_code (grid : Grid K (2 * (c + log R)) L)
    (hm : Set.MapsTo T K K) (hx : x ∈ K) (hy : y ∈ K)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, f x = f y → (x ∈ G ↔ y ∈ G) ∧ dist y x ≤ exp (-(c * (2 * N))))
    (he : ∀ i < n, f (T^[i] x) = f (T^[i] y))
    (he' : code grid T G n x = code grid T G n y) : Linked T G N n c R x y := by
  intro i hi
  have hix := hm.iterate i hx
  have hiy := hm.iterate i hy
  refine ⟨(hlabel _ hix _ hiy (he i hi)).2, ?_⟩
  let k := charge (fun j => T^[j] x ∈ G) i
  dsimp only
  intro hk
  have hp := congrFun he' ⟨i, hi⟩
  dsimp only [code] at hp
  rw [← charge_eq hm hx hy (fun u hu v hv h => (hlabel u hu v hv h).1) he hi] at hp
  have hh := grid.approx k hk _ hix
  change grid.point k (T^[i] x) = grid.point k (T^[i] y) at hp
  rw [hp] at hh
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (grid.approx k hk _ hiy) hh).trans_eq (add_halves _))

private lemma forward_labels (hr : LeftInverse T S)
    (he : word T f (m + n) (S^[m] x) = word T f (m + n) (S^[m] y)) :
    ∀ i < n, f (T^[i] x) = f (T^[i] y) := by
  intro i hi
  have h := congrFun he ⟨i+m, by omega⟩
  simpa only [word, iterate_add_apply, hr.iterate m _] using h

private lemma backward_labels (hr : LeftInverse T S) (hn : 0 < n)
    (he : word T f (m + n) (S^[m] x) = word T f (m + n) (S^[m] y)) :
    ∀ i < m, f (S^[i] x) = f (S^[i] y) := by
  intro i hi
  have h := congrFun he ⟨m-i, by omega⟩
  have hh (z : E) : T^[m-i] (S^[m] z) = S^[i] z := by
    have hv : S^[m] z = S^[m-i] (S^[i] z) := by rw [← iterate_add_apply, Nat.sub_add_cancel hi.le]
    rw [hv, hr.iterate (m-i)]
  simpa only [word, hh] using h

private lemma refine_cover {I J : Type*} [Finite I] (w : E → I) (v : E → J) (C : E → Finset J)
    {b r : ℝ} (mass : I → ℝ)
    (ht : ∀ F : Finset I, ∑ i ∈ F, mass i ≤ 1)
    (hpos : ∀ x ∈ U, exp (-a) ≤ mass (w x)) (hC : ∀ x ∈ U, ((C x).card : ℝ) ≤ exp b)
    (hmem : ∀ x ∈ U, ∀ y ∈ U, w x = w y → v y ∈ C x)
    (hd : ∀ x ∈ U, ∀ y ∈ U, w x = w y → v x = v y → dist y x ≤ r) :
    ∃ F : Finset (Set E), (F.card : ℝ) ≤ exp (a+b) ∧ U ⊆ ⋃ V ∈ F, V ∧
      ∀ V ∈ F, ∀ x ∈ V, ∀ y ∈ V, dist y x ≤ r := by
  classical
  let W := (Set.toFinite (w '' U)).toFinset
  have hw (i : I) (hi : i ∈ W) : ∃ x ∈ U, w x = i := (Set.Finite.mem_toFinset _).mp hi
  choose! rep hu he using hw
  have hcount : (W.card : ℝ) ≤ exp a := by
    have hh : ∑ _i ∈ W, exp (-a) ≤ ∑ i ∈ W, mass i := by
      apply sum_le_sum
      intro i hi
      simpa only [he i hi] using hpos _ (hu i hi)
    rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv] at hh
    exact (div_le_one (exp_pos a)).mp (hh.trans (ht W))
  let V (i : I) (j : J) := {x | x ∈ U ∧ w x = i ∧ v x = j}
  let F (i : I) := (C (rep i)).image (V i)
  refine ⟨W.biUnion F, ?_, ?_, ?_⟩
  · have hs : ((W.biUnion F).card : ℝ) ≤ ∑ i ∈ W, ((F i).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := W) (t := F))
    refine hs.trans ((sum_le_card_nsmul _ _ (exp b) ?_).trans ?_)
    · intro i hi
      exact le_trans (Nat.cast_le.mpr card_image_le) (hC _ (hu i hi))
    · rw [nsmul_eq_mul, exp_add]
      exact mul_le_mul_of_nonneg_right hcount (exp_pos _).le
  · intro x hx
    have hi : w x ∈ W := (Set.Finite.mem_toFinset _).mpr ⟨x, hx, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨V (w x) (v x), mem_biUnion.mpr
      ⟨w x, hi, mem_image_of_mem _ (hmem _ (hu _ hi) x hx (he _ hi))⟩, hx, rfl, rfl⟩
  · intro A hA
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    rintro x ⟨hx, hx', hx''⟩ y ⟨hy, hy', hy''⟩
    exact hd x hx y hy (hx'.trans hy'.symm) (hx''.trans hy''.symm)

/-- Count the sets of a cover by the mass of coarse names and the number of extra
observations. The refined codes need not be measurable. -/
private theorem cover_of_names [Finite ι] (grid : Grid K (2 * (c + log R)) L) (hL : 0 ≤ L)
    (hf : Observable f) (hT : Measurable T) (hr : LeftInverse T S) (hn : 0 < n)
    (hmT : Set.MapsTo T K K) (hmS : Set.MapsTo S K K) (hU : U ⊆ K)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, f x = f y → (x ∈ G ↔ y ∈ G) ∧ dist y x ≤ exp (-(c * (2 * N))))
    (hpos : ∀ x ∈ U, exp (-(a * (m + n : ℕ))) ≤
      μ.real (cell (word T f (m + n)) (word T f (m + n) (S^[m] x))))
    (hmiss : ∀ x ∈ U, misses T G n x ≤ δ * n ∧ misses S G m x ≤ δ * m)
    {r : ℝ} (hd : ∀ x ∈ U, ∀ y ∈ U,
      Linked T G N n c R x y → Linked S G N m c R x y → dist y x ≤ r) :
    ∃ F : Finset (Set E), (F.card : ℝ) ≤ exp ((a + L * δ) * (m + n : ℕ)) ∧ U ⊆ ⋃ V ∈ F, V ∧
      ∀ V ∈ F, ∀ x ∈ V, ∀ y ∈ V, dist y x ≤ r := by
  classical
  let := Fintype.ofFinite ι
  let w := word T f (m + n) ∘ S^[m]
  let v (x : E) := (code grid T G n x, code grid S G m x)
  let C (x : E) := codeRange grid T G n x ×ˢ codeRange grid S G m x
  let mass (i : Fin (m + n) → ι) := μ.real (cell (word T f (m + n)) i)
  have ht (F : Finset (Fin (m + n) → ι)) : ∑ i ∈ F, mass i ≤ 1 := by
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ F)
      (fun _ _ _ => measureReal_nonneg)).trans_eq
      ((hf.word hT _).mass_sum (μ := μ))
  rw [add_mul]
  refine refine_cover w v C mass ht hpos ?_ ?_ ?_
  · intro x hx
    unfold C
    rw [card_product, Nat.cast_mul, Nat.cast_add, add_comm (m : ℝ), mul_add (L * δ), exp_add]
    exact mul_le_mul (codeRange_bound grid hL T G n x (hmiss x hx).1)
      (codeRange_bound grid hL S G m x (hmiss x hx).2) (Nat.cast_nonneg _) (exp_pos _).le
  · intro x hx y hy hxy
    have hs : ∀ x ∈ K, ∀ y ∈ K, f x = f y → (x ∈ G ↔ y ∈ G) :=
      fun x hx y hy h => (hlabel x hx y hy h).1
    exact mem_product.mpr
      ⟨code_mem grid hmT (hU hx) (hU hy) hs (forward_labels hr hxy),
        code_mem grid hmS (hU hx) (hU hy) hs (backward_labels hr hn hxy)⟩
  · intro x hx y hy hxy he
    exact hd x hx y hy
      (linked_of_code grid hmT (hU hx) (hU hy) hlabel (forward_labels hr hxy)
        (congrArg Prod.fst he))
      (linked_of_code grid hmS (hU hx) (hU hy) hlabel (backward_labels hr hn hxy)
        (congrArg Prod.snd he))

end MathlibExt.Dynamics.PlanarExpansion

/-!
## Upper dimension bound

Take a subsequence with typical centered name masses. Counting its refined names gives
finite covers at arbitrarily small scales. The cost of the extra grids is proportional
to the fraction of bad visits, which can be taken arbitrarily small.
-/

namespace MathlibExt.Dynamics.PlanarExpansion

open _root_.MeasureTheory Filter Topology Real Function
open MathlibExt.Dynamics.OrbitNames MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics
open MathlibExt.Dynamics.Ergodic.BirkhoffWanted
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {T S : E → E} {μ : Measure E} [IsProbabilityMeasure μ] {G K : Set E}
  {p q a b δ R A B c d L : ℝ} {N : ℕ}

private lemma few_misses (he : Ergodic T μ) (hG : MeasurableSet G) (hd : μ.real Gᶜ < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, misses T G k x ≤ δ * k := by
  have ht := birkhoff_pointwise_ergodic he ((integrable_const (1 : ℝ)).indicator hG.compl)
  rw [integral_indicator_const _ hG.compl, smul_eq_mul, mul_one] at ht
  filter_upwards [ht] with x hx
  filter_upwards [hx.eventually_le_const hd, eventually_gt_atTop 0] with k hk hk'
  rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ (by positivity : 0 < (k : ℝ)), mul_comm] at hk
  exact hk

private lemma typical_subseq {ι : Type} [Finite ι] {f : E → ι}
    (he : Ergodic T μ) (he' : Ergodic S μ) (hr : LeftInverse T S)
    (hp : 0 < p) (hq : 0 < q) (hf : Observable f) (ha : rate μ T f < a)
    (hG : MeasurableSet G) (hδ : μ.real Gᶜ < δ) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ U : Set E, MeasurableSet U ∧ μ.real Uᶜ < 1 / 4 ∧
      ∀ᶠ k in atTop, ∀ x ∈ U,
        let n := steps p (φ k)
        let m := steps q (φ k)
        (misses T G n x ≤ δ * n ∧ misses S G m x ≤ δ * m) ∧
        exp (-(a * (m + n : ℕ))) ≤
          μ.real (cell (word T f (m + n)) (word T f (m + n) (S^[m] x))) := by
  obtain ⟨φ, hφ, ht⟩ := (perLetter_inMeasure he he' hr (steps_top hq) (steps_top hp)
    hf).exists_seq_tendsto_ae
  let n := steps p ∘ φ
  let m := steps q ∘ φ
  let W (k : ℕ) := word T f (m k + n k)
  let P (k : ℕ) (x : E) := (misses T G (n k) x ≤ δ * n k ∧ misses S G (m k) x ≤ δ * m k) ∧
    exp (-(a * (m k + n k : ℕ))) ≤ μ.real (cell (W k) (W k (S^[m k] x)))
  have hW (k : ℕ) := hf.word he.measurable (m k + n k)
  have hm (k : ℕ) : MeasurableSet {x | P k x} := by
    have hmass := ((hW k).comp (he'.measurable.iterate (m k))).measurable_comp
      (fun w => μ.real (cell (W k) w))
    exact ((measurableSet_le (misses_measurable he.measurable hG (n k)) measurable_const).inter
      (measurableSet_le (misses_measurable he'.measurable hG (m k)) measurable_const)).inter
      (measurableSet_le measurable_const hmass)
  have hn' : Tendsto n atTop atTop := (steps_top hp).comp hφ.tendsto_atTop
  have hm' : Tendsto m atTop atTop := (steps_top hq).comp hφ.tendsto_atTop
  have hv : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, P k x := by
    have hpos := ae_all_iff.mpr fun k =>
      (he'.toMeasurePreserving.iterate (m k)).quasiMeasurePreserving.ae
        (positive_ae (μ := μ) (W k))
    filter_upwards [ht, few_misses he hG hδ, few_misses he' hG hδ, hpos] with x hx h₁ h₂ h₃
    filter_upwards [hx.eventually_le_const ha, hn'.eventually h₁, hm'.eventually h₂,
      hn'.eventually (eventually_gt_atTop 0)] with k hk hv₁ hv₂ hkn
    refine ⟨⟨hv₁, hv₂⟩, (le_log_iff_exp_le (h₃ k)).mp ?_⟩
    change -log (μ.real (cell (W k) (W k (S^[m k] x)))) / ((m k + n k : ℕ) : ℝ) ≤ a at hk
    rw [div_le_iff₀ (by positivity)] at hk
    linarith only [hk]
  obtain ⟨M, U, hu, hu', ht'⟩ := (uniform_tail hm hv (by norm_num : (0 : ℝ) < 1 / 4)).exists
  exact ⟨φ, hφ.tendsto_atTop, U, hu, hu', (eventually_ge_atTop M).mono fun k hk x hx =>
    ht' x hx k hk⟩

private lemma scale_large (K : Set E) (N : ℕ) (hp : 0 < p) (hA : 0 < A)
    (h : 1 < A * ((1 - δ) * p)) :
    ∀ᶠ r : ℕ in atTop, Metric.diam K ≤ exp (A * ((1 - δ) * steps p r - N) - r) := by
  have hv : 0 < 1 - δ := by
    by_contra! hn
    have hle := mul_nonpos_of_nonneg_of_nonpos hA.le (mul_nonpos_of_nonpos_of_nonneg hn hp.le)
    linarith
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop)
    |>.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [ht.eventually (eventually_ge_atTop
    (Metric.diam K + A * (1 - δ) + A * N))] with r hr
  have hh : p * r < (steps p r : ℝ) + 1 := Nat.lt_floor_add_one _
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [hr, mul_lt_mul_of_pos_left hh (mul_pos hA hv)]

private lemma gap_bound (h : Bounds T K R) (h' : Bounds S K R) (hl : LeftInverse S T)
    (hr : LeftInverse T S) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (he : Ergodic T μ)
    (he' : Ergodic S μ) (ha : Rate μ T S a) (hb : Rate μ S T b)
    (hent : ∀ {ι : Type} [Finite ι] {f : E → ι}, Observable f →
      rate μ T f ≤ kolmogorovSinaiEntropy μ T) (hp : 0 < p) (hq : 0 < q)
    {ε : ℝ} (heps : 0 < ε) (hA : 0 < a - 7 * ε) (hB : 0 < b - 7 * ε)
    (hd : 0 ≤ d) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hp' : 1 < (a - 7 * ε) * ((1 - δ) * p)) (hq' : 1 < (b - 7 * ε) * ((1 - δ) * q))
    (hL : 0 ≤ L) (grid : Grid K (2 * (log (2 * R ^ 2) + log R)) L)
    (hlimit : (kolmogorovSinaiEntropy μ T + δ + L * δ) * (q + p) < d) :
    (dimMeasure μ).toReal ≤ d := by
  let A := a - 7 * ε
  let B := b - 7 * ε
  let c := log (2 * R ^ 2)
  let H := kolmogorovSinaiEntropy μ T
  have hc : 0 ≤ c := log_nonneg (by nlinarith [h.one])
  obtain ⟨N, hN, G, hGK, hg, hgm, hsep⟩ := exists_expanding_set h h' hl hr hK hμ
    he'.toMeasurePreserving ha hb heps (sub_pos.mp hA).le (sub_pos.mp hB).le hδ
  obtain ⟨ι, hι, f, hf, hlabel⟩ := coarse hK hg (exp_pos (-(c * (2 * N))))
  obtain ⟨φ, hφ, U, hu, hum, htyp⟩ := typical_subseq he he' hr hp hq hf
    ((hent hf).trans_lt (lt_add_of_pos_right H hδ)) hg hgm
  let V := G ∩ U ∩ Set.univ ∩ K
  have hv : MeasurableSet V := ((hg.inter hu).inter MeasurableSet.univ).inter hK.measurableSet
  have hvp : 0 < μ V := large_inter (hgm.trans hδ') hum (by norm_num) hμ
  have ht := ((length_ratio hp hq).const_mul (H + δ + L * δ)).eventually_le_const hlimit
  have hs := h'.smooth.differentiable (by norm_num)
  refine upper_dimension he hl hs hv hvp hd (tendsto_natCast_atTop_atTop.comp hφ) ?_
  filter_upwards [htyp, hφ.eventually ht, hφ.eventually (scale_large K N hp hA hp'),
    hφ.eventually (scale_large K N hq hB hq'), hφ.eventually (eventually_gt_atTop 0),
    (steps_top hp).comp hφ |>.eventually (eventually_gt_atTop 0),
    (steps_top hq).comp hφ |>.eventually (eventually_gt_atTop 0)]
    with k htyp' hlen h₁ h₂ hk hn hm
  let n := steps p (φ k)
  let m := steps q (φ k)
  have hsub : V ⊆ K := fun _ hx => hx.2
  have hmiss (x : E) (hx : x ∈ V) : misses T G n x ≤ δ * n ∧ misses S G m x ≤ δ * m :=
    (htyp' x hx.1.1.2).1
  have hdiam (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V)
      (hF : Linked T G N n c R x y) (hS : Linked S G N m c R x y) :
      dist y x ≤ exp (-(φ k : ℝ)) := by
    have hxg := hx.1.1.1
    rcases hsep x hxg y hy.2 with hplus | hminus
    · exact linked_distance h' h.maps hl hK hx.2 hy.2 hxg hc hA hB hN hn hF hsep hplus
        (hmiss x hx).1 h₁
    · exact linked_distance h h'.maps hr hK hx.2 hy.2 hxg hc hB hA hN hm hS
        (fun u hu v hv => (hsep u hu v hv).symm) hminus (hmiss x hx).2 h₂
  obtain ⟨F, hF, hcov, hsmall⟩ := cover_of_names (μ := μ) (a := H + δ) grid hL hf he.measurable
    hr hn h.maps h'.maps hsub hlabel (fun x hx => (htyp' x hx.1.1.2).2) hmiss hdiam
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hlen
  exact ⟨F, hF.trans (exp_le_exp.mpr hlen), hcov, hsmall⟩

private lemma slack {f : ℝ → ℝ} (hc : ContinuousAt f 0) (h : 0 < f 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f x :=
  (hc.tendsto.eventually_const_lt h).filter_mono nhdsWithin_le_nhds

/-- For supercritical lengths in the two directions, the measure dimension is at most
the entropy times the sum of the length coefficients. -/
private theorem upper_bound (h : Bounds T K R) (h' : Bounds S K R) (hl : LeftInverse S T)
    (hr : LeftInverse T S) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (he : Ergodic T μ)
    (he' : Ergodic S μ) (ha : Rate μ T S a) (hb : Rate μ S T b)
    (hpos : 0 ≤ kolmogorovSinaiEntropy μ T)
    (hent : ∀ {ι : Type} [Finite ι] {f : E → ι}, Observable f →
      rate μ T f ≤ kolmogorovSinaiEntropy μ T) (ha' : 0 < a) (hb' : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hpa : 1 < a * p) (hqb : 1 < b * q) :
    (dimMeasure μ).toReal ≤ kolmogorovSinaiEntropy μ T * (q + p) := by
  by_contra! hh
  obtain ⟨d, hd, hd₀⟩ := exists_between hh
  apply hd₀.not_ge
  have hd' : 0 ≤ d := le_trans (mul_nonneg hpos (add_pos hq hp).le) hd.le
  have hlog := log_nonneg h.one
  have hlog' : 0 ≤ log (2 * R ^ 2) := log_nonneg (by nlinarith [h.one])
  obtain ⟨L, hL, ⟨grid⟩⟩ := exists_grid hK (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (add_nonneg hlog' hlog))
  let H := kolmogorovSinaiEntropy μ T
  have hv : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ z < 1 / 4 ∧ 0 < a - 7*z ∧ 0 < b - 7*z ∧
      1 < (a - 7*z) * ((1-z) * p) ∧ 1 < (b - 7*z) * ((1-z) * q) ∧
      (H + z + L*z) * (q + p) < d := by
    filter_upwards [eventually_mem_nhdsWithin,
      slack (f := fun z => 1 / 4 - z) (by fun_prop) (by norm_num),
      slack (f := fun z => a - 7*z) (by fun_prop) (by simpa),
      slack (f := fun z => b - 7*z) (by fun_prop) (by simpa),
      slack (f := fun z => (a - 7*z) * ((1-z) * p) - 1) (by fun_prop) (by simpa),
      slack (f := fun z => (b - 7*z) * ((1-z) * q) - 1) (by fun_prop) (by simpa),
      slack (f := fun z => d - (H + z + L*z) * (q + p)) (by fun_prop) (by simpa [H])]
      with z hz h₀ h₁ h₂ h₃ h₄ h₅
    exact ⟨hz, sub_pos.mp h₀, h₁, h₂, sub_pos.mp h₃, sub_pos.mp h₄, sub_pos.mp h₅⟩
  obtain ⟨z, hz, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hv.exists
  exact gap_bound h h' hl hr hK hμ he he' ha hb hent hp hq hz h₁ h₂ hd' hz h₀ h₃ h₄ hL grid h₅

end MathlibExt.Dynamics.PlanarExpansion

/-! ## The two critical lengths -/

open _root_.MeasureTheory Filter Topology Real Function
open MathlibExt.Dynamics.PlanarExpansion
open MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics

namespace MathlibExt.Dynamics.PlanarExpansion

private lemma entropy_zero {a b h d : ℝ} (ha : a ≤ 0) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hbound : ∀ p q : ℝ, 0 < p → 0 < q → a * p < 1 → b * q < 1 → h * (q + p) ≤ d) :
    h = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hh (Ne.symm hn)
  have h₁ : 0 < (d + 1) / h := by positivity
  have h₂ : 0 < 1 / (|b| + 1) := by positivity
  have h₃ : b * (1 / (|b| + 1)) < 1 := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith [le_abs_self b]
  have h₄ := hbound _ _ h₁ h₂
    ((mul_nonpos_of_nonpos_of_nonneg ha h₁.le).trans_lt zero_lt_one) h₃
  rw [mul_add, mul_div_cancel₀ _ hp.ne'] at h₄
  linarith [mul_pos hp h₂]

private lemma positive_formula {a b h d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ p q : ℝ, 0 < p → 0 < q → a * p < 1 → b * q < 1 → h * (q + p) ≤ d)
    (hhi : ∀ p q : ℝ, 0 < p → 0 < q → 1 < a * p → 1 < b * q → d ≤ h * (q + p)) :
    h = d * harmonicMeanLyapunov a (-b) / 2 := by
  have hc : ContinuousAt (fun t : ℝ => h * (t / b + t / a)) 1 := by fun_prop
  have he : h * (1 / b + 1 / a) = d := by
    apply le_antisymm
    · apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
      filter_upwards [eventually_mem_nhdsWithin,
        (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with t ht ht'
      exact hlo _ _ (div_pos ht' ha) (div_pos ht' hb)
        (by rw [mul_div_cancel₀ _ ha.ne']; exact ht) (by rw [mul_div_cancel₀ _ hb.ne']; exact ht)
    · apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      exact hhi _ _ (div_pos ht' ha) (div_pos ht' hb)
        (by rw [mul_div_cancel₀ _ ha.ne']; exact ht) (by rw [mul_div_cancel₀ _ hb.ne']; exact ht)
  rw [← he, harmonicMeanLyapunov, neg_neg, sub_neg_eq_add]
  field_simp

private lemma dim_zero_of_negative {T S : EucPlane → EucPlane} {R a : ℝ} {K : Set EucPlane}
    {μ : Measure EucPlane} [IsProbabilityMeasure μ] (h : Bounds T K R) (h' : Bounds S K R)
    (hl : LeftInverse S T) (hr : LeftInverse T S) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (he : Ergodic T μ) (ha : Rate μ T S a) (hn : a < 0) : dimMeasure μ = 0 := by
  obtain ⟨z, _, hz⟩ := h.atom_of_negative h' hl hr hK hμ he ha hn
  apply le_antisymm _ bot_le
  exact (dim_of_positive he hl (h'.smooth.differentiable (by norm_num))
    (measurableSet_singleton z) hz).trans_eq (dimH_singleton z)

end MathlibExt.Dynamics.PlanarExpansion

namespace MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics

/-- **Young's entropy–dimension–Lyapunov formula (planar case).** Let $T$ be a $C^2$
diffeomorphism of the Euclidean plane $\mathbb{R}^2$: $T$ has a two-sided inverse $T^{-1}$ and
both $T$ and $T^{-1}$ are $C^2$. Let $K \subseteq \mathbb{R}^2$ be a compact set with
$T(K) = K$, and let $\mu$ be a Borel probability measure on $\mathbb{R}^2$ with
$\mu(\mathbb{R}^2 \setminus K) = 0$ that is $T$-invariant and ergodic for $T$. Let $\lambda_1$
and $\lambda_2$ be the $\mu$-integrals of the upper and the lower Lyapunov exponent of $T$. Then
the Kolmogorov–Sinai entropy of $T$ with respect to $\mu$ is
$$h_\mu(T) = \frac{\dim(\mu) \cdot H}{2},$$
where $\dim(\mu)$ is the Hausdorff dimension of $\mu$ and
$H = \frac{2 \lambda_1 (-\lambda_2)}{\lambda_1 - \lambda_2}$ is the harmonic mean of $\lambda_1$
and $-\lambda_2$, taken to be $0$ when $\lambda_1 = \lambda_2$.

Source: L.-S. Young, *Dimension, entropy and Lyapunov exponents*, Ergodic Theory Dynam. Systems 2
(1982), 109–124. Knill, *Some fundamental theorems in mathematics*, §103. Via
leanprover/lean-eval@38361be, problem `entropy_dimension_lyapunov`. -/
public theorem entropy_dimension_lyapunov
    (T T_inv : EucPlane → EucPlane)
    (hT_smooth : ContDiff ℝ 2 T)
    (hT_inv_smooth : ContDiff ℝ 2 T_inv)
    (hT_left : Function.LeftInverse T_inv T)
    (hT_right : Function.RightInverse T_inv T)
    (K : Set EucPlane)
    (hK_compact : IsCompact K)
    (hK_inv : T '' K = K)
    (μ : Measure EucPlane) [IsProbabilityMeasure μ]
    (hμ_supp : μ Kᶜ = 0)
    (hμ_pres : MeasurePreserving T μ μ)
    (hμ_erg : Ergodic T μ) :
    kolmogorovSinaiEntropy μ T =
      (dimMeasure μ).toReal *
        harmonicMeanLyapunov
          (∫ x, lyapunovUpperAt T x ∂μ)
          (∫ x, lyapunovLowerAt T x ∂μ) / 2 := by
  let e : EucPlane ≃ᵐ EucPlane := ⟨⟨T, T_inv, hT_left, hT_right⟩,
    hμ_pres.measurable, hT_inv_smooth.continuous.measurable⟩
  have he : Ergodic T_inv μ := Ergodic.symm (e := e) hμ_erg
  have hk : T_inv '' K = K := by simpa only [hK_inv] using hT_left.image_image K
  obtain ⟨r, h⟩ := exists_bounds hK_compact hT_smooth (Set.mapsTo_iff_image_subset.mpr hK_inv.le)
  obtain ⟨s, h'⟩ := exists_bounds hK_compact hT_inv_smooth (Set.mapsTo_iff_image_subset.mpr hk.le)
  have h := h.mono (le_max_left r s)
  have h' := h'.mono (le_max_right r s)
  obtain ⟨a, ha⟩ := h.exists_rate h' hT_left hT_right hμ_supp hμ_erg he
  obtain ⟨b, hb⟩ := h'.exists_rate h hT_right hT_left hμ_supp he hμ_erg
  have hu : (∫ x, lyapunovUpperAt T x ∂μ) = a := by
    apply Eq.trans _ (show (∫ _x, a ∂μ) = a by simp)
    apply integral_congr_ae
    filter_upwards [ha.direct] with x hx
    exact hx.limsup_eq
  have hd : (∫ x, lyapunovLowerAt T x ∂μ) = -b := by
    apply Eq.trans _ (show (∫ _x, -b ∂μ) = -b by simp)
    apply integral_congr_ae
    filter_upwards [hb.reverse] with x hx
    simp only [lyapunovLowerAt, h.deriv_inverse h' hT_left hT_right, hx.limsup_eq]
  rw [hu, hd]
  obtain ⟨hn, hent, hlo⟩ := entropy_bounds h h' hT_left hT_right hK_compact hμ_supp
    hμ_erg he ha hb
  rcases le_or_gt a 0 with hna | hpa
  · rw [entropy_zero hna hn ENNReal.toReal_nonneg hlo]
    rcases hna.eq_or_lt with h0 | hneg
    · simp [h0, harmonicMeanLyapunov]
    · simp [dim_zero_of_negative h h' hT_left hT_right hK_compact hμ_supp hμ_erg ha hneg]
  rcases le_or_gt b 0 with hnb | hpb
  · have hz := entropy_zero hnb hn (ENNReal.toReal_nonneg (a := dimMeasure μ))
      (b := a) (fun p q hp hq hp' hq' => by rw [add_comm]; exact hlo q p hq hp hq' hp')
    rw [hz]
    rcases hnb.eq_or_lt with h0 | hneg
    · simp [h0, harmonicMeanLyapunov]
    · simp [dim_zero_of_negative h' h hT_right hT_left hK_compact hμ_supp he hb hneg]
  exact positive_formula hpa hpb hlo fun _ _ hp hq hp' hq' =>
    upper_bound h h' hT_left hT_right hK_compact hμ_supp hμ_erg he ha hb hn hent
      hpa hpb hp hq hp' hq'

end MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics
