/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KMeans
public import MathlibExt.Probability.Statistics.MidpointMedian
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Robust spike detection and temperature-path cluster selection

Spike sorting detects spikes where an extracellular signal crosses a threshold set from a robust
estimate of the noise level, describes each detected waveform by the wavelet coefficients that
depart most from normality, clusters the spikes by superparamagnetic clustering at a range of
temperatures, selects clusters along this temperature path, and assigns the remaining waveforms to
the nearest selected cluster by template matching.

## Main definitions

* `noiseLevel`, `detectionThreshold`: the noise level `σ_n = median (|x| / 0.6745)` and the
  threshold `5 σ_n`.
* `Polarity`, `IsDetection`: threshold crossings of the signal of the chosen polarity.
* `haarStep`, `haarCoefficients`: the four-level Haar wavelet transform of a 64-sample waveform.
* `lillieforsStatistic`, `IsSelectedCoefficientSet`: the departure of a coefficient from normality
  and the coefficients kept as features.
* `TemperaturePath`: the partitions of the spikes at increasing temperatures.
* `sizeIncrement`, `IsPeakSelected`, `largestIncrement`, `regimeBorder`, `overlapCoefficient`,
  `IsKeptCluster`: the selection of clusters along the temperature path.
* `totalVariance`, `IsAssignedTo`, `IsNoise`: template matching of the remaining waveforms.

## Conventions

* A signal is given by its samples `x : Fin N → ℝ`, and the spikes form a finite type `ι`.
* The temperatures `T₀ < T₁ < ⋯ < T_m` are represented by their indices `0, …, m`.
* Waveforms are vectors of `ℝ⁶⁴`: functions `Fin 64 → ℝ` for the wavelet transform and points of
  `EuclideanSpace ℝ (Fin 64)` for template matching, where distances are Euclidean.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Domains.Biology.Neuroscience.SpikeSortingSelection

/-! ### Detection threshold -/

/-- **Robust noise level.** For a band-pass filtered extracellular signal $x$ with samples
$x_1, \dots, x_N$, the noise level is

$$\sigma_n = \mathrm{median}\Big\{\frac{|x|}{0.6745}\Big\},$$

the median of the values $|x_i| / 0.6745$.

The signal is given by its samples; the band-pass filtering (300–3000 Hz) that produces it is not
formalized. The median of an even number of values is read as the midpoint of the two middle ones
(`Multiset.midpointMedian`); this reading is introduced here. A signal with at least one sample,
$N > 0$, which the page leaves implicit, is kept as a hypothesis that the formula does not use.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eq. (1), detection
threshold)][chaure2018novel] (not read; unverified). -/
noncomputable def noiseLevel {N : ℕ} (x : Fin N → ℝ) (_hN : 0 < N) : ℝ :=
  Multiset.midpointMedian (univ.val.map fun i => |x i| / 0.6745)

/-- **Detection threshold.** For a band-pass filtered extracellular signal $x$ with noise level
$\sigma_n$ (`noiseLevel`), spikes are detected where the signal crosses

$$\mathrm{Thr} = 5\,\sigma_n.$$

A signal with at least one sample, $N > 0$, is kept as a hypothesis, as for `noiseLevel`.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eq. (1), detection
threshold)][chaure2018novel] (not read; unverified). -/
noncomputable def detectionThreshold {N : ℕ} (x : Fin N → ℝ) (hN : 0 < N) : ℝ :=
  5 * noiseLevel x hN

/-- **Polarity of detection.** Spikes are detected on the signal of a chosen polarity: on $x$
itself (`positive`), on $-x$ (`negative`), or on $|x|$ for both polarities (`both`).

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eq. (1), detection
threshold)][chaure2018novel] (not read; unverified). -/
inductive Polarity where
  /-- Detection on the signal $x$. -/
  | positive
  /-- Detection on $-x$. -/
  | negative
  /-- Detection on $|x|$, for both polarities. -/
  | both

/-- **Spike detection.** For a band-pass filtered extracellular signal $x$ with samples
$x_1, \dots, x_N$ and the detection threshold $\mathrm{Thr}$ (`detectionThreshold`), a spike is
detected at sample $i$ where the signal of the chosen polarity, $y = x$, $y = -x$ or $y = |x|$,
crosses $\mathrm{Thr}$: $y_{i-1} < \mathrm{Thr} \le y_i$.

Reading "crosses" as a crossing from below between consecutive samples is introduced here. A signal
with at least one sample, $N > 0$, is kept as a hypothesis, as for `noiseLevel`.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eq. (1), detection
threshold)][chaure2018novel] (not read; unverified). -/
def IsDetection {N : ℕ} (pol : Polarity) (x : Fin N → ℝ) (hN : 0 < N) (i : Fin N) : Prop :=
  let y : Fin N → ℝ := fun j =>
    match pol with
    | .positive => x j
    | .negative => -x j
    | .both => |x j|
  ∃ j : Fin N, j.val + 1 = i.val ∧ y j < detectionThreshold x hN ∧ detectionThreshold x hN ≤ y i

/-! ### Wavelet features -/

/-- **One level of the Haar wavelet transform.** For a vector $v$ of length $2m$, the approximation
coefficients $(v_{2k} + v_{2k+1}) / \sqrt 2$ and the detail coefficients
$(v_{2k} - v_{2k+1}) / \sqrt 2$, for $k < m$ (indices from $0$).

The orthonormal normalization, dividing the pairwise sums and differences by $\sqrt 2$, is
introduced here; the page does not fix one.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, wavelet features and Lilliefors
selection)][chaure2018novel] (not read; unverified). -/
noncomputable def haarStep {m : ℕ} (v : Fin (2 * m) → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun k => (v ⟨2 * k, by have := k.isLt; omega⟩ + v ⟨2 * k + 1, by have := k.isLt; omega⟩) / √2,
    fun k => (v ⟨2 * k, by have := k.isLt; omega⟩ - v ⟨2 * k + 1, by have := k.isLt; omega⟩) / √2)

/-- **Four-level Haar wavelet transform of a waveform.** Each detected waveform, of $64$ samples, is
decomposed by a four-level Haar wavelet transform: one level (`haarStep`) of the waveform gives
$32$ approximation and $32$ detail coefficients, and each further level transforms the
approximation coefficients of the previous one. The $64$ coefficients are the $4$ approximation
coefficients of the fourth level followed by the detail coefficients of levels four, three, two and
one ($4$, $8$, $16$ and $32$ of them).

The order of the coefficients is introduced here.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, wavelet features and Lilliefors
selection)][chaure2018novel] (not read; unverified). -/
noncomputable def haarCoefficients (w : Fin 64 → ℝ) : Fin 64 → ℝ :=
  let s₁ := haarStep (m := 32) w
  let s₂ := haarStep (m := 16) s₁.1
  let s₃ := haarStep (m := 8) s₂.1
  let s₄ := haarStep (m := 4) s₃.1
  Fin.append (Fin.append (Fin.append (Fin.append s₄.1 s₄.2) s₃.2) s₂.2) s₁.2

/-- **Lilliefors statistic after outlier removal.** For the values $c_s$ of one wavelet coefficient
over a finite set $S$ of spikes, discard the values more than three standard deviations from their
mean; with $\bar c$ and $s$ the mean and the standard deviation of the remaining values $S'$, the
statistic is

$$D = \sup_{t \in \mathbb R} \Big| \frac{\#\{i \in S' : c_i \le t\}}{\# S'} -
  \Phi\Big(\frac{t - \bar c}{s}\Big) \Big|,$$

the largest distance between the empirical distribution function of the remaining values and that
of the normal law with their mean and standard deviation.

The standard deviations are sample standard deviations, with divisor one less than the number of
values, and $\Phi((t - \bar c)/s)$ is written as the distribution function of the normal law with
mean $\bar c$ and variance $s^2$ (`ProbabilityTheory.gaussianReal`), a step function when $s = 0$;
these readings are introduced here. At least two values, which the sample standard deviation needs
and the page leaves implicit, are kept as a hypothesis that the formula does not use.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, wavelet features and Lilliefors
selection)][chaure2018novel] (not read; unverified). -/
noncomputable def lillieforsStatistic {ι : Type*} (S : Finset ι) (c : ι → ℝ) (_hS : 2 ≤ S.card) :
    ℝ :=
  let mean : Finset ι → ℝ := fun A => (∑ i ∈ A, c i) / A.card
  let var : Finset ι → ℝ := fun A => (∑ i ∈ A, (c i - mean A) ^ 2) / (A.card - 1)
  let S' := S.filter fun i => |c i - mean S| ≤ 3 * √(var S)
  ⨆ t : ℝ, |((S'.filter fun i => c i ≤ t).card : ℝ) / S'.card -
    cdf (gaussianReal (mean S') (var S').toNNReal) t|

/-- **Wavelet coefficients kept as features.** For waveforms $x_s$ of $64$ samples over a finite set
$S$ of spikes, the coefficients of the four-level Haar transform (`haarCoefficients`) whose
distributions across spikes depart most from normality, measured by the Lilliefors statistic after
outlier removal (`lillieforsStatistic`), are kept: a set $K$ of $r$ coefficients whose statistics
are at least those of every coefficient outside $K$.

The number $r$ of kept coefficients, which the page does not fix, is a parameter, and ties are not
broken, so that several sets may qualify; both are introduced here. At least two spikes are kept as
a hypothesis, as for `lillieforsStatistic`.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, wavelet features and Lilliefors
selection)][chaure2018novel] (not read; unverified). -/
def IsSelectedCoefficientSet {ι : Type*} (wave : ι → Fin 64 → ℝ) (S : Finset ι) (hS : 2 ≤ S.card)
    (r : ℕ) (K : Finset (Fin 64)) : Prop :=
  K.card = r ∧ ∀ i ∈ K, ∀ j ∉ K,
    lillieforsStatistic S (fun s => haarCoefficients (wave s) j) hS ≤
      lillieforsStatistic S (fun s => haarCoefficients (wave s) i) hS

/-! ### Cluster selection on the temperature path -/

/-- **Partitions along the temperature path.** Superparamagnetic clustering gives partitions of the
spikes at temperatures $T_0 < T_1 < \dots < T_m$; at each $T_n$, $C^{T_n}_1, C^{T_n}_2, \dots$ are
the clusters of the partition sorted by decreasing size.

The temperatures are represented by their indices $0, \dots, m$, and `cluster n i` is
$C^{T_n}_i$ for $i \ge 1$; rank $0$ and the ranks beyond the last cluster hold the empty set. The
clustering itself is not formalized: the partitions are data. These representations are introduced
here.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, superparamagnetic clustering and template
matching)][chaure2018novel] (not read; unverified). -/
structure TemperaturePath (ι : Type*) where
  /-- The index $m$ of the highest temperature $T_m$. -/
  m : ℕ
  /-- `cluster n i` is the cluster $C^{T_n}_i$ of rank $i \ge 1$ at temperature $T_n$. -/
  cluster : ℕ → ℕ → Finset ι
  /-- Rank $0$ holds no cluster. -/
  cluster_zero : ∀ n, cluster n 0 = ∅
  /-- The clusters at each temperature are pairwise disjoint. -/
  disjoint : ∀ n ≤ m, ∀ i j, i ≠ j → Disjoint (cluster n i) (cluster n j)
  /-- The clusters at each temperature cover the spikes. -/
  cover : ∀ n ≤ m, ∀ s : ι, ∃ i, s ∈ cluster n i
  /-- The clusters at each temperature are sorted by decreasing size. -/
  card_antitone : ∀ n ≤ m, ∀ i j, 1 ≤ i → i ≤ j → (cluster n j).card ≤ (cluster n i).card

/-- **Size increment of a cluster.** Along a temperature path, the increment of the cluster of rank
$i$ at temperature $T_n$ is $|C^{T_n}_i| - |C^{T_{n-1}}_i|$, with $|C^{T_{-1}}_i| = 0$; a rank
with no cluster has size $0$.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eqs. (2)–(4), peak selection, regime
border and inclusion criterion)][chaure2018novel] (not read; unverified). -/
def sizeIncrement {ι : Type*} (P : TemperaturePath ι) (n i : ℕ) : ℤ :=
  ((P.cluster n i).card : ℤ) - if n = 0 then 0 else ((P.cluster (n - 1) i).card : ℤ)

/-- **Peak selection.** Along a temperature path, every cluster $C^{T_n}_i$ with
$|C^{T_n}_i| - |C^{T_{n-1}}_i| \ge N_{\mathrm{inc}}$ (`sizeIncrement`) is selected, together with
all larger clusters $C^{T_n}_j$, $j < i$, of the same partition: the cluster of rank $j \ge 1$ at
temperature $T_n$ is selected when some cluster of rank $i \ge j$ at $T_n$ has increment at least
$N_{\mathrm{inc}}$.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eqs. (2)–(4), peak selection, regime
border and inclusion criterion)][chaure2018novel] (not read; unverified). -/
def IsPeakSelected {ι : Type*} (P : TemperaturePath ι) (Ninc : ℕ) (n j : ℕ) : Prop :=
  n ≤ P.m ∧ 1 ≤ j ∧ ∃ i, j ≤ i ∧ (P.cluster n i).Nonempty ∧ (Ninc : ℤ) ≤ sizeIncrement P n i

/-- **Largest increment.** Along a temperature path, the largest increment at temperature $T_i$ is

$$LI_{T_i} = \max_{j > 1} \big(|C^{T_i}_j| - |C^{T_{i-1}}_j|\big)$$

(`sizeIncrement`), the maximum over the clusters $C^{T_i}_j$ other than the largest.

The maximum runs over the ranks $j \ge 2$ that hold a cluster at $T_i$, and it is $0$ when $T_i$ has
a single cluster.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eqs. (2)–(4), peak selection, regime
border and inclusion criterion)][chaure2018novel] (not read; unverified). -/
def largestIncrement {ι : Type*} [Fintype ι] (P : TemperaturePath ι) (i : ℕ) : ℤ :=
  (((Icc 2 (Fintype.card ι)).filter fun j => (P.cluster i j).Nonempty).image
    (sizeIncrement P i)).max.unbotD 0

/-- **Regime border.** Along a temperature path, with the largest increment $LI_{T_i}$
(`largestIncrement`), the end of the superparamagnetic regime is

$$T_B = \min\Big\{T_i : \frac{|C^{T_i}_1| + LI_{T_i}}{|C^{T_{i-1}}_1|}
  < \mathrm{Thr}_{\mathrm{border}}\Big\},$$

and the partitions at $T_i \ge T_B$ are discarded.

The minimum runs over the temperatures $T_i$ with $i \ge 1$, and no partition is discarded when no
temperature qualifies. The value is the index of $T_B$, or $\top$ when no temperature qualifies;
this representation is introduced here. The set of spikes is nonempty, as the page states, which
makes the denominator $|C^{T_{i-1}}_1|$ positive; this is kept as a hypothesis that the formula does
not use.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eqs. (2)–(4), peak selection, regime
border and inclusion criterion)][chaure2018novel] (not read; unverified). -/
noncomputable def regimeBorder {ι : Type*} [Fintype ι] (P : TemperaturePath ι) (_hι : Nonempty ι)
    (thr : ℝ) : WithTop ℕ :=
  ((Icc 1 P.m).filter fun i =>
    (((P.cluster i 1).card : ℝ) + largestIncrement P i) / (P.cluster (i - 1) 1).card < thr).min

/-- **Overlap coefficient.** For two clusters $C$ and $C'$, the overlap coefficient is

$$O = \frac{|C \cap C'|}{\min(|C|, |C'|)}.$$

Nonempty clusters, which the quotient needs and the page leaves implicit, are kept as hypotheses
that the formula does not use.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eqs. (2)–(4), peak selection, regime
border and inclusion criterion)][chaure2018novel] (not read; unverified). -/
noncomputable def overlapCoefficient {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (_hA : A.Nonempty) (_hB : B.Nonempty) : ℝ :=
  ((A ∩ B).card : ℝ) / (min A.card B.card : ℕ)

/-- **Clusters kept along the temperature path.** Clusters are selected by peak selection with
threshold $N_{\mathrm{inc}}$ (`IsPeakSelected`), the partitions at temperatures $T_i \ge T_B$ are
discarded (`regimeBorder`), and two selected clusters with overlap coefficient $O \ge k_O$
(`overlapCoefficient`) are treated as the same cluster, of which only the one at the higher
temperature is kept: a cluster is kept when it is selected, its temperature is below $T_B$, and no
selected cluster at a higher temperature below $T_B$ overlaps it with $O \ge k_O$.

Reading the inclusion criterion as removing every selected cluster that a selected cluster at a
higher temperature overlaps with $O \ge k_O$ is introduced here. At least one spike is kept as a
hypothesis, as for `regimeBorder`.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, Eqs. (2)–(4), peak selection, regime
border and inclusion criterion)][chaure2018novel] (not read; unverified). -/
def IsKeptCluster {ι : Type*} [Fintype ι] [DecidableEq ι] (P : TemperaturePath ι)
    (hι : Nonempty ι) (Ninc : ℕ) (thr kO : ℝ) (n j : ℕ) : Prop :=
  IsPeakSelected P Ninc n j ∧ (n : WithTop ℕ) < regimeBorder P hι thr ∧
    ¬∃ n' j', IsPeakSelected P Ninc n' j' ∧ (n' : WithTop ℕ) < regimeBorder P hι thr ∧ n < n' ∧
      ∃ (hA : (P.cluster n j).Nonempty) (hB : (P.cluster n' j').Nonempty),
        kO ≤ overlapCoefficient (P.cluster n j) (P.cluster n' j') hA hB

/-! ### Template matching -/

/-- **Total variance of a cluster.** For a cluster $K$ of spikes with waveforms
$x_s \in \mathbb R^{64}$, the total variance is

$$\sigma_T^2 = \sum_{i=1}^{64} \mathrm{var}(x_i),$$

the sum over the $64$ samples of the variance of sample $i$ across the cluster.

The variances are population variances, with divisor the number of spikes, about the centroid of
the cluster (`Cslib.MachineLearning.KMeans.centroid`); this reading is introduced here. A nonempty
cluster, which the variances need and the page leaves implicit, is kept as a hypothesis that the
formula does not use.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, superparamagnetic clustering and template
matching)][chaure2018novel] (not read; unverified). -/
noncomputable def totalVariance {ι : Type*} (wave : ι → EuclideanSpace ℝ (Fin 64)) (K : Finset ι)
    (_hK : K.Nonempty) : ℝ :=
  ∑ i : Fin 64,
    (∑ s ∈ K, (wave s i - Cslib.MachineLearning.KMeans.centroid wave K i) ^ 2) / K.card

/-- **Template matching.** Given a finite family $\mathcal K$ of clusters of spike waveforms in
$\mathbb R^{64}$, a remaining waveform $w$ is assigned to the cluster $K \in \mathcal K$ whose
centroid $\bar x_K$ (`Cslib.MachineLearning.KMeans.centroid`) is nearest to $w$, if their Euclidean
distance is below $3\sigma_T$, where $\sigma_T^2$ is the total variance of $K$ (`totalVariance`):
$\|w - \bar x_K\| \le \|w - \bar x_{K'}\|$ for every $K' \in \mathcal K$ and
$\|w - \bar x_K\| < 3\sigma_T$.

Ties between nearest centroids are not broken, so that a waveform may qualify for several clusters;
this is introduced here. Nonempty clusters are kept as a hypothesis, as for `totalVariance`.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, superparamagnetic clustering and template
matching)][chaure2018novel] (not read; unverified). -/
def IsAssignedTo {ι : Type*} (wave : ι → EuclideanSpace ℝ (Fin 64)) (𝒦 : Finset (Finset ι))
    (h𝒦 : ∀ K ∈ 𝒦, K.Nonempty) (w : EuclideanSpace ℝ (Fin 64)) (K : Finset ι) (hK : K ∈ 𝒦) :
    Prop :=
  (∀ K' ∈ 𝒦, dist w (Cslib.MachineLearning.KMeans.centroid wave K) ≤
      dist w (Cslib.MachineLearning.KMeans.centroid wave K')) ∧
    dist w (Cslib.MachineLearning.KMeans.centroid wave K) <
      3 * √(totalVariance wave K (h𝒦 K hK))

/-- **Noise.** In template matching (`IsAssignedTo`), a remaining waveform that is assigned to no
cluster of $\mathcal K$ is labelled noise.

Source: as defined on the repository page *Robust spike-detection threshold and temperature-path
cluster selection* (`robust-spike-detection-threshold-and-temperature-path-cluster-selection.md`
in `spike-detection-and-sorting` under `neural-data-analysis-and-model-fitting` in
`neural-coding` under `graph/roadmap/Biology/mathematical-neuroscience`), which credits
[F. J. Chaure, H. G. Rey and R. Quian Quiroga, *A novel and fully automatic spike-sorting
implementation with variable number of features* (Methods, superparamagnetic clustering and template
matching)][chaure2018novel] (not read; unverified). -/
def IsNoise {ι : Type*} (wave : ι → EuclideanSpace ℝ (Fin 64)) (𝒦 : Finset (Finset ι))
    (h𝒦 : ∀ K ∈ 𝒦, K.Nonempty) (w : EuclideanSpace ℝ (Fin 64)) : Prop :=
  ∀ K (hK : K ∈ 𝒦), ¬IsAssignedTo wave 𝒦 h𝒦 w K hK

end Domains.Biology.Neuroscience.SpikeSortingSelection
