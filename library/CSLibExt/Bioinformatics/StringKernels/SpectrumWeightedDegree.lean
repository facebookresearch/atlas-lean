/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import CSLibExt.Bioinformatics.Filtering.KmerSpectrumFilter
public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Star.Real

/-!
# Spectrum and weighted degree string kernels

Two kernels compare sequences over a finite alphabet `α` through their substrings. The
`ℓ`-spectrum kernel is the inner product of the vectors of `ℓ`-mer counts, wherever the `ℓ`-mers
occur; the mixed spectrum kernel is a combination of the spectrum kernels for the lengths
`1, …, ℓ` with weights `β_d`. The weighted degree kernel compares sequences position by position:
for each length `d ≤ ℓ` it counts the positions at which the two sequences have the same substring
of length `d`, and weights the counts with `β_d`, for instance with the linearly decreasing
weights `β_d = 2 (ℓ - d + 1) / (ℓ (ℓ + 1))`.

## Main definitions

* `spectrumKernel ℓ x x'`: the `ℓ`-spectrum kernel, the inner product of the `ℓ`-mer spectra
  `KmerSpectrumFilter.spectrum ℓ x`, which count the occurrences of each word `s : Fin ℓ → α`.
* `mixedSpectrumKernel ℓ β x x'`: the mixed spectrum kernel with weights `β`.
* `weightedDegreeKernel ℓ β x x'`: the weighted degree kernel with weights `β`.
* `weightedDegreeWeight ℓ d`: the linearly decreasing weight `β_d = 2 (ℓ - d + 1) / (ℓ (ℓ + 1))`.
* `spectrumInput e ℓ x x'`: the instance `ℓ, x, x'` laid out in the memory of the unit-cost real
  RAM `Cslib.Computability.RealExpRAM`, letters numbered by `e`.

## Main results

* `isPosDefKernel_spectrum_mixed_weightedDegree`: the spectrum kernel is an explicit inner
  product; for weights `β_d ≥ 0` and sequences of length at most `L`, the weighted degree kernel is
  the inner product of the features `√β_d 1{x[l : l + d] = s}`; nonnegative combinations of
  positive-definite kernels are positive definite; and the three kernels are positive definite for
  nonnegative weights.
* `weightedDegreeWeight_sum`: the weights `β_d = 2 (ℓ - d + 1) / (ℓ (ℓ + 1))` are positive for
  `1 ≤ d ≤ ℓ`, decrease linearly in `d` and, for `ℓ ≥ 1`, add up to `1`.
* `weightedDegreeKernel_eq_sum_spectrumKernel`: the weighted degree kernel is, exactly, a sum over
  the positions of mixed spectrum terms that compare only the substrings starting at that
  position; the spectrum kernel depends only on which `ℓ`-mers occur and how often, not on where.
* `spectrumKernel_eq_sum_occurring`: the feature space has one coordinate for each of the `|α|^ℓ`
  words of length `ℓ`, but only the `ℓ`-mers occurring in the sequences, at most `|x| + 1 - ℓ` of
  them (none when `|x| < ℓ`), contribute.
* `spectrumKernel_add_pow_eq_inner`: `(k_ℓ + κ)^p`, `κ ≥ 0`, is the inner product of features
  that are products of up to `p` counts of `ℓ`-mers, and is positive definite.

## Conventions

Sequences are lists over `α`, with positions counted from `0`: the substring `x[l : l + d]` of
length `d` at the position `l = 1, …, L - d + 1` of the source is `(x.drop (l - 1)).take d`, and
`(x.drop l).take d` has fewer than `d` letters when `l + d > |x|`. A word of length `ℓ` is a map
`Fin ℓ → α`, and its occurrences in `x` are counted among the windows `DeBruijn.kmers ℓ x`, the
`|x| + 1 - ℓ` substrings of length `ℓ` (none when `|x| < ℓ`). The vector of these counts is the
integer-valued `ℓ`-mer spectrum `KmerSpectrumFilter.spectrum ℓ x`, so the spectrum kernel is an
integer; the kernels built from weights are real-valued. A positive-definite kernel is an
`IsPosDefKernel`: all its kernel matrices are symmetric positive semidefinite.

## References

* [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector machines
  and kernels for computational biology*][benhur2008support]: the section on kernels describing
  ℓ-mer content (the spectrum kernel, Eq. (11), and the mixed spectrum kernel,
  Eq. (12)), the section on kernels using positional information (the weighted degree kernel,
  Eq. (13)) and the polynomial kernel, Eq. (9).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.StringKernels

open Finset MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers kmers_exact)
open Cslib.Bioinformatics.Filtering.KmerSpectrumFilter renaming spectrum → kmerSpectrum
open scoped RealInnerProductSpace

variable {α : Type*}

/-! ### Definitions -/

/-- **Spectrum kernel.** For a finite alphabet $\Sigma$ and a length $\ell$, the $\ell$-spectrum
kernel of two sequences $x, x'$ over $\Sigma$ is the integer
$k^{\mathrm{spec}}_\ell(x, x') = \sum_{s \in \Sigma^\ell} \Phi_\ell(x)_s \, \Phi_\ell(x')_s$.
Here $\Phi_\ell(x)_s$ is the number of occurrences of the word $s$ of length $\ell$ in $x$: the
number of positions $l$ with $0 \le l \le |x| - \ell$, positions being counted from $0$, at which
the $\ell$ letters of $x$ starting at $l$ spell $s$. There are $|x| + 1 - \ell$ window
positions, none when $|x| < \ell$; for $\ell = 0$ the empty word occurs $|x| + 1$ times.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels describing ℓ-mer
content, Eq. (11))][benhur2008support]: the dot product of Eq. (11) and the map $\Phi$ after
it. -/
def spectrumKernel [Fintype α] [DecidableEq α] (ℓ : ℕ) (x x' : List α) : ℤ :=
  ∑ s : Fin ℓ → α, kmerSpectrum ℓ x s * kmerSpectrum ℓ x' s

/-- **Mixed spectrum kernel.** For a finite alphabet $\Sigma$, a length $\ell$ and real weights
$\beta_1, \dots, \beta_\ell$, the mixed spectrum kernel of two sequences $x, x'$ over $\Sigma$ is
$k^{\mathrm{mix}}_\ell(x, x') = \sum_{d=1}^{\ell} \beta_d \, k^{\mathrm{spec}}_d(x, x')$, where
$k^{\mathrm{spec}}_d(x, x') = \sum_{s \in \Sigma^d} \Phi_d(x)_s \Phi_d(x')_s$ is the $d$-spectrum
kernel and $\Phi_d(x)_s$ the number of occurrences of the word $s$ of length $d$ in $x$. The
definition accepts any real weights.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels describing ℓ-mer content,
Eq. (12))][benhur2008support]. -/
noncomputable def mixedSpectrumKernel [Fintype α] [DecidableEq α] (ℓ : ℕ) (β : ℕ → ℝ)
    (x x' : List α) : ℝ :=
  ∑ d ∈ Icc 1 ℓ, β d * (spectrumKernel d x x' : ℝ)

/-- **Weighted degree kernel.** For an alphabet $\Sigma$, a length $\ell$ and real weights
$\beta_1, \dots, \beta_\ell$, the weighted degree kernel of two sequences $x, x'$ over $\Sigma$ of a
common length $L$ is
$k^{\mathrm{WD}}_\ell(x, x') = \sum_{d=1}^{\ell} \beta_d \, N_d(x, x')$. Here $N_d(x, x')$ is the
number of positions $l$ with $0 \le l \le L - d$ and $x[l : l + d] = x'[l : l + d]$, where
$x[l : l + d]$ is the substring of the $d$ letters of $x$ at positions $l, \dots, l + d - 1$.
Positions are counted from $0$: the position $l$ here is the position $l + 1$ in a count from $1$,
which runs from $1$ to $L - d + 1$. The definition accepts any two sequences and any real weights;
when the lengths differ, $L$ is the smaller length, so that only the positions at which both
sequences have a substring of $d$ letters count.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels using positional
information, Eq. (13))][benhur2008support], which defines the kernel for two sequences of a common
length $L$ and writes the count at the position $l$, $1 \le l \le L - d + 1$ counted from $1$, as
the $d$-spectrum kernel of the substrings $x[l : l + d]$ and $x'[l : l + d]$, which is $1$ when
they are equal and $0$ otherwise. The extension to sequences of different lengths is derived
here. -/
noncomputable def weightedDegreeKernel [DecidableEq α] (ℓ : ℕ) (β : ℕ → ℝ) (x x' : List α) : ℝ :=
  ∑ d ∈ Icc 1 ℓ, β d *
    #{l ∈ range (min x.length x'.length + 1 - d) | (x.drop l).take d = (x'.drop l).take d}

/-- **Linearly decreasing weights of the weighted degree kernel.** For a maximal length $\ell$ and
a length $d$, the real number $\beta_d = 2 (\ell - d + 1) / (\ell (\ell + 1))$; for $\ell = 0$ it is
$0$, by the convention $x / 0 = 0$.

Source: the ATLAS roadmap page *Spectrum and weighted degree string kernels*, which normalises
the weights $\beta_d$ by $\ell (\ell + 1)$. -/
noncomputable def weightedDegreeWeight (ℓ d : ℕ) : ℝ :=
  2 * ((ℓ : ℝ) - d + 1) / ((ℓ : ℝ) * (ℓ + 1))

/-- **Input of the spectrum kernel on a real RAM.** For a finite alphabet $\Sigma$ with $q$ letters
numbered $0, \dots, q - 1$ by a bijection $e$, a length $\ell$ and two sequences $x, x'$ over
$\Sigma$, the initial memory of a unit-cost real RAM holding the instance: the words $0, 1, 2, 3$
hold $\ell$, $|x|$, $|x'|$ and $q$; the words $4, \dots, 3 + |x|$ hold the numbers of the letters
of $x$ in order, and the next $|x'|$ words those of $x'$; every other word holds $0$.

Source: derived here. -/
noncomputable def spectrumInput [Fintype α] (e : α ≃ Fin (Fintype.card α)) (ℓ : ℕ)
    (x x' : List α) (i : ℕ) : ℝ :=
  if i = 0 then ℓ else if i = 1 then x.length else if i = 2 then x'.length
  else if i = 3 then Fintype.card α
  else ((x ++ x').map fun a => ((e a : ℕ) : ℝ)).getD (i - 4) 0

/-! ### Helpers -/

section Helpers

variable [DecidableEq α]

-- A word of length `d` is spelled by exactly one map `Fin d → α`.
private theorem sum_ite_ofFn_mul (d : ℕ) [Fintype α] (u u' : List α) (hu : u.length = d) :
    ∑ s : Fin d → α, (if u = List.ofFn s then (1 : ℕ) else 0) *
        (if u' = List.ofFn s then 1 else 0) = if u = u' then 1 else 0 := by
  subst hu
  set s₀ : Fin u.length → α := fun j => u[(j : ℕ)] with hs₀
  have h₀ : List.ofFn s₀ = u := List.ofFn_getElem
  have hiff : ∀ s : Fin u.length → α, u = List.ofFn s → s = s₀ := fun s h =>
    List.ofFn_injective (h.symm.trans h₀.symm)
  rw [Finset.sum_eq_single s₀]
  · rw [h₀]
    rcases eq_or_ne u u' with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  · intro s _ hs
    have : ¬u = List.ofFn s := fun h => hs (hiff s h)
    simp [this]
  · intro h
    exact absurd (mem_univ s₀) h

-- A sequence shorter than `d` has no occurrence of a word of length `d`.
private theorem spectrum_of_length_lt {d : ℕ} {u : List α}
    (hu : u.length < d) (s : Fin d → α) : kmerSpectrum d u s = 0 := by
  rw [kmerSpectrum, Nat.cast_eq_zero, Multiset.count_eq_zero, Multiset.mem_coe]
  intro hs
  unfold kmers at hs
  obtain ⟨i, hi, -⟩ := List.mem_map.1 hs
  rw [List.mem_range] at hi
  omega

-- The spectrum kernel of two sequences of length at most `d` compares them: it is `1` when they
-- are equal of length `d`, and `0` otherwise.
private theorem spectrumKernel_short [Fintype α] {d : ℕ} {u u' : List α} (hu : u.length ≤ d)
    (hu' : u'.length ≤ d) : spectrumKernel d u u' = if u.length = d ∧ u = u' then 1 else 0 := by
  rcases hu.lt_or_eq with hu | hu
  · simp [spectrumKernel, spectrum_of_length_lt hu, hu.ne]
  rcases hu'.lt_or_eq with hu' | hu'
  · have hne : u ≠ u' := fun h => by rw [h] at hu; omega
    simp [spectrumKernel, spectrum_of_length_lt hu', hne]
  simp only [spectrumKernel, kmerSpectrum, kmers_exact d u hu, kmers_exact d u' hu',
    Multiset.coe_singleton, Multiset.count_singleton, @eq_comm _ (List.ofFn _)]
  have h := congrArg (Nat.cast : ℕ → ℤ) (sum_ite_ofFn_mul d u u' hu)
  push_cast at h ⊢
  rw [h]
  simp [hu]

-- The positions with equal windows of length `d`, read in a longer range.
private theorem filter_window_eq {d N : ℕ} (hd : 1 ≤ d) {x x' : List α}
    (hN : x.length + 1 - d ≤ N) :
    (range N).filter (fun l => l + d ≤ x.length ∧ (x.drop l).take d = (x'.drop l).take d) =
      (range (min x.length x'.length + 1 - d)).filter
        (fun l => (x.drop l).take d = (x'.drop l).take d) := by
  ext l
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨-, hl, heq⟩
    have hlen := congrArg List.length heq
    simp only [List.length_take, List.length_drop] at hlen
    exact ⟨by omega, heq⟩
  · rintro ⟨hl, heq⟩
    exact ⟨by omega, by omega, heq⟩

-- The count of positions with equal windows as a sum over positions and words.
private theorem card_window_eq_sum [Fintype α] {L d : ℕ} (hd : 1 ≤ d) {x x' : List α}
    (hx : x.length ≤ L) :
    #{l ∈ range (min x.length x'.length + 1 - d) | (x.drop l).take d = (x'.drop l).take d} =
      ∑ p : Fin (L + 1 - d) × (Fin d → α),
        (if (x.drop p.1).take d = List.ofFn p.2 then 1 else 0) *
          (if (x'.drop p.1).take d = List.ofFn p.2 then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ l : ℕ, ∑ s : Fin d → α,
      (if (x.drop l).take d = List.ofFn s then (1 : ℕ) else 0) *
        (if (x'.drop l).take d = List.ofFn s then 1 else 0) =
      if l + d ≤ x.length ∧ (x.drop l).take d = (x'.drop l).take d then 1 else 0 := by
    intro l
    by_cases hl : l + d ≤ x.length
    · rw [sum_ite_ofFn_mul d _ _ (by simp only [List.length_take, List.length_drop]; omega)]
      simp [hl]
    · have hne : ∀ s : Fin d → α, (x.drop l).take d ≠ List.ofFn s := by
        intro s h
        have hlen := congrArg List.length h
        simp only [List.length_ofFn, List.length_take, List.length_drop] at hlen
        omega
      simp [hne, hl]
  simp only [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l + d ≤ x.length ∧
    (x.drop l).take d = (x'.drop l).take d then 1 else 0), sum_boole, Nat.cast_id,
    filter_window_eq hd (by omega)]

end Helpers

/-! ### Positive definiteness -/

-- Nonnegative combinations of positive-definite kernels are positive definite.
private theorem isPosDefKernel_sum_mul {X ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (k : ι → X → X → ℝ) (hc : ∀ i ∈ t, 0 ≤ c i) (hk : ∀ i ∈ t, IsPosDefKernel (k i)) :
    IsPosDefKernel fun x x' => ∑ i ∈ t, c i * k i x x' := by
  intro n x
  have hM : (Matrix.of fun a b => ∑ i ∈ t, c i * k i (x a) (x b)) =
      ∑ i ∈ t, c i • Matrix.of fun a b => k i (x a) (x b) := by
    ext a b
    simp [Matrix.sum_apply]
  rw [hM]
  exact Matrix.posSemidef_sum t fun i hi => (hk i hi n x).smul (hc i hi)

-- The spectrum kernel is the inner product of the count vectors.
private theorem spectrumKernel_eq_inner [Fintype α] [DecidableEq α] (ℓ : ℕ) (x x' : List α) :
    (spectrumKernel ℓ x x' : ℝ) =
      ⟪(WithLp.toLp 2 fun s => (kmerSpectrum ℓ x s : ℝ) : EuclideanSpace ℝ (Fin ℓ → α)),
        WithLp.toLp 2 fun s => (kmerSpectrum ℓ x' s : ℝ)⟫ := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [spectrumKernel, dotProduct, star_trivial, Int.cast_sum, Int.cast_mul]
  exact sum_congr rfl fun s _ => mul_comm _ _

-- The weighted degree kernel of sequences of length at most `L` is the inner product of the
-- features `√β_d 1{x[l : l + d] = s}`.
private theorem weightedDegreeKernel_eq_inner [Fintype α] [DecidableEq α] (ℓ L : ℕ) {β : ℕ → ℝ}
    (hβ : ∀ d ∈ Icc 1 ℓ, 0 ≤ β d) {x x' : List α} (hx : x.length ≤ L) :
    weightedDegreeKernel ℓ β x x' =
      ⟪(WithLp.toLp 2 fun i : (Σ d : Icc 1 ℓ, Fin (L + 1 - d) × (Fin d → α)) =>
          √(β i.1) * if (x.drop i.2.1).take i.1 = List.ofFn i.2.2 then 1 else 0 :
          EuclideanSpace ℝ (Σ d : Icc 1 ℓ, Fin (L + 1 - d) × (Fin d → α))),
        WithLp.toLp 2 fun i : (Σ d : Icc 1 ℓ, Fin (L + 1 - d) × (Fin d → α)) =>
          √(β i.1) * if (x'.drop i.2.1).take i.1 = List.ofFn i.2.2 then 1 else 0⟫ := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [Fintype.sum_sigma, weightedDegreeKernel, ← sum_coe_sort (Icc 1 ℓ) (fun d => β d *
    (#{l ∈ range (min x.length x'.length + 1 - d) | (x.drop l).take d = (x'.drop l).take d} : ℝ))]
  refine sum_congr rfl fun d _ => ?_
  have hd := mem_Icc.1 d.2
  rw [card_window_eq_sum (L := L) hd.1 hx]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hsq : √(β d) * √(β d) = β d := Real.mul_self_sqrt (hβ d d.2)
  split_ifs <;> simp [hsq]

/-- **Positive definiteness of the spectrum, mixed spectrum and weighted degree kernels.** Let
$\Sigma$ be a finite alphabet and $\ell$ a length. For a sequence $x$ over $\Sigma$ and a word
$s \in \Sigma^d$, let $\Phi_d(x)_s$ be the number of occurrences of $s$ in $x$, let
$k^{\mathrm{spec}}_d(x, x') = \sum_{s \in \Sigma^d} \Phi_d(x)_s \, \Phi_d(x')_s$ be the
$d$-spectrum kernel, and let $x[l : l + d]$ be the substring of the letters of $x$ at positions
$l, \dots, l + d - 1$, positions being counted from $0$; it has fewer than $d$ letters when
$l + d > |x|$. A real function $k$ of two sequences is a positive-definite kernel when all its
kernel matrices $(k(x_a, x_b))_{a, b}$, for finitely many sequences $x_1, \dots, x_n$, are
symmetric positive semidefinite. Then:

1. the $\ell$-spectrum kernel is an explicit inner product: for all sequences $x, x'$,
   $k^{\mathrm{spec}}_\ell(x, x') = \langle \Phi_\ell(x), \Phi_\ell(x') \rangle$, the inner product
   in $\mathbb R^{\Sigma^\ell}$ of the vectors of counts;
2. $k^{\mathrm{spec}}_\ell$ is a positive-definite kernel;
3. for weights $\beta_d \ge 0$, $1 \le d \le \ell$, and sequences $x, x'$ with $|x| \le L$, in
   particular of the common length $L$, the weighted degree kernel
   $k^{\mathrm{WD}}_\ell(x, x') = \sum_{d=1}^{\ell} \beta_d \, N_d(x, x')$, where $N_d(x, x')$ is
   the number of positions $l$ with $x[l : l + d] = x'[l : l + d]$ and $l + d \le |x|, |x'|$, is the
   inner product $\langle \Psi(x), \Psi(x') \rangle$ of the features
   $\Psi(x)_{d, l, s} = \sqrt{\beta_d} \, \mathbf 1\{x[l : l + d] = s\}$, indexed by the lengths
   $1 \le d \le \ell$, the positions $0 \le l \le L - d$ and the words $s \in \Sigma^d$;
4. for weights $\beta_d \ge 0$, $1 \le d \le \ell$, the weighted degree kernel is a
   positive-definite kernel on all sequences;
5. nonnegative combinations of positive-definite kernels are positive definite: for a finite set
   $t$ of natural numbers, positive-definite kernels $k_i$ on sequences and weights $c_i \ge 0$,
   $i \in t$, the kernel $\sum_{i \in t} c_i k_i$ is positive definite;
6. for weights $\beta_d \ge 0$, $1 \le d \le \ell$, the mixed spectrum kernel
   $k^{\mathrm{mix}}_\ell = \sum_{d=1}^{\ell} \beta_d k^{\mathrm{spec}}_d$ is a positive-definite
   kernel.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels describing ℓ-mer content,
Eq. (11))][benhur2008support] (item 1), and the ATLAS roadmap page *Spectrum and weighted degree
string kernels*, property 1 (items 2–6). The proofs are derived here. -/
theorem isPosDefKernel_spectrum_mixed_weightedDegree [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    (∀ x x' : List α, (spectrumKernel ℓ x x' : ℝ) =
      ⟪(WithLp.toLp 2 fun s => (kmerSpectrum ℓ x s : ℝ) : EuclideanSpace ℝ (Fin ℓ → α)),
        WithLp.toLp 2 fun s => (kmerSpectrum ℓ x' s : ℝ)⟫) ∧
    IsPosDefKernel (fun x x' : List α => (spectrumKernel ℓ x x' : ℝ)) ∧
    (∀ (L : ℕ) (β : ℕ → ℝ), (∀ d ∈ Icc 1 ℓ, 0 ≤ β d) → ∀ x x' : List α, x.length ≤ L →
      weightedDegreeKernel ℓ β x x' =
        ⟪(WithLp.toLp 2 fun i : (Σ d : Icc 1 ℓ, Fin (L + 1 - d) × (Fin d → α)) =>
            √(β i.1) * if (x.drop i.2.1).take i.1 = List.ofFn i.2.2 then 1 else 0 :
            EuclideanSpace ℝ (Σ d : Icc 1 ℓ, Fin (L + 1 - d) × (Fin d → α))),
          WithLp.toLp 2 fun i : (Σ d : Icc 1 ℓ, Fin (L + 1 - d) × (Fin d → α)) =>
            √(β i.1) * if (x'.drop i.2.1).take i.1 = List.ofFn i.2.2 then 1 else 0⟫) ∧
    (∀ β : ℕ → ℝ, (∀ d ∈ Icc 1 ℓ, 0 ≤ β d) →
      IsPosDefKernel (weightedDegreeKernel (α := α) ℓ β)) ∧
    (∀ (t : Finset ℕ) (c : ℕ → ℝ) (k : ℕ → List α → List α → ℝ), (∀ i ∈ t, 0 ≤ c i) →
      (∀ i ∈ t, IsPosDefKernel (k i)) → IsPosDefKernel fun x x' => ∑ i ∈ t, c i * k i x x') ∧
    ∀ β : ℕ → ℝ, (∀ d ∈ Icc 1 ℓ, 0 ≤ β d) →
      IsPosDefKernel (mixedSpectrumKernel (α := α) ℓ β) := by
  have hspec : ∀ d, IsPosDefKernel (fun x x' : List α => (spectrumKernel d x x' : ℝ)) :=
    fun d => isPosDefKernel_of_eq_inner _ (spectrumKernel_eq_inner d)
  refine ⟨spectrumKernel_eq_inner ℓ, hspec ℓ,
    fun L β hβ x x' hx => weightedDegreeKernel_eq_inner ℓ L hβ hx, fun β hβ => ?_,
    fun t c k hc hk => isPosDefKernel_sum_mul t c k hc hk,
    fun β hβ => isPosDefKernel_sum_mul (Icc 1 ℓ) β _ hβ fun d _ => hspec d⟩
  intro n xs
  set L := univ.sup fun a => (xs a).length
  have hL : ∀ a, (xs a).length ≤ L := fun a => le_sup (f := fun a => (xs a).length) (mem_univ a)
  exact isPosDefKernel_of_eq_inner (X := Fin n) _
    (fun a b => weightedDegreeKernel_eq_inner ℓ L hβ (x := xs a) (x' := xs b) (hL a)) n id

/-! ### The linearly decreasing weights -/

/-- **Sum, positivity and linear decrease of the weighted degree weights.** For a maximal length
$\ell$, the weights $\beta_d = 2 (\ell - d + 1) / (\ell (\ell + 1))$ satisfy:

1. if $\ell \ge 1$, they add up to $1$: $\sum_{d=1}^{\ell} \beta_d = 1$;
2. $\beta_d > 0$ for $1 \le d \le \ell$;
3. they decrease linearly in $d$: $\beta_{d+1} = \beta_d - 2 / (\ell (\ell + 1))$ for every
   natural number $d$, with the convention $x / 0 = 0$ for $\ell = 0$.

Source: the ATLAS roadmap page *Spectrum and weighted degree string kernels*, which states that
these weights decrease linearly in $d$ and add up to $1$ (items 1 and 3). Item 2 and the proofs
are derived here. -/
theorem weightedDegreeWeight_sum (ℓ : ℕ) :
    (1 ≤ ℓ → ∑ d ∈ Icc 1 ℓ, weightedDegreeWeight ℓ d = 1) ∧
    (∀ d ∈ Icc 1 ℓ, 0 < weightedDegreeWeight ℓ d) ∧
    ∀ d, weightedDegreeWeight ℓ (d + 1) = weightedDegreeWeight ℓ d - 2 / ((ℓ : ℝ) * (ℓ + 1)) := by
  refine ⟨fun hℓ => ?_, fun d hd => ?_, fun d => ?_⟩
  · have hD : (ℓ : ℝ) * (ℓ + 1) ≠ 0 := by positivity
    -- Gauss's sum `0 + 1 + ⋯ + (ℓ - 1) = ℓ (ℓ - 1) / 2`, from Mathlib.
    have hgauss : (∑ k ∈ range ℓ, (k : ℝ)) * 2 = ℓ * (ℓ - 1) := by
      have h : ((∑ k ∈ range ℓ, k : ℕ) : ℝ) * 2 = ((ℓ * (ℓ - 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_range_id_mul_two ℓ
      push_cast [Nat.cast_sub hℓ] at h
      exact h
    have hsum : ∑ d ∈ Icc 1 ℓ, ((ℓ : ℝ) - d + 1) = ℓ * (ℓ + 1) / 2 := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have hk : ∑ k ∈ range ℓ, ((ℓ : ℝ) - ((1 + k : ℕ) : ℝ) + 1) =
          ∑ k ∈ range ℓ, ((ℓ : ℝ) - k) := sum_congr rfl fun k _ => by push_cast; ring
      rw [hk, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith
    simp only [weightedDegreeWeight]
    rw [← sum_div, ← mul_sum, hsum]
    field_simp
  · have hd' := mem_Icc.1 hd
    have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hd'.1.trans hd'.2
    have hdℓ : (d : ℝ) ≤ ℓ := by exact_mod_cast hd'.2
    unfold weightedDegreeWeight
    exact div_pos (by linarith) (by positivity)
  · unfold weightedDegreeWeight
    rw [div_sub_div_same]
    congr 1
    push_cast
    ring

/-! ### Weighted degree as position-wise mixed spectrum -/

/-- **The weighted degree kernel as mixed spectrum terms at each position.** Let $\Sigma$ be a
finite alphabet, $\ell$ a length and $\beta_1, \dots, \beta_\ell$ real weights. For a sequence $x$,
let $x[l : l + d]$ be the substring of the letters of $x$ at positions $l, \dots, l + d - 1$,
positions being counted from $0$; it has fewer than $d$ letters when $l + d > |x|$. Let
$k^{\mathrm{spec}}_d(u, u') = \sum_{s \in \Sigma^d} \Phi_d(u)_s \Phi_d(u')_s$ be the $d$-spectrum
kernel, $\Phi_d(u)_s$ being the number of occurrences of the word $s$ of length $d$ in $u$, and let
$k^{\mathrm{WD}}_\ell(x, x') = \sum_{d=1}^{\ell} \beta_d \, N_d(x, x')$ be the weighted degree
kernel, $N_d(x, x')$ being the number of positions $l$ with $l + d \le |x|, |x'|$ and
$x[l : l + d] = x'[l : l + d]$. Then:

1. for all sequences $x, x'$, of equal or different lengths,
   $k^{\mathrm{WD}}_\ell(x, x') = \sum_{l=0}^{|x|-1} \sum_{d=1}^{\ell} \beta_d \,
   k^{\mathrm{spec}}_d(x[l : l + d], x'[l : l + d])$: at each position $l$, the weighted degree
   kernel adds the mixed spectrum terms of the substrings of $x$ and $x'$ starting at $l$;
2. the spectrum kernel depends only on which words of length $d$ occur, and how often, not on
   where they occur: for two sequences $x, y$ whose lists of substrings of $d$ consecutive letters
   agree up to order, and every sequence $x'$, $\Phi_d(x) = \Phi_d(y)$ and
   $k^{\mathrm{spec}}_d(x, x') = k^{\mathrm{spec}}_d(y, x')$.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels using positional
information)][benhur2008support]: its first paragraph, that the kernels of the section on
ℓ-mer content ignore where the substrings occur (item 2), and the sentence after the weighting
that follows Eq. (13), that the weighted degree kernel amounts to a mixed spectrum kernel at each
position up to boundary effects (item 1). The exact identity of item 1 and the form of item 2 are
derived here. -/
theorem weightedDegreeKernel_eq_sum_spectrumKernel [Fintype α] [DecidableEq α] (ℓ : ℕ)
    (β : ℕ → ℝ) :
    (∀ x x' : List α, weightedDegreeKernel ℓ β x x' =
      ∑ l ∈ range x.length, ∑ d ∈ Icc 1 ℓ,
        β d * spectrumKernel d ((x.drop l).take d) ((x'.drop l).take d)) ∧
    ∀ (d : ℕ) (x y x' : List α), (kmers d x).Perm (kmers d y) →
      kmerSpectrum d x = kmerSpectrum d y ∧
        spectrumKernel d x x' = spectrumKernel d y x' := by
  refine ⟨fun x x' => ?_, fun d x y x' h => ?_⟩
  · rw [sum_comm, weightedDegreeKernel]
    refine sum_congr rfl fun d hd => ?_
    have hd1 := (mem_Icc.1 hd).1
    rw [← mul_sum]
    congr 1
    have hshort : ∀ l, spectrumKernel d ((x.drop l).take d) ((x'.drop l).take d) =
        if l + d ≤ x.length ∧ (x.drop l).take d = (x'.drop l).take d then 1 else 0 := by
      intro l
      rw [spectrumKernel_short (by simp) (by simp)]
      simp only [List.length_take, List.length_drop]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    simp only [hshort]
    push_cast
    rw [sum_boole, filter_window_eq hd1 (by omega)]
  · have hf : kmerSpectrum d x = kmerSpectrum d y := by
      funext s
      simp only [kmerSpectrum, Multiset.coe_eq_coe.2 h]
    exact ⟨hf, by simp only [spectrumKernel, hf]⟩

/-! ### Only occurring words contribute -/

/-- **Only the occurring words contribute to the spectrum kernel.** Let $\Sigma$ be a finite
alphabet with $|\Sigma|$ letters and $\ell$ a length. For a sequence $x$ and a word
$s \in \Sigma^\ell$, let $\Phi_\ell(x)_s$ be the number of occurrences of $s$ in $x$, and let
$k^{\mathrm{spec}}_\ell(x, x') = \sum_{s \in \Sigma^\ell} \Phi_\ell(x)_s \, \Phi_\ell(x')_s$ be the
$\ell$-spectrum kernel. Its feature space $\mathbb R^{\Sigma^\ell}$, of the vectors of counts, has
one coordinate for each of the $|\Sigma|^\ell$ words of length $\ell$. The count $\Phi_\ell(x)_s$ is
nonzero exactly when $s$ occurs in $x$, as one of its $|x| + 1 - \ell$ substrings of $\ell$
consecutive letters (none when $|x| < \ell$). For all sequences $x, x'$,
$k^{\mathrm{spec}}_\ell(x, x') = \sum_{s \in S_x} \Phi_\ell(x)_s \, \Phi_\ell(x')_s$, where the
set $S_x$ of the words occurring in $x$ has at most $|x| + 1 - \ell$ elements, the difference
being read as $0$ when $|x| < \ell$.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels describing ℓ-mer content,
the text after Eq. (11))][benhur2008support]: the $|\Sigma|^\ell$ dimensions of the feature
space, and that only the ℓ-mers occurring in the sequences contribute to the inner
product. The bound $|x| + 1 - \ell$ on their number is derived here. -/
theorem spectrumKernel_eq_sum_occurring [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    Fintype.card (Fin ℓ → α) = Fintype.card α ^ ℓ ∧
    (∀ (x : List α) (s : Fin ℓ → α), kmerSpectrum ℓ x s ≠ 0 ↔ List.ofFn s ∈ kmers ℓ x) ∧
    ∀ x x' : List α,
      spectrumKernel ℓ x x' = ∑ s ∈ univ.filter (fun s : Fin ℓ → α => List.ofFn s ∈ kmers ℓ x),
          kmerSpectrum ℓ x s * kmerSpectrum ℓ x' s ∧
        #(univ.filter fun s : Fin ℓ → α => List.ofFn s ∈ kmers ℓ x) ≤ x.length + 1 - ℓ := by
  have hne : ∀ (x : List α) (s : Fin ℓ → α), kmerSpectrum ℓ x s ≠ 0 ↔ List.ofFn s ∈ kmers ℓ x :=
    fun x s => by rw [kmerSpectrum, Nat.cast_ne_zero, Multiset.count_ne_zero, Multiset.mem_coe]
  refine ⟨by simp, hne, fun x x' => ⟨?_, ?_⟩⟩
  · rw [spectrumKernel, sum_filter_of_ne]
    intro s _ hs
    exact (hne x s).1 (left_ne_zero_of_mul hs)
  · calc #(univ.filter fun s : Fin ℓ → α => List.ofFn s ∈ kmers ℓ x)
        ≤ (kmers ℓ x).toFinset.card := by
          refine card_le_card_of_injOn (fun s => List.ofFn s) (fun s hs => ?_) ?_
          · rw [coe_filter] at hs
            simp only [mem_univ, true_and] at hs
            exact List.mem_toFinset.2 hs
          · intro s _ t _ hst
            exact List.ofFn_injective hst
      _ ≤ (kmers ℓ x).length := List.toFinset_card_le _
      _ = x.length + 1 - ℓ := by simp [kmers]

/-! ### Composition with a polynomial kernel -/

/-- **The spectrum kernel composed with a polynomial kernel.** Let $\Sigma$ be a finite alphabet,
$\ell$ a length, $p$ a natural number and $\kappa \ge 0$ a real number. Let $\Phi_\ell(x)_s$ be
the number of occurrences of the word $s \in \Sigma^\ell$ in the sequence $x$, and let
$k^{\mathrm{spec}}_\ell(x, x') = \sum_{s \in \Sigma^\ell} \Phi_\ell(x)_s \, \Phi_\ell(x')_s$ be the
$\ell$-spectrum kernel. Then:

1. for all sequences $x, x'$, $(k^{\mathrm{spec}}_\ell(x, x') + \kappa)^p =
   \langle \Psi(x), \Psi(x') \rangle$, where the features $\Psi(x)$ are indexed by the tuples
   $(s_1, \dots, s_q)$ of $q \le p$ words of length $\ell$, with
   $\Psi(x)_{(s_1, \dots, s_q)} = \sqrt{\binom{p}{q} \kappa^{p - q}} \,
   \Phi_\ell(x)_{s_1} \cdots \Phi_\ell(x)_{s_q}$: products of up to $p$ counts of words of length
   $\ell$, which count the co-occurrences of up to $p$ such words;
2. $(x, x') \mapsto (k^{\mathrm{spec}}_\ell(x, x') + \kappa)^p$ is a positive-definite kernel: all
   its kernel matrices are symmetric positive semidefinite.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the unnumbered display in the last paragraph of the
section on kernels using positional information)][benhur2008support]: the kernel
$(k^{\mathrm{spec}}_\ell + \kappa)^p$, the polynomial kernel of Eq. (9), of degree $p$ ($d$ in the
source), combined with the ℓ-spectrum kernel, which can model up to $p$ co-occurrences of ℓ-mers;
and the ATLAS roadmap page *Spectrum and weighted degree string kernels*, property 4: the features
are products of up to $p$ counts of ℓ-mers, and the kernel is positive semidefinite. The explicit
feature map of item 1 and the proofs are derived here. -/
theorem spectrumKernel_add_pow_eq_inner [Fintype α] [DecidableEq α] (ℓ p : ℕ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    (∀ x x' : List α, ((spectrumKernel ℓ x x' : ℝ) + κ) ^ p =
      ⟪(WithLp.toLp 2 fun i : (Σ q : Fin (p + 1), Fin q → Fin ℓ → α) =>
          √((p.choose i.1 : ℝ) * κ ^ (p - i.1)) * ∏ j, (kmerSpectrum ℓ x (i.2 j) : ℝ) :
          EuclideanSpace ℝ (Σ q : Fin (p + 1), Fin q → Fin ℓ → α)),
        WithLp.toLp 2 fun i : (Σ q : Fin (p + 1), Fin q → Fin ℓ → α) =>
          √((p.choose i.1 : ℝ) * κ ^ (p - i.1)) * ∏ j, (kmerSpectrum ℓ x' (i.2 j) : ℝ)⟫) ∧
    IsPosDefKernel fun x x' : List α => ((spectrumKernel ℓ x x' : ℝ) + κ) ^ p := by
  have key : ∀ x x' : List α, ((spectrumKernel ℓ x x' : ℝ) + κ) ^ p =
      ⟪(WithLp.toLp 2 fun i : (Σ q : Fin (p + 1), Fin q → Fin ℓ → α) =>
          √((p.choose i.1 : ℝ) * κ ^ (p - i.1)) * ∏ j, (kmerSpectrum ℓ x (i.2 j) : ℝ) :
          EuclideanSpace ℝ (Σ q : Fin (p + 1), Fin q → Fin ℓ → α)),
        WithLp.toLp 2 fun i : (Σ q : Fin (p + 1), Fin q → Fin ℓ → α) =>
          √((p.choose i.1 : ℝ) * κ ^ (p - i.1)) * ∏ j, (kmerSpectrum ℓ x' (i.2 j) : ℝ)⟫ := by
    intro x x'
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    rw [Fintype.sum_sigma, add_pow]
    rw [← Fin.sum_univ_eq_sum_range (fun m => (spectrumKernel ℓ x x' : ℝ) ^ m * κ ^ (p - m) *
      (p.choose m : ℝ))]
    refine sum_congr rfl fun q _ => ?_
    have hc : (0 : ℝ) ≤ (p.choose q : ℝ) * κ ^ (p - q) := by positivity
    have hsq : √((p.choose q : ℝ) * κ ^ (p - q)) * √((p.choose q : ℝ) * κ ^ (p - q)) =
        (p.choose q : ℝ) * κ ^ (p - q) := Real.mul_self_sqrt hc
    have hpow : (spectrumKernel ℓ x x' : ℝ) ^ (q : ℕ) = ∑ f : Fin q → Fin ℓ → α,
        (∏ j, (kmerSpectrum ℓ x (f j) : ℝ)) * ∏ j, (kmerSpectrum ℓ x' (f j) : ℝ) := by
      rw [spectrumKernel, Int.cast_sum]
      simp only [Int.cast_mul]
      rw [sum_pow', Fintype.piFinset_univ]
      exact sum_congr rfl fun f _ => prod_mul_distrib
    rw [hpow, sum_mul, sum_mul]
    refine sum_congr rfl fun f _ => ?_
    calc _ = (√((p.choose q : ℝ) * κ ^ (p - q)) * √((p.choose q : ℝ) * κ ^ (p - q))) *
          ((∏ j, (kmerSpectrum ℓ x (f j) : ℝ)) * ∏ j, (kmerSpectrum ℓ x' (f j) : ℝ)) := by
          rw [hsq]
          ring
      _ = _ := by ring
  exact ⟨key, isPosDefKernel_of_eq_inner _ key⟩

end Cslib.Bioinformatics.StringKernels
