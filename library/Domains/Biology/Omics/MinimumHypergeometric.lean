/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.Statistics.ExactTests.TailPValue
public import Mathlib.Probability.Distributions.Uniform

import MathlibExt.Probability.Statistics.ExactTests.FisherExact
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact p-value of the minimum hypergeometric score

A ranked list of `N` elements carries a binary label vector `v : Fin N → Bool`, entry `i`
(counted from `0`) being the label of the element of rank `i + 1`. The label vectors with exactly
`B` ones form the set `Λ` (`labelVectors N B`), and `b_n(v)` (`onesAmongTop v n`) is the number
of ones among the first `n` entries of `v`. The hypergeometric upper tail `HGT(b; N, B, n)`
(`hypergeometricUpperTail N B n b`) is `upperTail (hypergeometric N n B hn hB).toMeasure b`, the
probability of at least `b` marked items in `B` draws without replacement from `N` items of which
`n` are marked, when `hn : n ≤ N` and `hB : B ≤ N`, and `0` otherwise. The minimum
hypergeometric score is `mHG(v) = min_{1 ≤ n < N} HGT(b_n(v); N, B, n)` (`mHGScore N B v`), taken
in `WithTop ℝ`; for `N ≤ 1` the range of cutoffs is empty and the minimum is `⊤`.

For `p : ℝ`, the rejecting points are the grid points `(n, b) ∈ ℕ × ℕ` with `1 ≤ n < N` and
`HGT(b; N, B, n) ≤ p` (`rejectingSet N B p`), and `Π_R(n, b)` (`avoidingPathCount N B p n b`,
for `n : ℕ` and `b : ℤ`) is the number of monotone lattice paths from `(0, 0)` to `(n, b)` with
steps `(1, 0)` and `(1, 1)` that visit no rejecting point. A path with `n` steps is encoded by its
steps `s : Fin n → Bool`, step `i` being `(1, 1)` when `s i` holds and `(1, 0)` otherwise; it
visits the points `(k, b_k(s))` for `0 ≤ k ≤ n`. A label vector of `Λ` is thus itself the path
from `(0, 0)` to `(N, B)` whose step `i` is `(1, v i)`, and `mHG(v) ≤ p` exactly when this path
visits a rejecting point.

## Main results

* `card_labelVectors`: `Λ` has `C(N, B)` elements.
* `hypergeometricUpperTail_eq`: for `n ≤ N` and `B ≤ N`,
  `HGT(b; N, B, n) = ∑_{i=b}^{min(n, B)} C(n, i) * C(N - n, B - i) / C(N, B)`.
* `mHGScore_le_iff`: `mHG(v) ≤ p` exactly when `HGT(b_n(v); N, B, n) ≤ p` for some cutoff
  `1 ≤ n < N`.
* `measureReal_mHGScore_le`: for `B ≤ N`, every real `p` and `v` uniform on `Λ`,
  `P(mHG(v) ≤ p) = 1 - Π_R(N, B) / C(N, B)`.
* `avoidingPathCount_zero_zero`, `avoidingPathCount_of_neg_or_lt`, `avoidingPathCount_of_mem` and
  `avoidingPathCount_succ`: `Π_R(0, 0) = 1`; `Π_R(n, b) = 0` when `b < 0`, `b > n` or `(n, b)` is
  rejecting; and `Π_R(n + 1, b) = Π_R(n, b) + Π_R(n, b - 1)` when `(n + 1, b)` is not rejecting.
* `mHGScore_exact_pValue`: the identity and the recursion together, for any `B ≤ N` and any real
  `p`.

## References

* E. Eden, D. Lipson, S. Yogev and Z. Yakhini, *Discovering motifs in ranked lists of DNA
  sequences*, PLoS Comput. Biol. **3** (2007), e39, Materials and Methods, "The minimum
  hypergeometric score" (Equations 2 and 3) and "Calculating the p-value of the mHG score"
  (Equation 4 and Figure 8),
  [doi:10.1371/journal.pcbi.0030039](https://doi.org/10.1371/journal.pcbi.0030039).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics

namespace Domains.Biology.Omics.MinimumHypergeometric

/-- **Label vectors with $B$ ones.** For natural numbers $N$ and $B$, the set
$\Lambda = \{\lambda \in \{0,1\}^N : \sum_i \lambda_i = B\}$ of binary label vectors over a ranked
list of $N$ elements with exactly $B$ ones (for example, promoters ranked by a binding signal,
labelled $1$ when they contain a motif).

In the definition below a label is a boolean, true read as $1$, and entry $i$ of a vector, counted
from $0$, is the label of the element of rank $i + 1$. Allowing $B > N$, for which the set
is empty, is introduced here; the page's setting $0 \le B \le N$ is the intended one.

Source: as defined on the repository page `exact-p-value-of-the-minimum-hypergeometric-score.md`
in the folder `minimum-hypergeometric-enrichment/` of
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/genomic-data-analysis/`,
which credits [E. Eden, D. Lipson, S. Yogev and Z. Yakhini, *Discovering motifs in ranked lists of
DNA sequences*][eden2007discovering] (Materials and Methods: "The minimum hypergeometric score",
"Calculating the p-value of the mHG score" (Equation 4, Figure 8)) (not read; unverified). -/
def labelVectors (N B : ℕ) : Finset (Fin N → Bool) :=
  {v | ∑ i, (v i).toNat = B}

/-- **Ones among the top $n$ elements.** For a binary label vector $\lambda$ and a natural number
$n$, $b_n(\lambda) = \sum_{i \le n} \lambda_i$ is the number of ones among the top $n$ elements of
the ranked list.

In the definition below the vector has any length $m$, its entries are counted from $0$, and the
top $n$ elements are the entries with index below $n$. Allowing any length and any $n$ is
introduced here (for $n \ge m$ all the ones are counted); the page's setting, a vector of
$\Lambda$ over $N$ elements and $1 \le n \le N$, is the intended one.

Source: as defined on the repository page `exact-p-value-of-the-minimum-hypergeometric-score.md`
in the folder `minimum-hypergeometric-enrichment/` of
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/genomic-data-analysis/`,
which credits [E. Eden, D. Lipson, S. Yogev and Z. Yakhini, *Discovering motifs in ranked lists of
DNA sequences*][eden2007discovering] (Materials and Methods: "The minimum hypergeometric score",
"Calculating the p-value of the mHG score" (Equation 4, Figure 8)) (not read; unverified). -/
def onesAmongTop {m : ℕ} (v : Fin m → Bool) (n : ℕ) : ℕ :=
  ∑ i : Fin m with i.val < n, (v i).toNat

/-- **Hypergeometric upper tail.** For natural numbers $N$, $B$, $n$ and $b$ with $n \le N$ and
$B \le N$, the hypergeometric upper tail is

$$\mathrm{HGT}(b; N, B, n) = \sum_{i = b}^{\min(n, B)}
\frac{\binom{n}{i}\binom{N - n}{B - i}}{\binom{N}{B}},$$

the probability of at least $b$ marked items in $B$ draws without replacement from $N$ items of
which $n$ are marked.

In the definition below it is the upper tail at $b$ of the hypergeometric law with $N$ items, $n$
of them marked, and $B$ draws, which equals the displayed sum. Allowing $n > N$ or $B > N$, with
value $0$, is introduced here; the page's setting $n \le N$ and $B \le N$ is the intended one.

Source: as defined on the repository page `exact-p-value-of-the-minimum-hypergeometric-score.md`
in the folder `minimum-hypergeometric-enrichment/` of
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/genomic-data-analysis/`,
which credits [E. Eden, D. Lipson, S. Yogev and Z. Yakhini, *Discovering motifs in ranked lists of
DNA sequences*][eden2007discovering] (Materials and Methods: "The minimum hypergeometric score",
"Calculating the p-value of the mHG score" (Equation 4, Figure 8)) (not read; unverified). -/
noncomputable def hypergeometricUpperTail (N B n b : ℕ) : ℝ :=
  if h : n ≤ N ∧ B ≤ N then ExactTests.upperTail (hypergeometric N n B h.1 h.2).toMeasure b else 0

/-- **Minimum hypergeometric (mHG) score.** For `N B : ℕ` and a label vector `v : Fin N → Bool`,
`mHG(v) = min_{1 ≤ n < N} HGT(b_n(v); N, B, n)`, the infimum in `WithTop ℝ` over the cutoffs
`1 ≤ n < N`, which is `⊤` when `N ≤ 1`, as there is then no cutoff. Here `b_n(v)` is the number of
ones among the first `n` entries of `v`, and `HGT(b; N, B, n)` is the hypergeometric upper tail
`upperTail (hypergeometric N n B hn hB).toMeasure b`, the probability of at least `b` marked items
in `B` draws without replacement from `N` items of which `n` are marked, when `hn : n ≤ N` and
`hB : B ≤ N`, and `0` otherwise. Eden, Lipson, Yogev and Yakhini (2007), Equations 2 and 3. -/
noncomputable def mHGScore (N B : ℕ) (v : Fin N → Bool) : WithTop ℝ :=
  (Ico 1 N).inf fun n => (hypergeometricUpperTail N B n (onesAmongTop v n) : WithTop ℝ)

/-- **Rejecting points.** For natural numbers $N$ and $B$ and a real number $p$, a grid point
$(n, b)$ with $1 \le n < N$ is *rejecting* if $\mathrm{HGT}(b; N, B, n) \le p$, where
$\mathrm{HGT}(b; N, B, n) = \sum_{i = b}^{\min(n, B)} \binom{n}{i}\binom{N-n}{B-i} / \binom{N}{B}$
is the hypergeometric upper tail, the probability of at least $b$ marked items in $B$ draws without
replacement from $N$ items of which $n$ are marked, and $R = R(p)$ is the set of rejecting points.

In the definition below the grid points are pairs of natural numbers. Allowing $B > N$, where the
tail is read as $0$, is introduced here; the page's setting $B \le N$ is the intended one.

Source: as defined on the repository page `exact-p-value-of-the-minimum-hypergeometric-score.md`
in the folder `minimum-hypergeometric-enrichment/` of
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/genomic-data-analysis/`,
which credits [E. Eden, D. Lipson, S. Yogev and Z. Yakhini, *Discovering motifs in ranked lists of
DNA sequences*][eden2007discovering] (Materials and Methods: "The minimum hypergeometric score",
"Calculating the p-value of the mHG score" (Equation 4, Figure 8)) (not read; unverified). -/
def rejectingSet (N B : ℕ) (p : ℝ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 < N ∧ hypergeometricUpperTail N B x.1 x.2 ≤ p}

open scoped Classical in
/-- **Lattice paths avoiding the mHG rejecting points.** For `N B : ℕ`, `p : ℝ`, `n : ℕ` and
`b : ℤ`, `Π_R(n, b)` is the number of monotone lattice paths from `(0, 0)` to `(n, b)` with steps
`(1, 0)` and `(1, 1)` that visit no rejecting point, that is, no grid point `(k, j) ∈ ℕ × ℕ` with
`1 ≤ k < N` and `HGT(j; N, B, k) ≤ p`. Here `HGT(j; N, B, k)` is the hypergeometric upper tail
`upperTail (hypergeometric N k B hk hB).toMeasure j`, the probability of at least `j` marked items
in `B` draws without replacement from `N` items of which `k` are marked, when `hk : k ≤ N` and
`hB : B ≤ N`, and `0` otherwise. A path is encoded by its steps `s : Fin n → Bool`, step `i` being
`(1, 1)` when `s i` holds and `(1, 0)` otherwise; it visits the points `(k, b_k(s))` for
`0 ≤ k ≤ n`, where `b_k(s)` is the number of `(1, 1)` steps among the first `k`, and ends at
`(n, b_n(s))`. Eden, Lipson, Yogev and Yakhini (2007), "Calculating the p-value of the mHG
score". -/
noncomputable def avoidingPathCount (N B : ℕ) (p : ℝ) (n : ℕ) (b : ℤ) : ℕ :=
  #{s : Fin n → Bool | ((∑ i, (s i).toNat : ℕ) : ℤ) = b ∧
    ∀ k ≤ n, (k, onesAmongTop s k) ∉ rejectingSet N B p}

/-! ### Paths avoiding a set of grid points -/

section Paths

variable (R : Set (ℕ × ℕ))

open scoped Classical in
-- The step sequences of length `n` with `b` up-steps whose path visits no point of `R`.
private noncomputable def pathsAvoiding (n : ℕ) (b : ℤ) : Finset (Fin n → Bool) :=
  {s | ((∑ i, (s i).toNat : ℕ) : ℤ) = b ∧ ∀ k ≤ n, (k, onesAmongTop s k) ∉ R}

private lemma mem_pathsAvoiding {n : ℕ} {b : ℤ} {s : Fin n → Bool} :
    s ∈ pathsAvoiding R n b ↔
      ((∑ i, (s i).toNat : ℕ) : ℤ) = b ∧ ∀ k ≤ n, (k, onesAmongTop s k) ∉ R := by
  simp [pathsAvoiding]

-- After `k ≥ m` entries, `b_k(v)` is the number of ones of `v`.
theorem onesAmongTop_of_le {m : ℕ} (v : Fin m → Bool) {k : ℕ} (hk : m ≤ k) :
    onesAmongTop v k = ∑ i, (v i).toNat := by
  unfold onesAmongTop
  rw [Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le i.2 hk]

private lemma sum_snoc {n : ℕ} (t : Fin n → Bool) (x : Bool) :
    ∑ i, ((Fin.snoc t x : Fin (n + 1) → Bool) i).toNat = ∑ i, (t i).toNat + x.toNat := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma onesAmongTop_snoc {n : ℕ} (t : Fin n → Bool) (x : Bool) {k : ℕ} (hk : k ≤ n) :
    onesAmongTop (Fin.snoc t x : Fin (n + 1) → Bool) k = onesAmongTop t k := by
  unfold onesAmongTop
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Nat.not_lt.2 hk]

private lemma card_pathsAvoiding_of_neg {n : ℕ} {b : ℤ} (hb : b < 0) :
    #(pathsAvoiding R n b) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_pathsAvoiding] at hs
  omega

private lemma card_pathsAvoiding_of_lt {n : ℕ} {b : ℤ} (hb : (n : ℤ) < b) :
    #(pathsAvoiding R n b) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_pathsAvoiding] at hs
  have hle : ∑ i, (s i).toNat ≤ n := by
    calc ∑ i, (s i).toNat ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => Bool.toNat_le _
      _ = n := by simp
  omega

private lemma card_pathsAvoiding_of_mem {n b : ℕ} (h : (n, b) ∈ R) :
    #(pathsAvoiding R n b) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_pathsAvoiding] at hs
  obtain ⟨hsum, havoid⟩ := hs
  have hb : ∑ i, (s i).toNat = b := by exact_mod_cast hsum
  have := havoid n le_rfl
  rw [onesAmongTop_of_le s le_rfl, hb] at this
  exact this h

private lemma card_pathsAvoiding_zero_zero (h : (0, 0) ∉ R) : #(pathsAvoiding R 0 0) = 1 := by
  have huniv : pathsAvoiding R 0 0 = univ := by
    ext s
    simp only [mem_pathsAvoiding, Finset.mem_univ, iff_true]
    refine ⟨by simp, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simpa [onesAmongTop] using h
  simp [huniv]

-- Splitting the paths to `(n + 1, b)` by their last step.
private lemma card_pathsAvoiding_succ {n b : ℕ} (h : (n + 1, b) ∉ R) :
    #(pathsAvoiding R (n + 1) b) =
      #(pathsAvoiding R n b) + #(pathsAvoiding R n ((b : ℤ) - 1)) := by
  have key : ∀ (t : Fin n → Bool) (x : Bool),
      (Fin.snoc t x : Fin (n + 1) → Bool) ∈ pathsAvoiding R (n + 1) b ↔
        t ∈ pathsAvoiding R n ((b : ℤ) - x.toNat) := by
    intro t x
    simp only [mem_pathsAvoiding, sum_snoc]
    constructor
    · rintro ⟨hsum, havoid⟩
      refine ⟨by omega, fun k hk => ?_⟩
      rw [← onesAmongTop_snoc t x hk]
      exact havoid k (by omega)
    · rintro ⟨hsum, havoid⟩
      refine ⟨by omega, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · rw [onesAmongTop_snoc t x (by omega)]
        exact havoid k (by omega)
      · obtain rfl : k = n + 1 := by omega
        rw [onesAmongTop_of_le _ le_rfl, sum_snoc]
        have hb : ∑ i, (t i).toNat + x.toNat = b := by omega
        rw [hb]
        exact h
  rw [Finset.card_eq_sum_ite (Finset.subset_univ _),
    Finset.card_eq_sum_ite (Finset.subset_univ (pathsAvoiding R n b)),
    Finset.card_eq_sum_ite (Finset.subset_univ (pathsAvoiding R n ((b : ℤ) - 1))),
    ← Equiv.sum_comp (Fin.snocEquiv fun _ => Bool), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.snocEquiv_apply, key, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, sub_zero]
  rw [add_comm]

-- With nothing to avoid, the paths to `(n, b)` are counted by `C(n, b)`.
private lemma card_pathsAvoiding_empty (n b : ℕ) : #(pathsAvoiding ∅ n b) = n.choose b := by
  induction n generalizing b with
  | zero =>
    rcases b with _ | b
    · simpa using card_pathsAvoiding_zero_zero ∅ (Set.notMem_empty _)
    · rw [card_pathsAvoiding_of_lt ∅ (by push_cast; omega), Nat.choose_zero_succ]
  | succ n ih =>
    rw [card_pathsAvoiding_succ ∅ (Set.notMem_empty _)]
    rcases b with _ | b
    · rw [ih 0, card_pathsAvoiding_of_neg ∅ (by norm_num)]
      simp
    · rw [ih (b + 1), show ((b + 1 : ℕ) : ℤ) - 1 = ((b : ℕ) : ℤ) by push_cast; ring, ih b,
        Nat.choose_succ_succ', add_comm]

end Paths

/-! ### The label vectors and the score -/

variable {N B : ℕ}

-- `Λ` has `C(N, B)` elements.
theorem card_labelVectors (N B : ℕ) : #(labelVectors N B) = N.choose B := by
  rw [← card_pathsAvoiding_empty N B]
  congr 1
  ext v
  rw [mem_pathsAvoiding]
  simp only [labelVectors, Finset.mem_filter, Finset.mem_univ, true_and, Set.notMem_empty,
    not_false_eq_true, implies_true, and_true, Nat.cast_inj]

-- For `n ≤ N` and `B ≤ N`,
-- `HGT(b; N, B, n) = ∑_{i=b}^{min(n, B)} C(n, i) * C(N - n, B - i) / C(N, B)`.
theorem hypergeometricUpperTail_eq {N B n : ℕ} (hn : n ≤ N) (hB : B ≤ N) (b : ℕ) :
    hypergeometricUpperTail N B n b =
      ∑ i ∈ Icc b (min n B), (n.choose i * (N - n).choose (B - i) : ℝ) / N.choose B := by
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := ⟨N - n, by omega⟩
  have htail : ExactTests.upperTail (hypergeometric (n + m) n B hn hB).toMeasure b =
      ∑ j ∈ Icc b B, hypergeometricReal (n + m) n B j :=
    ExactTests.fisherUpperPValue_eq_sum (n₁ := n) (n₂ := m) hB (fun _ : Unit => b) ()
  rw [hypergeometricUpperTail, dite_eq_left ⟨hn, hB⟩, htail,
    ← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right n B)) fun j hj hj' => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    exact hypergeometricReal_of_le (le_trans hi.2 (min_le_right n B))
  · rw [Finset.mem_Icc] at hj hj'
    exact hypergeometricReal_of_lt' (by omega)

-- `mHG(v) ≤ p` exactly when `HGT(b_n(v); N, B, n) ≤ p` at some cutoff `1 ≤ n < N`.
theorem mHGScore_le_iff {v : Fin N → Bool} {p : ℝ} :
    mHGScore N B v ≤ p ↔
      ∃ n, 1 ≤ n ∧ n < N ∧ hypergeometricUpperTail N B n (onesAmongTop v n) ≤ p := by
  rw [mHGScore, Finset.inf_le_iff (WithTop.coe_lt_top p)]
  simp [WithTop.coe_le_coe, and_assoc]

-- The label vectors whose score exceeds `p` are the paths to `(N, B)` that avoid `R(p)`.
private lemma filter_not_mHGScore_le (p : ℝ) :
    {v ∈ labelVectors N B | ¬mHGScore N B v ≤ p} = pathsAvoiding (rejectingSet N B p) N B := by
  ext v
  rw [Finset.mem_filter, mem_pathsAvoiding, mHGScore_le_iff]
  simp only [labelVectors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hsum, h⟩
    exact ⟨by exact_mod_cast hsum, fun k _ hk => h ⟨k, hk⟩⟩
  · rintro ⟨hsum, h⟩
    exact ⟨by exact_mod_cast hsum, fun ⟨n, h1, h2, hle⟩ => h n h2.le ⟨h1, h2, hle⟩⟩

/-! ### The count `Π_R` -/

private lemma avoidingPathCount_eq (N B : ℕ) (p : ℝ) (n : ℕ) (b : ℤ) :
    avoidingPathCount N B p n b = #(pathsAvoiding (rejectingSet N B p) n b) :=
  rfl

-- `Π_R(0, 0) = 1`.
theorem avoidingPathCount_zero_zero (N B : ℕ) (p : ℝ) : avoidingPathCount N B p 0 0 = 1 := by
  rw [avoidingPathCount_eq]
  exact card_pathsAvoiding_zero_zero _ fun h => by simp [rejectingSet] at h

-- `Π_R(n, b) = 0` when `b < 0` or `b > n`.
theorem avoidingPathCount_of_neg_or_lt {p : ℝ} {n : ℕ} {b : ℤ} (h : b < 0 ∨ (n : ℤ) < b) :
    avoidingPathCount N B p n b = 0 := by
  rw [avoidingPathCount_eq]
  rcases h with h | h
  · exact card_pathsAvoiding_of_neg _ h
  · exact card_pathsAvoiding_of_lt _ h

-- `Π_R(n, b) = 0` at a rejecting point `(n, b)`.
theorem avoidingPathCount_of_mem {p : ℝ} {n b : ℕ} (h : (n, b) ∈ rejectingSet N B p) :
    avoidingPathCount N B p n b = 0 := by
  rw [avoidingPathCount_eq]
  exact card_pathsAvoiding_of_mem _ h

-- `Π_R(n + 1, b) = Π_R(n, b) + Π_R(n, b - 1)` when `(n + 1, b)` is not rejecting.
theorem avoidingPathCount_succ {p : ℝ} {n b : ℕ} (h : (n + 1, b) ∉ rejectingSet N B p) :
    avoidingPathCount N B p (n + 1) b =
      avoidingPathCount N B p n b + avoidingPathCount N B p n ((b : ℤ) - 1) := by
  simp only [avoidingPathCount_eq]
  exact card_pathsAvoiding_succ _ h

/-! ### The exact p-value -/

-- For `B ≤ N`, every real `p` and `v` uniform on `Λ`, `P(mHG(v) ≤ p) = 1 - Π_R(N, B) / C(N, B)`.
theorem measureReal_mHGScore_le (hB : B ≤ N) (p : ℝ) :
    (Measure.uniformOfFinset (labelVectors N B)).real {v | mHGScore N B v ≤ p} =
      1 - (avoidingPathCount N B p N B : ℝ) / N.choose B := by
  classical
  have hC : (N.choose B : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hB).ne'
  have hsplit := Finset.card_filter_add_card_filter_not (s := labelVectors N B)
    (fun v => mHGScore N B v ≤ p)
  rw [filter_not_mHGScore_le, card_labelVectors, ← avoidingPathCount_eq] at hsplit
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, card_labelVectors]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hC]
  norm_cast
  convert hsplit using 3
  ext v
  simp

/-- **Exact p-value of the minimum hypergeometric score.** Let `N, B : ℕ` with `B ≤ N`, let `λ` be
uniform on the set `Λ` of label vectors `Fin N → Bool` with exactly `B` ones, and let `p : ℝ`.
Let `R = R(p)` be the set of grid points `(n, b) ∈ ℕ × ℕ` with `1 ≤ n < N` and
`HGT(b; N, B, n) ≤ p`, where `HGT` is the hypergeometric upper tail, and let `Π_R(n, b)`, for
`n : ℕ` and `b : ℤ`, be the number of monotone lattice paths from `(0, 0)` to `(n, b)`, with steps
`(1, 0)` and `(1, 1)`, that visit no point of `R`. Then
`P(mHG(λ) ≤ p) = 1 - Π_R(N, B) / C(N, B)`, and `Π_R(0, 0) = 1`; `Π_R(n, b) = 0` if `b < 0`,
`b > n` or `(n, b) ∈ R`; and otherwise `Π_R(n, b) = Π_R(n - 1, b) + Π_R(n - 1, b - 1)`. For
`N = 1` there is no cutoff and `mHG(λ) = ⊤`. Eden, Lipson, Yogev and Yakhini (2007), Materials
and Methods, Equation 4 and Figure 8, assume
`N ≥ 1` and `p ∈ [0, 1]`; the general statement for arbitrary `N : ℕ` (`B ≤ N`) and `p : ℝ` is
derived here. -/
theorem mHGScore_exact_pValue (hB : B ≤ N) {p : ℝ} :
    (Measure.uniformOfFinset (labelVectors N B)).real {v | mHGScore N B v ≤ p} =
        1 - (avoidingPathCount N B p N B : ℝ) / N.choose B ∧
      avoidingPathCount N B p 0 0 = 1 ∧
      (∀ (n : ℕ) (b : ℤ), b < 0 ∨ (n : ℤ) < b → avoidingPathCount N B p n b = 0) ∧
      (∀ n b : ℕ, (n, b) ∈ rejectingSet N B p → avoidingPathCount N B p n b = 0) ∧
      ∀ n b : ℕ, (n, b) ≠ (0, 0) → b ≤ n → (n, b) ∉ rejectingSet N B p →
        avoidingPathCount N B p n b =
          avoidingPathCount N B p (n - 1) b + avoidingPathCount N B p (n - 1) ((b : ℤ) - 1) := by
  refine ⟨measureReal_mHGScore_le hB p, avoidingPathCount_zero_zero N B p,
    fun _ _ h => avoidingPathCount_of_neg_or_lt h, fun _ _ h => avoidingPathCount_of_mem h, ?_⟩
  intro n b h0 hbn hR
  rcases n with _ | n
  · obtain rfl : b = 0 := by omega
    exact absurd rfl h0
  · exact avoidingPathCount_succ hR

end Domains.Biology.Omics.MinimumHypergeometric
