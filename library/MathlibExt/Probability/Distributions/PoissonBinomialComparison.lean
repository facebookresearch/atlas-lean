/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonBinomial
import Mathlib.Tactic

/-!
# Binomial comparison through the curvature of a test function

In a family of independent Bernoulli trials, vary only two success probabilities, preserving
independence. At fixed sum of their probabilities, the
change in the expectation of a test is the change in their product times the expected
second difference of the test on the remaining trials (Hoeffding, §2, (10) and (13), in
the April 1955 mimeograph of the 1956 paper). Successive transfers fix one
coordinate at the prescribed mean, without taking a limit of probability vectors.
-/

noncomputable section
open Finset MeasureTheory
namespace ProbabilityTheory.PoissonBinomialComparison
variable {ι : Type*} [DecidableEq ι]

private abbrev weight (p : ι → ℝ) (s t : Finset ι) :=
  (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)
private abbrev expect (p : ι → ℝ) (s : Finset ι) (f : ℕ → ℝ) (k : ℕ) :=
  ∑ t ∈ s.powerset, weight p s t * f (k + t.card)
private abbrev curv (f : ℕ → ℝ) (k : ℕ) := f (k + 2) - 2 * f (k + 1) + f k

private lemma insert_trial (p : ι → ℝ) {s : Finset ι} {x : ι} (hx : x ∉ s)
    (f : ℕ → ℝ) (k : ℕ) : expect p (insert x s) f k =
      (1 - p x) * expect p s f k + p x * expect p s f (k + 1) := by
  unfold expect; rw [sum_powerset_insert hx, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht ↦ ?_
  have hxt : x ∉ t := fun h ↦ hx (mem_powerset.1 ht h)
  simp only [weight, insert_sdiff_of_notMem _ hxt, insert_sdiff_insert, sdiff_insert_of_notMem hx,
    prod_insert hxt, prod_insert (fun h ↦ hx (mem_sdiff.1 h).1), card_insert_of_notMem hxt,
    show k + (#t + 1) = k + 1 + #t by omega]; ring

private lemma mass_one (p : ι → ℝ) (s : Finset ι) : ∑ t ∈ s.powerset, weight p s t = 1 := by
  simpa [weight] using (Finset.prod_add p (fun i ↦ 1 - p i) s).symm

private lemma on_set {s : Finset ι} {p q : ι → ℝ} (h : ∀ i ∈ s, q i = p i) (f : ℕ → ℝ) (k : ℕ) :
    expect q s f k = expect p s f k := by
  apply sum_congr rfl; intro t ht
  rw [weight, weight, prod_congr rfl (fun j hj ↦ h j (mem_powerset.1 ht hj)),
    prod_congr rfl (fun j hj ↦ congrArg (1 - ·) (h j (mem_sdiff.1 hj).1))]

private lemma pair_step [Fintype ι] {p q : ι → ℝ} {x y : ι} (hne : x ≠ y)
    (ho : ∀ j, j ≠ x → j ≠ y → q j = p j) (hs : q x + q y = p x + p y)
    (hd : 0 ≤ q x * q y - p x * p y) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {l u : ℝ} (f : ℕ → ℝ) (hf : ∀ k, k + 2 ≤ Fintype.card ι → curv f k ∈ Set.Icc l u) :
    let d := q x * q y - p x * p y
    l * d ≤ expect q univ f 0 - expect p univ f 0 ∧
      expect q univ f 0 - expect p univ f 0 ≤ u * d := by
  intro d
  let s := (univ.erase x).erase y
  have hx : x ∉ s := fun h ↦ notMem_erase x univ (mem_erase.1 h).2
  have hy : y ∉ s := by simp [s]
  have eq : insert x (insert y s) = univ := by
    simp [s, insert_erase (by simp [hne.symm] : y ∈ univ.erase x)]
  have card : s.card + 2 = Fintype.card ι := by
    have h := congrArg Finset.card eq; simpa [hy, hx, hne, Nat.add_assoc] using h
  have same (k : ℕ) := on_set (p := p) (q := q) (s := s)
    (fun j hj ↦ ho j (mem_erase.1 (mem_erase.1 hj).2).1 (mem_erase.1 hj).1) f k
  have changeE : expect q univ f 0 - expect p univ f 0 = d * expect p s (curv f) 0 := by
    have hx' : x ∉ insert y s := by simp [hx, hne]
    rw [← eq, insert_trial q hx', insert_trial p hx']
    simp only [insert_trial _ hy, same]
    have H : expect p s (curv f) 0 = expect p s f 2 - 2 * expect p s f 1 + expect p s f 0 := by
      unfold expect; rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro j _
      simp only [curv, zero_add, Nat.add_comm 2, Nat.add_comm 1]; ring
    rw [H]; dsimp only [d]; linear_combination (expect p s f 1 - expect p s f 0) * hs
  have H (t) (ht : t ∈ s.powerset) := hf t.card (by have := card_le_card (mem_powerset.1 ht); omega)
  have hw (t : Finset ι) : 0 ≤ weight p s t := mul_nonneg (prod_nonneg fun i _ ↦ (hp i).1)
    (prod_nonneg fun i _ ↦ sub_nonneg.2 (hp i).2)
  have bound : l ≤ expect p s (curv f) 0 ∧ expect p s (curv f) 0 ≤ u := by
    have hl := sum_le_sum (s := s.powerset) fun t ht ↦ mul_le_mul_of_nonneg_left (H t ht).1 (hw t)
    have hu := sum_le_sum (s := s.powerset) fun t ht ↦ mul_le_mul_of_nonneg_left (H t ht).2 (hw t)
    rw [← sum_mul, mass_one, one_mul] at hl; rw [← sum_mul, mass_one, one_mul] at hu
    simpa only [expect, zero_add] using And.intro hl hu
  rw [changeE, mul_comm d]; exact ⟨mul_le_mul_of_nonneg_right bound.1 hd,
    mul_le_mul_of_nonneg_right bound.2 hd⟩

variable [Fintype ι]
private abbrev spread (p : ι → ℝ) (v : ℝ) := ∑ i, (p i - v) ^ 2

omit [DecidableEq ι] in
private lemma total_diff {p q : ι → ℝ} {x y : ι} (hne : x ≠ y)
    (ho : ∀ i, i ≠ x → i ≠ y → q i = p i) (g : ℝ → ℝ) :
    (∑ i, g (q i)) - ∑ i, g (p i) = g (q x) + g (q y) - (g (p x) + g (p y)) := by
  classical
  rw [← sum_sub_distrib]
  rw [← sum_subset (s₁ := {x, y}) (s₂ := univ) (subset_univ _) (by
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [ho i hi.1 hi.2, sub_self])]
  rw [sum_pair hne]; ring

private lemma quantitative (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (v : ℝ) (hs : ∑ i, p i = (Fintype.card ι : ℝ) * v) (f : ℕ → ℝ) {l u : ℝ}
    (hf : ∀ k, k + 2 ≤ Fintype.card ι → curv f k ∈ Set.Icc l u) :
    let gap := expect (fun _ : ι ↦ v) univ f 0 - expect p univ f 0
    l * spread p v / 2 ≤ gap ∧ gap ≤ u * spread p v / 2 := by
  classical
  let bad (q : ι → ℝ) := univ.filter fun i ↦ q i ≠ v
  induction h : (bad p).card using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases he : p = fun _ ↦ v
    · subst p; simp [spread]
    have neq : ∃ i, p i ≠ v := by simpa only [funext_iff, not_forall] using he
    have eqsum : ∑ i, p i = ∑ _ : ι, v := by simpa using hs
    have hl : ∃ i, p i < v := by
      by_contra! hh; obtain ⟨j, hj⟩ := neq
      exact (sum_lt_sum (fun i _ ↦ hh i)
        ⟨j, mem_univ _, lt_of_le_of_ne (hh j) hj.symm⟩).ne eqsum.symm
    obtain ⟨x, hx⟩ := hl
    have hh : ∃ i, v < p i := by
      by_contra! h'; exact (sum_lt_sum (fun i _ ↦ h' i) ⟨x, mem_univ _, hx⟩).ne eqsum
    obtain ⟨y, hy⟩ := hh
    have hxy : x ≠ y := fun e ↦ by subst y; linarith
    let q := Function.update (Function.update p y (p x + p y - v)) x v
    have qx : q x = v := by simp [q]
    have qy : q y = p x + p y - v := by simp [q, hxy.symm]
    have qo (i) (h₁ : i ≠ x) (h₂ : i ≠ y) : q i = p i := by simp [q, h₁, h₂]
    have qsum : q x + q y = p x + p y := by rw [qx, qy]; ring
    have qrange (i) : q i ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hix : i = x
      · subst i; rw [qx]; exact ⟨(hp x).1.trans hx.le, hy.le.trans (hp y).2⟩
      by_cases hiy : i = y
      · subst i; rw [qy]; constructor <;> linarith [(hp x).1,(hp y).2]
      · rw [qo i hix hiy]; exact hp i
    have htotal := total_diff hxy qo id; simp only [id_eq] at htotal
    have hs' : ∑ i, q i = (Fintype.card ι : ℝ) * v := by linarith
    have sub : bad q ⊆ bad p := by
      intro i hi; obtain ⟨_, hn⟩ := mem_filter.1 hi; apply mem_filter.2; refine ⟨mem_univ _, ?_⟩
      by_cases hix : i = x
      · subst i; exact (hn qx).elim
      by_cases hiy : i = y
      · subst i; exact hy.ne'
      · rwa [qo i hix hiy] at hn
    have lt : (bad q).card < m := by
      rw [← h]; apply card_lt_card ((ssubset_iff_of_subset sub).2 ?_)
      exact ⟨x, mem_filter.2 ⟨mem_univ _, hx.ne⟩, by simp [bad, qx]⟩
    obtain ⟨hlq, huq⟩ := ih _ lt q qrange hs' rfl
    let d := q x * q y - p x * p y
    have hd : 0 ≤ d := by
      dsimp [d]; rw [qx, qy]
      nlinarith [mul_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 hy.le)]
    obtain ⟨hlp, hup⟩ := pair_step hxy qo qsum hd hp f hf
    have hspread : spread p v = spread q v + 2 * d := by
      have H := total_diff hxy qo (fun z ↦ (z - v) ^ 2)
      dsimp only [spread, d]; rw [qx, qy] at H ⊢; linarith
    dsimp only at hlp hup hlq huq ⊢; change l * d ≤ _ at hlp; change _ ≤ u * d at hup
    rw [hspread]; constructor <;> linarith

private lemma expect_pmf {n : ℕ} (p : Fin n → ℝ) (f : ℕ → ℝ) :
    expect p univ f 0 = ∑ k ∈ range (n + 1), poissonBinomialPMF p k * f k := by
  rw [expect, sum_powerset]; simp only [card_univ, Fintype.card_fin, zero_add]
  apply sum_congr rfl; intro k _; rw [poissonBinomialPMF, sum_mul]
  apply sum_congr rfl; intro t ht; rw [(mem_powersetCard.1 ht).2]

/-- **Curvature bounds for binomial homogenization.**
Let $S$ count successes in $n$ independent Bernoulli trials with probabilities $p_i$. Let
$B$ be binomial with $n$ trials and success probability $v$, where $\sum_i p_i=nv$.
If $l\le f(k+2)-2f(k+1)+f(k)\le u$ for every $k\ge0$ with $k+2\le n$, then
$lD/2\le\mathbb E f(B)-\mathbb E f(S)\le uD/2$, where $D=\sum_i(p_i-v)^2$.
The curvature bounds may have either sign. For $n=0$ or $1$ both the gap and $D$ are zero.

Sources:
- W. Hoeffding, *On the distribution of the number of successes in independent trials*
  (1956), [§2, (10), (13), pp. 4–5 of the 1955 mimeograph](https://www4.stat.ncsu.edu/~boos/library/mimeo.archive/ISMS_1955_128.pdf#page=5),
  for the expectation change under a sum-preserving two-coordinate transfer.
- W. Tang and F. Tang, *The Poisson binomial distribution – Old & New*,
  [§2, (2.1), p. 2](https://arxiv.org/pdf/1908.10024v1#page=2), for the variance deficit.
  The two-sided bound for arbitrary bounded second differences is derived here. -/
public theorem binomial_expectation_gap {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (v : unitInterval) (hs : ∑ i, p i = n * (v : ℝ)) (f : ℕ → ℝ) {l u : ℝ}
    (hf : ∀ k : ℕ, k + 2 ≤ n → f (k + 2) - 2 * f (k + 1) + f k ∈ Set.Icc l u) :
    let d := ∑ i, (p i - (v : ℝ)) ^ 2
    let gap := (∑ k ∈ range (n + 1), (binomial n v).real {k} * f k) -
      ∑ k ∈ range (n + 1), poissonBinomialPMF p k * f k
    l * d / 2 ≤ gap ∧ gap ≤ u * d / 2 := by
  intro d gap
  have hv k : poissonBinomialPMF (fun _ : Fin n ↦ (v : ℝ)) k = (binomial n v).real {k} := by
    rw [poissonBinomialPMF_const, binomial_real_singleton]
  simpa only [expect_pmf, hv, d, gap, spread] using quantitative p hp v (by simpa using hs) f
    (l := l) (u := u) (by simpa only [Fintype.card_fin] using hf)

-- Including 1 also covers zero or one trial, where the second-difference domain is empty.
private noncomputable def curvatures (f : ℕ → ℝ) (n : ℕ) : Finset ℝ :=
  insert 1 (((range (n + 1)).filter fun k ↦ k + 2 ≤ n).image (curv f))

private lemma curvatures_nonempty (f : ℕ → ℝ) (n : ℕ) : (curvatures f n).Nonempty :=
  ⟨1, mem_insert_self ..⟩

private lemma curv_mem (f : ℕ → ℝ) {k n : ℕ} (hk : k + 2 ≤ n) : curv f k ∈ curvatures f n :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hk⟩))

/-- **Hoeffding's binomial convex-order comparison.**
At fixed mean, the expectation of any discretely convex test of the number of independent
Bernoulli successes is at most its expectation for identically distributed trials. Only
the second differences at $0,\ldots,n-2$ need be nonnegative.

Sources:
- W. Hoeffding, *On the distribution of the number of successes in independent trials*
  (1956), [§3, Theorem 3, p. 8 of the 1955 mimeograph](https://www4.stat.ncsu.edu/~boos/library/mimeo.archive/ISMS_1955_128.pdf#page=9),
  for strictly positive second differences.
- W. Tang and F. Tang, *The Poisson binomial distribution – Old & New*,
  [§2, Theorem 2.1(2) and following paragraph, p. 2](https://arxiv.org/pdf/1908.10024v1#page=2),
  restate Hoeffding's comparison and describe the convex order. The statement here allows
  second differences to vanish. -/
public theorem convex_expectation_le_binomial {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (v : unitInterval) (hs : ∑ i, p i = n * (v : ℝ))
    (f : ℕ → ℝ) (hf : ∀ k : ℕ, k + 2 ≤ n → 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) :
    ∑ k ∈ range (n + 1), poissonBinomialPMF p k * f k ≤
      ∑ k ∈ range (n + 1), (binomial n v).real {k} * f k := by
  let C := curvatures f n
  have H := (binomial_expectation_gap p hp v hs f (l := 0) (u := C.max' (curvatures_nonempty f n))
    (fun k hk ↦ ⟨hf k hk, C.le_max' _ (curv_mem f hk)⟩)).1
  simpa only [zero_mul, zero_div, sub_nonneg] using H

/-- **Equality for strictly convex counts.**
For $n$ independent Bernoulli trials, suppose $f(k+2)-2f(k+1)+f(k)>0$ for every $k\ge0$
with $k+2\le n$. The test expectation equals that of a binomial law with the same number
of trials and mean exactly when every success probability equals the binomial parameter.
Endpoint probabilities $0$ and $1$ are allowed.

Sources:
- W. Hoeffding, *On the distribution of the number of successes in independent trials*
  (1956), [§3, Theorem 3, p. 8 of the 1955 mimeograph](https://www4.stat.ncsu.edu/~boos/library/mimeo.archive/ISMS_1955_128.pdf#page=9),
  for equality precisely at the equal probabilities.
- W. Tang and F. Tang, *The Poisson binomial distribution – Old & New*,
  [§2, Theorem 2.1(2), p. 2](https://arxiv.org/pdf/1908.10024v1#page=2), restate the criterion. -/
public theorem strictConvex_expectation_eq_binomial_iff {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (v : unitInterval) (hs : ∑ i, p i = n * (v : ℝ))
    (f : ℕ → ℝ) (hf : ∀ k : ℕ, k + 2 ≤ n → 0 < f (k + 2) - 2 * f (k + 1) + f k) :
    (∑ k ∈ range (n + 1), poissonBinomialPMF p k * f k) =
      (∑ k ∈ range (n + 1), (binomial n v).real {k} * f k) ↔ ∀ i, p i = v := by
  constructor
  · intro he
    let C := curvatures f n
    have hC := curvatures_nonempty f n
    let l := C.min' hC
    have hl : 0 < l := by
      change 0 < C.min' hC
      obtain h | h := mem_insert.1 (C.min'_mem hC)
      · rw [h]; norm_num
      · obtain ⟨k, hk, heq⟩ := mem_image.1 h
        rw [← heq]; exact hf k (mem_filter.1 hk).2
    have H := (binomial_expectation_gap p hp v hs f (l := l) (u := C.max' hC)
      (fun k hk ↦ ⟨C.min'_le _ (curv_mem f hk), C.le_max' _ (curv_mem f hk)⟩)).1
    rw [he, sub_self] at H
    have hz : (∑ i, (p i - (v : ℝ)) ^ 2) = 0 := by
      apply le_antisymm _ (sum_nonneg fun i _ ↦ sq_nonneg _)
      exact nonpos_of_mul_nonpos_right (by linarith : l * _ ≤ 0) hl
    exact fun i ↦ sub_eq_zero.mp ((sum_sq_eq_zero_iff _ _).mp hz i (mem_univ i))
  · intro he
    have hp' : p = fun _ ↦ (v : ℝ) := funext he
    rw [hp']; simp only [poissonBinomialPMF_const, binomial_real_singleton]

end ProbabilityTheory.PoissonBinomialComparison
