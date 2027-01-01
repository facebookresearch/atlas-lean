/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Moments.Variance
import MathlibExt.InformationTheory.PoissonBinomialKLTails
import MathlibExt.Probability.Distributions.PoissonBinomialEventCount
import Mathlib.Tactic

/-!
# Majority votes: (4ε(1 − ε))^r if independent, 0 ≤ ε ≤ 1/2; 1/(4ε²m) if pairwise, ε > 0, m ≥ 1

Take $2r$ independent votes, each right with probability at least $1 - \varepsilon$, where
$0 \le \varepsilon < 1/2$. How likely is it that the right answer does not get a strict majority? At
most $(4\varepsilon(1 - \varepsilon))^r$, which decreases geometrically in $r$ however small the
advantage $1/2 - \varepsilon$. For votes with a common law, each wrong with probability exactly
$\varepsilon$, each exact pattern with at least $r$ wrong votes has probability at most
$(\varepsilon(1 - \varepsilon))^r$, and there are at most $4^r$ such patterns; votes wrong with
smaller probabilities do no worse. If the votes are only pairwise independent, Chebyshev's
inequality still gives $1/(4\varepsilon^2 m)$ for $m \ge 1$ votes each right with probability at
least $1/2 + \varepsilon$, $\varepsilon > 0$.

**Setting.** $\Omega$ is a finite set and $G \subseteq \Omega$ the set of right answers, with
$|G| \ge (1 - \varepsilon)|\Omega|$. A vote is an element of $\Omega$, and $2r$ votes drawn
uniformly and independently form a tuple of $\Omega^{2r}$, so a probability is a fraction of tuples.
The binomial upper tail is
$P(\mathrm{Bin}(n, p) \ge k) = \sum_{i = k}^{n} \binom{n}{i} p^i (1 - p)^{n - i}$.

* `binomTail_two_mul_le`: for $0 \le \varepsilon \le 1/2$ and every $r$,
  $P(\mathrm{Bin}(2r, \varepsilon) \ge r) \le (4\varepsilon(1 - \varepsilon))^r$, from the
  relative-entropy bound of the binomial tail.
* `measureReal_le_ncard_le`: for $2r$ independent events, the errors of the votes, each of
  probability at most $\varepsilon$, at least $r$ of them occur with probability at most
  $(4\varepsilon(1 - \varepsilon))^r$.
* `card_filter_le_card_notMem_eq`: for $\Omega$ nonempty, the number of $n$-tuples with at least $k$
  entries outside $G$ is $|\Omega|^n P(\mathrm{Bin}(n, q) \ge k)$, with
  $q = |\Omega \setminus G| / |\Omega|$.
* `card_filter_card_mem_le_div_le`: for $0 \le \varepsilon \le 1/2$ and every $r$, the $2r$-tuples
  with at most $r$ entries in $G$ form at most a $(4\varepsilon(1 - \varepsilon))^r$ fraction of
  $\Omega^{2r}$.
* `measureReal_sum_le_half_le`: for $m \ge 1$ pairwise independent variables with values in $[0, 1]$
  and means at least $1/2 + \varepsilon$, $\varepsilon > 0$,
  $P(\sum_i X_i \le m/2) \le 1/(4\varepsilon^2 m)$.
* `measureReal_card_true_le_half_le`: the same for pairwise independent Boolean votes, each true
  with probability at least $1/2 + \varepsilon$: at most $m/2$ of them are true with probability at
  most $1/(4\varepsilon^2 m)$.

**Reading.** With votes right with probability at least $2/3$, the bound is $(8/9)^r$: $40$ votes
fail to give a strict right majority with probability at most $(8/9)^{20} < 1/10$; if they are only
pairwise independent, $1/(4 (1/6)^2 \cdot 40) = 9/40$ (tests).

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009.
* L. Trevisan, *CS276 Lecture 12: Goldreich–Levin*, lecture notes, UC Berkeley, 2009.
* O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge University Press,
  2008.
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.MajorityVoteAmplification

open Finset ProbabilityTheory

-- The binomial upper tail as a sum over the Boolean outcomes of `n` trials.
private lemma binomTail_eq_sum_bool (n k : ℕ) (ε : ℝ) :
    binomTail n k ε = ∑ w : Fin n → Bool,
      if (k : ℝ) ≤ ∑ i, (if w i then (1 : ℝ) else 0) then ∏ i, (if w i then ε else 1 - ε)
      else 0 := by
  have hw : ∀ w : Fin n → Bool, (if (k : ℝ) ≤ ∑ i, (if w i then (1 : ℝ) else 0) then
      ∏ i, (if w i then ε else 1 - ε) else 0) =
      (fun j => if k ≤ j then ε ^ j * (1 - ε) ^ (n - j) else 0) #{i | w i = true} := by
    intro w
    have hcnt : ∑ i, (if w i then (1 : ℝ) else 0) = #{i | w i = true} := by
      rw [Finset.sum_boole]
    have hprod : ∏ i, (if w i then ε else 1 - ε) = ε ^ #{i | w i = true} *
        (1 - ε) ^ (n - #{i | w i = true}) := by
      rw [Finset.prod_ite, prod_const, prod_const]
      congr 2
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => w i = true)
      simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this ⊢
      omega
    simp only [hcnt, hprod, Nat.cast_le]
  simp only [hw]
  rw [Finset.sum_nbij' (fun w => ({i | w i = true} : Finset (Fin n))) (fun A i => decide (i ∈ A))
    (by simp) (by simp) (fun w _ => by funext i; simp) (fun A _ => by ext i; simp)
    (fun w _ => rfl) (t := (univ : Finset (Finset (Fin n))))
    (g := fun A => (fun j => if k ≤ j then ε ^ j * (1 - ε) ^ (n - j) else 0) #A)]
  rw [← powerset_univ,
    sum_powerset_apply_card (f := fun j => if k ≤ j then ε ^ j * (1 - ε) ^ (n - j) else 0),
    binomTail, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun j _ => by ring
  ext j
  simp only [mem_filter, mem_range, mem_Icc]
  omega

/-- **For 0 ≤ ε ≤ 1/2 and every r, at least r of 2r independent trials of probability ε succeed with
probability at most (4ε(1 − ε))^r.** In terms of the binomial upper tail,
$P(\mathrm{Bin}(2r, \varepsilon) \ge r) \le (4\varepsilon(1 - \varepsilon))^r$. For
$0 < \varepsilon < 1/2$ and $r \ge 1$ this is the relative-entropy bound of the upper tail at the
fraction $1/2$: $\exp(-2r\,d(1/2 \Vert \varepsilon)) = (4\varepsilon(1 - \varepsilon))^r$, with the
binary relative entropy $d(1/2 \Vert \varepsilon) = -\log(4\varepsilon(1 - \varepsilon))/2$. At
$\varepsilon = 0$ and $r \ge 1$ both sides are $0$, at $\varepsilon = 1/2$ the bound is $1$, and for
$r = 0$ both sides are $1$.

Source: in substance, E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997; S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009. -/
theorem binomTail_two_mul_le (r : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    binomTail (2 * r) r ε ≤ (4 * ε * (1 - ε)) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [binomTail_zero]
  rcases hε0.eq_or_lt with rfl | hε0'
  · rw [binomTail_zero_right hr]
    simp [zero_pow hr.ne']
  rcases hε.eq_or_lt with rfl | hε'
  · -- at `ε = 1/2` the bound is `1`
    have hanti : Antitone fun k => binomTail (2 * r) k (1 / 2) :=
      antitone_nat_of_succ_le fun k => binomTail_succ_le _ k (by norm_num) (by norm_num)
    calc binomTail (2 * r) r (1 / 2) ≤ binomTail (2 * r) 0 (1 / 2) := hanti (Nat.zero_le r)
      _ = (4 * (1 / 2) * (1 - 1 / 2)) ^ r := by rw [binomTail_zero]; norm_num
  -- the relative-entropy bound with `n = 2r`, the threshold `1/2` and every bias `ε`
  have hn : 0 < 2 * r := by omega
  have hkl := (InformationTheory.poisson_binomial_kl_tails hn (fun _ => ε)
    (fun _ => ⟨hε0, by linarith⟩) (p := ε) (u := 1 / 2) ⟨hε0', by linarith⟩
    ⟨by norm_num, by norm_num⟩
    (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)).1 hε'
  have hthr : ((2 * r : ℕ) : ℝ) * (1 / 2) = r := by push_cast; ring
  simp only [hthr] at hkl
  rw [binomTail_eq_sum_bool]
  refine hkl.trans (le_of_eq ?_)
  have h1 : 0 < 1 - ε := by linarith
  have hx : 0 < 4 * ε * (1 - ε) := by positivity
  rw [← Real.exp_log hx, ← Real.exp_nat_mul]
  congr 1
  rw [Real.log_mul (by positivity) h1.ne', Real.log_mul (by norm_num) hε0'.ne',
    Real.log_div (by norm_num) hε0'.ne', Real.log_div (by norm_num) h1.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    one_div, Real.log_inv]
  push_cast
  ring

/-- **For 2r independent events, each of probability at most ε with 0 ≤ ε ≤ 1/2, at least r of them
occur with probability at most (4ε(1 − ε))^r.** Let $E_1, \dots, E_{2r}$ be measurable and mutually
independent, $E_i$ the event that the vote $i$ is wrong, with $P(E_i) \le \varepsilon$; the error
probabilities may differ. The votes fail to have a strict right majority, at least $r$ of them being
wrong, with probability at most $(4\varepsilon(1 - \varepsilon))^r$: the number of wrong votes has a
Poisson-binomial law, whose upper tail increases with each error probability, and with the common
error probability $\varepsilon$ it is the binomial tail.

Source: in substance, E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997; S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009. -/
theorem measureReal_le_ncard_le {Ω' : Type*} {mΩ : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω'} {r : ℕ} {E : Fin (2 * r) → Set Ω'}
    (hE : ∀ i, MeasurableSet (E i)) (hind : iIndepSet E P) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hp : ∀ i, P.real (E i) ≤ ε) :
    P.real {ω | r ≤ {i | ω ∈ E i}.ncard} ≤ (4 * ε * (1 - ε)) ^ r := by
  have := hind.isProbabilityMeasure
  rw [iIndepSet.measureReal_le_ncard_eq_poissonBinomialTail hE hind (fun i => rfl) r]
  calc poissonBinomialTail (fun i => P.real (E i)) r
      ≤ poissonBinomialTail (fun _ : Fin (2 * r) => ε) r :=
        poissonBinomialTail_mono (fun i => ⟨MeasureTheory.measureReal_nonneg,
          MeasureTheory.measureReal_le_one⟩) (fun _ => ⟨hε0, by linarith⟩) hp r
    _ = binomTail (2 * r) r ε := poissonBinomialTail_const _ _ _
    _ ≤ _ := binomTail_two_mul_le r hε0 hε

/-! ### Counting tuples -/

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

-- The tuples whose positions outside `G` are exactly those of `T`.
private lemma card_filter_eq (G : Finset Ω) {n : ℕ} (T : Finset (Fin n)) :
    #{x : Fin n → Ω | ({j | x j ∉ G} : Finset (Fin n)) = T} = #Gᶜ ^ #T * #G ^ (n - #T) := by
  have hset : ({x : Fin n → Ω | ({j | x j ∉ G} : Finset (Fin n)) = T} : Finset (Fin n → Ω)) =
      Fintype.piFinset fun j => if j ∈ T then Gᶜ else G := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ T
      · simp only [hj, ↓reduceIte, mem_compl]
        rw [← h] at hj
        simpa using hj
      · simp only [hj, ↓reduceIte]
        rw [← h] at hj
        simpa using hj
    · intro h
      ext j
      have := h j
      by_cases hj : j ∈ T
      · simp only [hj, ↓reduceIte, mem_compl] at this
        simp [this, hj]
      · simp only [hj, ↓reduceIte] at this
        simp [this, hj]
  rw [hset, Fintype.card_piFinset]
  simp only [apply_ite card]
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
    filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ T), card_univ,
    Fintype.card_fin]

/-- **For a nonempty finite set Ω and G ⊆ Ω, the n-tuples with at least k entries outside G number
|Ω|^n P(Bin(n, q) ≥ k), with q = |Ω ∖ G|/|Ω|.** A tuple whose entries outside $G$ are at a given set
of $i$ positions is a choice of $|\Omega \setminus G|^i |G|^{n - i}$ entries, and there are
$\binom{n}{i}$ such sets.

Source: derived here. -/
theorem card_filter_le_card_notMem_eq [Nonempty Ω] (G : Finset Ω) (n k : ℕ) :
    (#{x : Fin n → Ω | k ≤ #{j | x j ∉ G}} : ℝ) =
      (Fintype.card Ω : ℝ) ^ n * binomTail n k (#Gᶜ / Fintype.card Ω) := by
  have hcard : #Gᶜ + #G = Fintype.card Ω := by
    rw [card_compl, Nat.sub_add_cancel (card_le_univ G)]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  -- split the tuples by their set of positions outside `G`
  have h1 : #{x : Fin n → Ω | k ≤ #{j | x j ∉ G}} =
      ∑ T ∈ (univ : Finset (Fin n)).powerset with k ≤ #T,
        #{x : Fin n → Ω | ({j | x j ∉ G} : Finset (Fin n)) = T} := by
    rw [card_eq_sum_card_fiberwise (f := fun x : Fin n → Ω => ({j | x j ∉ G} : Finset (Fin n)))
      (t := (univ : Finset (Fin n)).powerset.filter fun T => k ≤ #T) ?_]
    · refine sum_congr rfl fun T hT => ?_
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        exact (mem_filter.1 hT).2
    · intro x hx
      rw [mem_coe] at hx ⊢
      simpa using hx
  rw [h1, Nat.cast_sum]
  simp only [card_filter_eq, Nat.cast_mul, Nat.cast_pow]
  rw [sum_filter]
  have h2 := sum_powerset_apply_card (x := (univ : Finset (Fin n)))
    (f := fun m => if k ≤ m then (#Gᶜ : ℝ) ^ m * (#G : ℝ) ^ (n - m) else 0)
  simp only [card_univ, Fintype.card_fin] at h2
  rw [h2, binomTail, mul_sum]
  rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun m => k ≤ m)]
  have h3 : ∑ x ∈ range (n + 1) with ¬k ≤ x,
      n.choose x • (if k ≤ x then (#Gᶜ : ℝ) ^ x * (#G : ℝ) ^ (n - x) else 0) = 0 :=
    sum_eq_zero fun m hm => by simp [(mem_filter.1 hm).2]
  have h4 : (range (n + 1)).filter (fun m => k ≤ m) = Icc k n := by
    ext m
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [h3, add_zero, h4]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := (mem_Icc.1 hm).2
  simp only [show k ≤ m from (mem_Icc.1 hm).1, ↓reduceIte, nsmul_eq_mul]
  have hg : 1 - (#Gᶜ : ℝ) / Fintype.card Ω = #G / Fintype.card Ω := by
    have hne : ((#Gᶜ : ℕ) : ℝ) + (#G : ℝ) ≠ 0 := by
      rw [← Nat.cast_add, hcard]
      exact hc.ne'
    rw [← hcard]
    push_cast
    field_simp
    ring
  rw [hg, div_pow, div_pow]
  have hsplit : (Fintype.card Ω : ℝ) ^ n = (Fintype.card Ω : ℝ) ^ m *
      (Fintype.card Ω : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [hsplit]
  field_simp

/-! ### Majority votes -/

/-- **For a finite set Ω, G ⊆ Ω with |G| ≥ (1 − ε)|Ω|, 0 ≤ ε ≤ 1/2 and every r, the 2r-tuples with
at most r entries in G form at most a (4ε(1 − ε))^r fraction.** Equivalently, $2r$ votes drawn
uniformly and independently from $\Omega$, each right when it falls in $G$, fail to have a strict
right majority with probability at most $(4\varepsilon(1 - \varepsilon))^r$: the fraction is
$P(\mathrm{Bin}(2r, q) \ge r)$ with $q = |\Omega \setminus G|/|\Omega| \le \varepsilon$, and the
tail increases in $q$. For an empty $\Omega$ and $r \ge 1$ the fraction is $0$.

Source: in substance, E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997; S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009. -/
theorem card_filter_card_mem_le_div_le (G : Finset Ω) {ε : ℝ}
    (hG : (1 - ε) * Fintype.card Ω ≤ #G) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (#{x : Fin (2 * r) → Ω | #{j | x j ∈ G} ≤ r} : ℝ) / (Fintype.card Ω : ℝ) ^ (2 * r) ≤
      (4 * ε * (1 - ε)) ^ r := by
  have hR : 0 ≤ (4 * ε * (1 - ε)) ^ r := pow_nonneg (by nlinarith) _
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_pow (by omega), div_zero]
      exact hR
  have hset : ({x : Fin (2 * r) → Ω | #{j | x j ∈ G} ≤ r} : Finset (Fin (2 * r) → Ω)) =
      ({x : Fin (2 * r) → Ω | r ≤ #{j | x j ∉ G}} : Finset (Fin (2 * r) → Ω)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
      (fun j => x j ∈ G)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [hset, card_filter_le_card_notMem_eq G (2 * r) r, mul_div_cancel_left₀ _ (pow_pos hc _).ne']
  have hq0 : 0 ≤ (#Gᶜ : ℝ) / Fintype.card Ω := by positivity
  have hqε : (#Gᶜ : ℝ) / Fintype.card Ω ≤ ε := by
    rw [div_le_iff₀ hc]
    have : (#Gᶜ : ℝ) = Fintype.card Ω - #G := by
      rw [card_compl, Nat.cast_sub (card_le_univ G)]
    rw [this]
    nlinarith
  refine (monotoneOn_binomTail (2 * r) r ⟨hq0, by linarith⟩ ⟨hε0, by linarith⟩ hqε).trans ?_
  exact binomTail_two_mul_le r hε0 hε

/-! ### Pairwise independent votes -/

/-- **For m ≥ 1 pairwise independent variables with values in [0, 1] and means at least 1/2 + ε, ε >
0, the sum is at most m/2 with probability at most 1/(4ε²m).** Let $X_1, \dots, X_m$ be measurable
real random variables on a probability space, pairwise independent, with values in $[0, 1]$ almost
surely and $\mathbb{E} X_i \ge 1/2 + \varepsilon$. Each has variance at most $1/4$, so by pairwise
independence the sum has variance at most $m/4$; its mean is at least $m/2 + \varepsilon m$, and
Chebyshev's inequality gives
$P(\sum_i X_i \le m/2) \le (m/4)/(\varepsilon m)^2 = 1/(4\varepsilon^2 m)$.

Source: in substance, L. Trevisan, *CS276 Lecture 12: Goldreich–Levin*, lecture notes, UC Berkeley,
2009; O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge University
Press, 2008. -/
theorem measureReal_sum_le_half_le {Ω' : Type*} {mΩ : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m)
    {X : Fin m → Ω' → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    (hmean : ∀ i, 1 / 2 + ε ≤ ∫ ω, X i ω ∂P) :
    P.real {ω | ∑ i, X i ω ≤ m / 2} ≤ 1 / (4 * ε ^ 2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : ∀ i, MeasureTheory.MemLp (X i) 2 P := fun i =>
    MeasureTheory.MemLp.of_bound (hX i).aestronglyMeasurable 1 (by
      filter_upwards [h01 i] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2)
  set S : Ω' → ℝ := ∑ i, X i with hS
  have hSapp : ∀ ω, S ω = ∑ i, X i ω := fun ω => by simp [hS]
  have hLS : MeasureTheory.MemLp S 2 P := MeasureTheory.memLp_finsetSum' _ fun i _ => hL i
  -- the variance of the sum is at most `m / 4`
  have hvar : variance S P ≤ m / 4 := by
    rw [hS, IndepFun.variance_sum (fun i _ => hL i) fun i _ j _ hij => hind hij]
    calc ∑ i, variance (X i) P ≤ ∑ _i : Fin m, ((1 - 0) / 2 : ℝ) ^ 2 :=
          sum_le_sum fun i _ => variance_le_sq_of_bounded (h01 i) (hX i).aemeasurable
      _ = m / 4 := by simp; ring
  -- the mean of the sum is at least `m / 2 + ε m`
  have hES : (m : ℝ) / 2 + ε * m ≤ ∫ ω, S ω ∂P := by
    simp only [hSapp]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    calc (m : ℝ) / 2 + ε * m = ∑ _i : Fin m, (1 / 2 + ε) := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => by simpa using hmean i
  have hsub : {ω | ∑ i, X i ω ≤ m / 2} ⊆ {ω | ε * m ≤ |S ω - ∫ ω, S ω ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hSapp, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have hc : 0 < ε * m := mul_pos hε hm'
  have h := meas_ge_le_variance_div_sq hLS hc
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h'
  calc P.real {ω | ∑ i, X i ω ≤ m / 2} ≤ P.real {ω | ε * m ≤ |S ω - ∫ ω, S ω ∂P|} :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ variance S P / (ε * m) ^ 2 := h'
    _ ≤ (m / 4) / (ε * m) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 1 / (4 * ε ^ 2 * m) := by field_simp

/-- **For m ≥ 1 pairwise independent Boolean votes, each true with probability at least 1/2 + ε, ε >
0, at most m/2 of them are true with probability at most 1/(4ε²m).** The votes fail to have a strict
true majority, ties counting as failures, with probability at most $1/(4\varepsilon^2 m)$: the
previous statement for the indicators of the votes.

Source: in substance, L. Trevisan, *CS276 Lecture 12: Goldreich–Levin*, lecture notes, UC Berkeley,
2009; O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge University
Press, 2008. -/
theorem measureReal_card_true_le_half_le {Ω' : Type*} {mΩ : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m)
    {V : Fin m → Ω' → Bool} (hV : ∀ i, Measurable (V i))
    (hind : Pairwise fun i j => IndepFun (V i) (V j) P) {ε : ℝ} (hε : 0 < ε)
    (hgood : ∀ i, 1 / 2 + ε ≤ P.real {ω | V i ω = true}) :
    P.real {ω | (#{i | V i ω = true} : ℝ) ≤ m / 2} ≤ 1 / (4 * ε ^ 2 * m) := by
  set X : Fin m → Ω' → ℝ := fun i ω => if V i ω = true then 1 else 0 with hX
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (measurable_of_countable fun b : Bool => if b = true then (1 : ℝ) else 0).comp (hV i)
  have hXind : Pairwise fun i j => IndepFun (X i) (X j) P := fun i j hij =>
    (hind hij).comp (φ := fun b : Bool => if b = true then (1 : ℝ) else 0)
      (ψ := fun b : Bool => if b = true then (1 : ℝ) else 0) (measurable_of_countable _)
      (measurable_of_countable _)
  have h01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by
      simp only [hX]
      split_ifs <;> norm_num
  have hmean : ∀ i, 1 / 2 + ε ≤ ∫ ω, X i ω ∂P := by
    intro i
    have hset : MeasurableSet {ω | V i ω = true} := hV i (measurableSet_singleton true)
    have : X i = {ω | V i ω = true}.indicator 1 := by
      ext ω
      simp only [hX, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [this, MeasureTheory.integral_indicator_one hset]
    exact hgood i
  have h := measureReal_sum_le_half_le hm hXm hXind h01 hε hmean
  have hcount : ∀ ω, ∑ i, X i ω = (#{i | V i ω = true} : ℝ) := fun ω => by
    simp only [hX]
    rw [← sum_boole]
  simpa only [hcount] using h

end MathlibExt.Probability.Concentration.MajorityVoteAmplification
