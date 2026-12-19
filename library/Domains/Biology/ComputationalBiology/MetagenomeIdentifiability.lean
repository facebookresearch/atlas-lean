/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.ShotgunReads
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Read-length thresholds for the identifiability of metagenomic samples

A metagenomic sample is a collection $X = (X^1, \dots, X^M)$ of $M$ genomes of length $N$ over a
finite alphabet `A`, genome $m$ having independent letters with law $p^m$ and the genomes being
independent of each other (`sampleLaw`). Shotgun sequencing returns the multiset of all length-$L$
reads, and the sample is identifiable when no other collection, up to relabelling, has the same
reads (`MetaMathlibExt.ShotgunReads.IsIdentifiable`). The collision exponents of the letter laws
govern how likely long repeats are: the Rényi entropy of order two
$H_2(p) = -\log \sum_a p(a)^2$ (`renyiTwo`) and the cross exponent
$F(p, p') = -\log \sum_a p(a) p'(a)$ (`collisionExponent`).

## Main definitions

* `sampleLaw N p`: the law of a sample of genomes of length $N$ with letter laws `p`.
* `renyiTwo p`: the Rényi entropy of order two.
* `collisionExponent p q`: the cross collision exponent $F(p, q)$.

## Main results

* `measureReal_sampleLaw_singleton`: the probability of one sample is the product of its letter
  probabilities.
* `half_add_renyiTwo_le_collisionExponent`: for laws whose supports meet,
  $F(p, p') \ge \tfrac12 H_2(p) + \tfrac12 H_2(p')$ (Lemma 3.2).
* `measureReal_read_eq_read`: two reads of length $\ell$ in different genomes, or at disjoint
  windows of one genome, agree with probability $(\sum_a p(a) p'(a))^\ell$ (equation (3.1)).
* `tendsto_measureReal_isIdentifiable_one` (Theorem 1): if $L_n \le N_n$, $N_n \to \infty$,
  $H_2(p^m_n) \ge H_* > 0$ for all $n$ and $m$, and, for some $\epsilon > 0$,
  $L_n \ge \frac{2(1+\epsilon)}{H_*}\log(M_n N_n)$ for all large $n$, then the sample is
  identifiable with probability tending to one.
* `tendsto_measureReal_isIdentifiable_zero` (Theorem 2): if $M_n \ge 2$, $N_n \to \infty$,
  $\log(M_n)/N_n \to 0$, $F_* \le F(p^m_n, p^{m'}_n) \le F^*$ for all $n, m, m'$ with
  $F_*, F^* \in (0, \infty)$, $L_n \le \delta N_n$ for all large $n$ with some
  $\delta \in (0, 1)$, and, with $C = \min\{1/F^*, 1/(2F^* - F_*)\}$ and some $\epsilon > 0$,
  $L_n \le C(1-\epsilon)\log(M_n N_n)$ for all large $n$, then the sample is identifiable with
  probability tending to zero.

## References

* Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
  arXiv:2201.05029 (2022), Sections 2 to 5.
-/

namespace Domains.Biology.ComputationalBiology.MetagenomeIdentifiability

open MeasureTheory Filter Topology MetaMathlibExt.ShotgunReads
open MetaMathlibExt.Words (factorAt)

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

@[expose] public section

/-- **Law of a metagenomic sample.** For letter laws `p : Fin M → PMF A` on a finite alphabet
`A` and a genome length $N$, `sampleLaw N p` is the law of a collection
`X : Fin M → Fin N → A` of $M$ genomes in which every letter $x^m_i$ has law $p^m$ and all the
letters are independent: the product measure $\bigotimes_m \bigotimes_{i < N} p^m$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 (each genome $X^m$ has IID symbols with law $p^m$, and the
genomes are generated independently of each other). -/
noncomputable def sampleLaw {M : ℕ} (N : ℕ) (p : Fin M → PMF A) :
    Measure (Fin M → Fin N → A) :=
  Measure.pi fun m => Measure.pi fun _ : Fin N => (p m).toMeasure

/-- **Rényi entropy of order two.** For a law `p` on a finite alphabet `A`,
$H_2(p) = -\log \sum_{a \in A} p(a)^2$, with the probabilities read in `ℝ`.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.2, equation (2.2). -/
noncomputable def renyiTwo (p : PMF A) : ℝ :=
  -Real.log (∑ a, (p a).toReal ^ 2)

/-- **Cross collision exponent of two letter laws.** For laws `p q` on a finite alphabet `A`,
$F(p, q) = -\log \sum_{a \in A} p(a) q(a)$, with the probabilities read in `ℝ`. When the supports
of `p` and `q` are disjoint the sum is `0`, and Lean's convention `Real.log 0 = 0` gives the value
`0`.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.3 (the cross-entropy $F(p, p')$). -/
noncomputable def collisionExponent (p q : PMF A) : ℝ :=
  -Real.log (∑ a, (p a).toReal * (q a).toReal)

end

/-! ### The product law as a finite sum -/

private instance isProbabilityMeasure_sampleLaw {M N : ℕ} (p : Fin M → PMF A) :
    IsProbabilityMeasure (sampleLaw N p) := by
  unfold sampleLaw
  infer_instance

private lemma sum_toReal_pmf (p : PMF A) : ∑ a, (p a).toReal = 1 := by
  have h : ∑ a, p a = 1 := by
    have := PMF.toMeasure_apply_fintype p Set.univ
    simpa using this.symm
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h, ENNReal.toReal_one]

public section

omit [Fintype A] in
/-- **Probability of one metagenomic sample.** Under `sampleLaw N p`, a single collection
`X : Fin M → Fin N → A` has probability $\prod_m \prod_{i < N} p^m(x^m_i)$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 2.1 (IID genomes, independent of each other). -/
theorem measureReal_sampleLaw_singleton {M N : ℕ} (p : Fin M → PMF A)
    (X : Fin M → Fin N → A) :
    (sampleLaw N p).real {X} = ∏ m, ∏ i, (p m (X m i)).toReal := by
  rw [measureReal_def, sampleLaw, ← Set.univ_pi_singleton X, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← Set.univ_pi_singleton (X m), Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end

private lemma measureReal_eq_sum {M N : ℕ} (p : Fin M → PMF A) (S : Set (Fin M → Fin N → A))
    [DecidablePred (· ∈ S)] :
    (sampleLaw N p).real S = ∑ X, if X ∈ S then ∏ m, ∏ i, (p m (X m i)).toReal else 0 := by
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext X; simp
  conv_lhs => rw [hS]
  rw [← sum_measureReal_singleton, Finset.sum_filter]
  exact Finset.sum_congr rfl fun X _ => by rw [measureReal_sampleLaw_singleton]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma sum_prod_prod {M N : ℕ} (f : Fin M → Fin N → A → ℝ) :
    ∑ X : Fin M → Fin N → A, ∏ m, ∏ i, f m i (X m i) = ∏ m, ∏ i, ∑ a, f m i a := by
  simp_rw [Fintype.prod_sum]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma ite_eq_one_zero_eq_sum (x y : A) [DecidableEq A] :
    (if x = y then (1 : ℝ) else 0) =
      ∑ a, (if x = a then (1 : ℝ) else 0) * (if y = a then 1 else 0) := by
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Coincidence probability for a matching of coordinates: the pairs `(u t, v t)` use distinct
coordinates, so the events `X (u t) = X (v t)` are independent. -/
private lemma measureReal_matching {M N : ℕ} (p : Fin M → PMF A) {T : Type*} [Fintype T]
    (u v : T → Fin M × Fin N) (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ s t, u s ≠ v t) :
    (sampleLaw N p).real {X | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} =
      ∏ t, ∑ a, (p (u t).1 a).toReal * (p (v t).1 a).toReal := by
  classical
  set q : Fin M → A → ℝ := fun m a => (p m a).toReal with hq
  -- the indicator of one coordinate pinned to a letter
  let ind : Fin M × Fin N → T → A → A → ℝ := fun k t c a =>
    (if u t = k then (if a = c then 1 else 0) else 1) * (if v t = k then (if a = c then 1 else 0)
      else 1)
  let r : (T → A) → Fin M × Fin N → A → ℝ := fun c k a => ∏ t, ind k t (c t) a
  rw [measureReal_eq_sum]
  -- step 1: the indicator of the event is a sum over shared letters `c`
  have h1 : ∀ X : Fin M → Fin N → A,
      (if X ∈ {X : Fin M → Fin N → A | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} then
        ∏ m, ∏ i, q m (X m i) else 0) =
      ∑ c : T → A, ∏ m, ∏ i, (q m (X m i) * r c (m, i) (X m i)) := by
    intro X
    have hprod : ∀ c : T → A, ∏ t, ((if X (u t).1 (u t).2 = c t then (1 : ℝ) else 0) *
        (if X (v t).1 (v t).2 = c t then 1 else 0)) = ∏ m, ∏ i, r c (m, i) (X m i) := by
      intro c
      rw [← Fintype.prod_prod_type (f := fun k => r c k (X k.1 k.2))]
      simp only [r, ind]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
      simp
    have hsplit : (if X ∈ {X : Fin M → Fin N → A | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2}
        then (1 : ℝ) else 0) =
        ∏ t, (if X (u t).1 (u t).2 = X (v t).1 (v t).2 then (1 : ℝ) else 0) := by
      rw [Finset.prod_boole]
      simp
    calc (if X ∈ {X : Fin M → Fin N → A | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} then
          ∏ m, ∏ i, q m (X m i) else 0)
        = (∏ m, ∏ i, q m (X m i)) *
            (if X ∈ {X : Fin M → Fin N → A | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2}
              then (1 : ℝ) else 0) := by split_ifs <;> simp
      _ = (∏ m, ∏ i, q m (X m i)) * ∏ t, ∑ a, (if X (u t).1 (u t).2 = a then (1 : ℝ) else 0) *
            (if X (v t).1 (v t).2 = a then 1 else 0) := by
          rw [hsplit]
          congr 1
          exact Finset.prod_congr rfl fun t _ => ite_eq_one_zero_eq_sum _ _
      _ = ∑ c : T → A, (∏ m, ∏ i, q m (X m i)) * ∏ t,
            ((if X (u t).1 (u t).2 = c t then (1 : ℝ) else 0) *
              (if X (v t).1 (v t).2 = c t then 1 else 0)) := by
          rw [Fintype.prod_sum, Finset.mul_sum]
      _ = ∑ c : T → A, ∏ m, ∏ i, (q m (X m i) * r c (m, i) (X m i)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hprod c]
          simp_rw [Finset.prod_mul_distrib]
  -- step 2: for a fixed `c`, each coordinate sums separately
  have h2 : ∀ (c : T → A) (k : Fin M × Fin N), ∑ a, q k.1 a * r c k a =
      ∏ t, ((if u t = k then q k.1 (c t) else 1) * (if v t = k then q k.1 (c t) else 1)) := by
    intro c k
    by_cases hku : ∃ t₀, u t₀ = k
    · obtain ⟨t₀, rfl⟩ := hku
      have hr : ∀ a, r c (u t₀) a = if a = c t₀ then 1 else 0 := by
        intro a
        simp only [r, ind]
        rw [Finset.prod_eq_single t₀]
        · simp [huv t₀ t₀ |>.symm]
        · intro t _ ht
          simp [hu.ne ht, (huv t₀ t).symm]
        · simp
      simp_rw [hr]
      rw [Finset.prod_eq_single t₀]
      · simp [(huv t₀ t₀).symm]
      · intro t _ ht
        simp [hu.ne ht, (huv t₀ t).symm]
      · simp
    · push Not at hku
      by_cases hkv : ∃ t₀, v t₀ = k
      · obtain ⟨t₀, rfl⟩ := hkv
        have hr : ∀ a, r c (v t₀) a = if a = c t₀ then 1 else 0 := by
          intro a
          simp only [r, ind]
          rw [Finset.prod_eq_single t₀]
          · simp [huv t₀ t₀]
          · intro t _ ht
            simp [hv.ne ht, huv t t₀]
          · simp
        simp_rw [hr]
        rw [Finset.prod_eq_single t₀]
        · simp [huv t₀ t₀]
        · intro t _ ht
          simp [hv.ne ht, huv t t₀]
        · simp
      · push Not at hkv
        have hr : ∀ a, r c k a = 1 := by
          intro a
          simp [r, ind, hku, hkv]
        simp only [hr, mul_one, hku, hkv, ite_false, Finset.prod_const_one]
        exact sum_toReal_pmf (p k.1)
  -- step 3: assemble
  rw [Finset.sum_congr rfl fun X _ => h1 X, Finset.sum_comm]
  have h3 : ∀ c : T → A, ∑ X : Fin M → Fin N → A, ∏ m, ∏ i, (q m (X m i) * r c (m, i) (X m i)) =
      ∏ t, (q (u t).1 (c t) * q (v t).1 (c t)) := by
    intro c
    rw [sum_prod_prod (fun m i a => q m a * r c (m, i) a)]
    rw [← Fintype.prod_prod_type (f := fun k => ∑ a, q k.1 a * r c k a)]
    simp_rw [h2]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
    simp
  simp_rw [h3]
  exact (Fintype.prod_sum (fun t a => q (u t).1 a * q (v t).1 a)).symm

/-! ### Collision sums -/

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma coll_nonneg (p q : PMF A) : 0 ≤ ∑ a, (p a).toReal * (q a).toReal :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma coll_self_pos (p : PMF A) : 0 < ∑ a, (p a).toReal ^ 2 := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hpos : 0 < (p a).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p a).1 ha) (p.apply_ne_top a)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, by positivity⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma coll_self_eq (p : PMF A) :
    ∑ a, (p a).toReal * (p a).toReal = Real.exp (-renyiTwo p) := by
  rw [renyiTwo, neg_neg, Real.exp_log (coll_self_pos p)]
  simp [sq]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma coll_sq_le (p q : PMF A) :
    (∑ a, (p a).toReal * (q a).toReal) ^ 2 ≤
      (∑ a, (p a).toReal ^ 2) * ∑ a, (q a).toReal ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma coll_le_exp {p q : PMF A} {H : ℝ} (hp : H ≤ renyiTwo p) (hq : H ≤ renyiTwo q) :
    ∑ a, (p a).toReal * (q a).toReal ≤ Real.exp (-H) := by
  have hp' : ∑ a, (p a).toReal ^ 2 ≤ Real.exp (-H) := by
    have := coll_self_eq p
    simp only [← sq] at this
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  have hq' : ∑ a, (q a).toReal ^ 2 ≤ Real.exp (-H) := by
    have := coll_self_eq q
    simp only [← sq] at this
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  have h := coll_sq_le p q
  have hx := coll_nonneg p q
  have he := Real.exp_pos (-H)
  have hp0 : 0 ≤ ∑ a, (p a).toReal ^ 2 := (coll_self_pos p).le
  have hsq : (∑ a, (p a).toReal * (q a).toReal) ^ 2 ≤ Real.exp (-H) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ Real.exp (-H) * Real.exp (-H) := mul_le_mul hp' hq' (coll_self_pos q).le he.le
      _ = _ := by ring
  nlinarith

public section

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Collision exponents dominate the mean Rényi entropy.** For laws `p q` on a finite alphabet
whose supports meet, $\sum_a p(a) q(a) > 0$, the cross collision exponent satisfies
$F(p, q) \ge \tfrac12 H_2(p) + \tfrac12 H_2(q)$, by the Cauchy–Schwarz inequality
$\sum_a p(a) q(a) \le (\sum_a p(a)^2)^{1/2} (\sum_a q(a)^2)^{1/2}$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Lemma 3.2. -/
theorem half_add_renyiTwo_le_collisionExponent (p q : PMF A)
    (hpq : 0 < ∑ a, (p a).toReal * (q a).toReal) :
    (renyiTwo p + renyiTwo q) / 2 ≤ collisionExponent p q := by
  have hp := coll_self_pos p
  have hq := coll_self_pos q
  have hlog : Real.log ((∑ a, (p a).toReal * (q a).toReal) ^ 2) ≤
      Real.log ((∑ a, (p a).toReal ^ 2) * ∑ a, (q a).toReal ^ 2) :=
    Real.log_le_log (by positivity) (coll_sq_le p q)
  rw [Real.log_pow, Real.log_mul hp.ne' hq.ne'] at hlog
  simp only [renyiTwo, collisionExponent]
  push_cast at hlog
  linarith

/-- **Probability that two reads agree.** Let `p : Fin M → PMF A` be letter laws and let
`(k₁, i₁)` and `(k₂, i₂)` be two occurrences of length $\ell$ in genomes of length $N$, in
different genomes ($k_1 \ne k_2$) or at disjoint windows of one genome ($i_1 + \ell \le i_2$ or
$i_2 + \ell \le i_1$). Under `sampleLaw N p` the reads `factorAt (X k₁) ℓ i₁ _` and
`factorAt (X k₂) ℓ i₂ _` (the length-$\ell$ factors `MetaMathlibExt.Words.factorAt` of the two
genomes at the two starts) are equal with probability $(\sum_a p^{k_1}(a) p^{k_2}(a))^\ell$.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Section 3, equation (3.1). -/
theorem measureReal_read_eq_read {M N : ℕ} (p : Fin M → PMF A) {ℓ : ℕ} (k₁ k₂ : Fin M)
    (i₁ i₂ : Fin (N + 1 - ℓ)) (h : k₁ ≠ k₂ ∨ i₁.val + ℓ ≤ i₂.val ∨ i₂.val + ℓ ≤ i₁.val) :
    (sampleLaw N p).real
        {X | factorAt (X k₁) ℓ i₁.val (by omega) = factorAt (X k₂) ℓ i₂.val (by omega)} =
      (∑ a, (p k₁ a).toReal * (p k₂ a).toReal) ^ ℓ := by
  classical
  have hi₁ := i₁.isLt
  have hi₂ := i₂.isLt
  let u : Fin ℓ → Fin M × Fin N := fun t => (k₁, ⟨i₁.val + t.val, by omega⟩)
  let v : Fin ℓ → Fin M × Fin N := fun t => (k₂, ⟨i₂.val + t.val, by omega⟩)
  have hset : {X : Fin M → Fin N → A |
      factorAt (X k₁) ℓ i₁.val (by omega) = factorAt (X k₂) ℓ i₂.val (by omega)} =
      {X | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} := by
    ext X
    simp only [Set.mem_ofPred_eq, funext_iff]
    rfl
  have hu : Function.Injective u := by
    intro s t hst
    simp only [u, Prod.mk.injEq, Fin.mk.injEq] at hst
    exact Fin.ext (by omega)
  have hv : Function.Injective v := by
    intro s t hst
    simp only [v, Prod.mk.injEq, Fin.mk.injEq] at hst
    exact Fin.ext (by omega)
  have huv : ∀ s t, u s ≠ v t := by
    intro s t hst
    simp only [u, v, Prod.mk.injEq, Fin.mk.injEq] at hst
    have := s.isLt
    have := t.isLt
    rcases h with h | h | h
    · exact h hst.1
    · omega
    · omega
  rw [hset, measureReal_matching p u v hu hv huv]
  simp [u, v]

end

/-! ### Repeats and the sufficient read length -/

private lemma two_mul_card_evenBlocks_ge (ℓ d : ℕ) (hd : 0 < d) :
    ℓ ≤ 2 * (Finset.univ.filter fun t : Fin ℓ => (t.val / d) % 2 = 0).card := by
  classical
  have hodd : ∀ t : ℕ, ¬ (t / d) % 2 = 0 → d ≤ t ∧ t / d = (t - d) / d + 1 := by
    intro t ht
    have hdt : d ≤ t := by
      by_contra hlt
      push Not at hlt
      rw [Nat.div_eq_of_lt hlt] at ht
      exact ht rfl
    refine ⟨hdt, ?_⟩
    conv_lhs => rw [show t = (t - d) + d by omega]
    exact Nat.add_div_right _ hd
  let f : Fin ℓ → Fin ℓ := fun t =>
    if (t.val / d) % 2 = 0 then t else ⟨t.val - d, by have := t.isLt; omega⟩
  have himg : Finset.univ.image f ⊆ Finset.univ.filter fun t : Fin ℓ => (t.val / d) % 2 = 0 := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs with h
    · exact h
    · obtain ⟨-, h2⟩ := hodd t.val h
      simp only
      omega
  have hfib : ∀ s ∈ Finset.univ.image f, (Finset.univ.filter fun t => f t = s).card ≤ 2 := by
    intro s _
    calc (Finset.univ.filter fun t => f t = s).card ≤ (Finset.univ : Finset Bool).card := by
          refine Finset.card_le_card_of_injOn (fun t => decide ((t.val / d) % 2 = 0))
            (by intro t _; exact Finset.mem_coe.2 (Finset.mem_univ _)) ?_
          intro t ht t' ht' htt'
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
          simp only [decide_eq_decide] at htt'
          by_cases h : (t.val / d) % 2 = 0
          · have h' := htt'.1 h
            simp only [f, h, h', ↓reduceIte] at ht ht'
            exact ht.trans ht'.symm
          · have h' : ¬ (t'.val / d) % 2 = 0 := fun h' => h (htt'.2 h')
            simp only [f, h, h', ↓reduceIte] at ht ht'
            have e := congrArg Fin.val (ht.trans ht'.symm)
            simp only at e
            have := (hodd t.val h).1
            have := (hodd t'.val h').1
            exact Fin.ext (by omega)
      _ = 2 := by simp
  have := Finset.card_le_mul_card_image Finset.univ 2 hfib
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card himg))

/-- Inside one genome, a repeat with shift `d` contains a matching of the letters in the even
blocks of length `d`. -/
private lemma measureReal_read_eq_read_self_le {M N : ℕ} (p : Fin M → PMF A) {ℓ : ℕ}
    (k : Fin M) (i₁ i₂ : Fin (N + 1 - ℓ)) (hlt : i₁.val < i₂.val) :
    (sampleLaw N p).real
        {X | factorAt (X k) ℓ i₁.val (by omega) = factorAt (X k) ℓ i₂.val (by omega)} ≤
      (∑ a, (p k a).toReal * (p k a).toReal) ^
        (Finset.univ.filter fun t : Fin ℓ => (t.val / (i₂.val - i₁.val)) % 2 = 0).card := by
  classical
  have hd0 : 0 < i₂.val - i₁.val := by omega
  have hi₁ := i₁.isLt
  have hi₂ := i₂.isLt
  let u : {t : Fin ℓ // (t.val / (i₂.val - i₁.val)) % 2 = 0} → Fin M × Fin N :=
    fun t => (k, ⟨i₁.val + t.1.val, by have := t.1.isLt; omega⟩)
  let v : {t : Fin ℓ // (t.val / (i₂.val - i₁.val)) % 2 = 0} → Fin M × Fin N :=
    fun t => (k, ⟨i₂.val + t.1.val, by have := t.1.isLt; omega⟩)
  have hu : Function.Injective u := by
    intro s t hst
    simp only [u, Prod.mk.injEq, Fin.mk.injEq, true_and] at hst
    exact Subtype.ext (Fin.ext (by omega))
  have hv : Function.Injective v := by
    intro s t hst
    simp only [v, Prod.mk.injEq, Fin.mk.injEq, true_and] at hst
    exact Subtype.ext (Fin.ext (by omega))
  have huv : ∀ s t, u s ≠ v t := by
    intro s t hst
    simp only [u, v, Prod.mk.injEq, Fin.mk.injEq, true_and] at hst
    have hs := s.2
    have ht := t.2
    have h1 : s.1.val = t.1.val + (i₂.val - i₁.val) := by omega
    have h2 : s.1.val / (i₂.val - i₁.val) = t.1.val / (i₂.val - i₁.val) + 1 := by
      rw [h1]
      exact Nat.add_div_right _ hd0
    omega
  have hsub : {X : Fin M → Fin N → A |
      factorAt (X k) ℓ i₁.val (by omega) = factorAt (X k) ℓ i₂.val (by omega)} ⊆
      {X | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} := by
    intro X hX t
    exact congrFun hX t.1
  calc _ ≤ _ := measureReal_mono hsub
    _ = _ := measureReal_matching p u v hu hv huv
    _ = _ := by
      simp only [u, v, Finset.prod_const, Finset.card_univ]
      rw [Fintype.card_subtype]

private lemma exp_neg_pow (H : ℝ) (n : ℕ) : Real.exp (-H) ^ n = Real.exp (-(H * n)) := by
  rw [← Real.exp_nat_mul]
  ring_nf

/-- A repeat between two different occurrences of length `ℓ` has probability at most
`exp (-H ℓ)`, or at most `exp (-H ℓ / 2)` when the two windows overlap in one genome. -/
private lemma measureReal_repeat_le {M N : ℕ} (p : Fin M → PMF A) {H : ℝ} (hH : 0 < H)
    (hp : ∀ m, H ≤ renyiTwo (p m)) {ℓ : ℕ} (a b : Fin M × Fin (N + 1 - ℓ)) (hab : a ≠ b) :
    (sampleLaw N p).real
        {X | factorAt (X a.1) ℓ a.2.val (by omega) = factorAt (X b.1) ℓ b.2.val (by omega)} ≤
      Real.exp (-(H * ℓ)) + (if a.1 = b.1 ∧ a.2.val < b.2.val + ℓ ∧ b.2.val < a.2.val + ℓ
        then Real.exp (-(H * ℓ / 2)) else 0) := by
  have hnn : 0 ≤ (if a.1 = b.1 ∧ a.2.val < b.2.val + ℓ ∧ b.2.val < a.2.val + ℓ
      then Real.exp (-(H * ℓ / 2)) else 0) := by
    split_ifs <;> positivity
  -- one ordered pair of windows in one genome
  have key : ∀ (k : Fin M) (i₁ i₂ : Fin (N + 1 - ℓ)), i₁.val < i₂.val →
      (sampleLaw N p).real
          {X | factorAt (X k) ℓ i₁.val (by omega) = factorAt (X k) ℓ i₂.val (by omega)} ≤
        Real.exp (-(H * ℓ)) + (if i₁.val < i₂.val + ℓ ∧ i₂.val < i₁.val + ℓ
          then Real.exp (-(H * ℓ / 2)) else 0) := by
    intro k i₁ i₂ hlt
    refine (measureReal_read_eq_read_self_le p k i₁ i₂ hlt).trans ?_
    rw [coll_self_eq]
    have hc := two_mul_card_evenBlocks_ge ℓ (i₂.val - i₁.val) (by omega)
    set c := (Finset.univ.filter fun t : Fin ℓ => (t.val / (i₂.val - i₁.val)) % 2 = 0).card
      with hcdef
    have hpow : Real.exp (-renyiTwo (p k)) ^ c ≤ Real.exp (-(H * c)) := by
      rw [← exp_neg_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [hp k])) c
    by_cases hclose : i₂.val < i₁.val + ℓ
    · have hcond : i₁.val < i₂.val + ℓ ∧ i₂.val < i₁.val + ℓ := ⟨by omega, hclose⟩
      simp only [hcond, and_self, ↓reduceIte]
      have hle : Real.exp (-(H * c)) ≤ Real.exp (-(H * ℓ / 2)) := by
        refine Real.exp_le_exp.2 ?_
        have : (ℓ : ℝ) ≤ 2 * c := by exact_mod_cast hc
        nlinarith
      linarith [Real.exp_pos (-(H * ℓ))]
    · have hcℓ : c = ℓ := by
        rw [hcdef, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
        intro t _
        rw [Nat.div_eq_of_lt (by have := t.isLt; omega)]
      rw [hcℓ] at hpow ⊢
      have h0 : 0 ≤ (if i₁.val < i₂.val + ℓ ∧ i₂.val < i₁.val + ℓ
          then Real.exp (-(H * ℓ / 2)) else 0) := by
        split_ifs <;> positivity
      linarith
  obtain ⟨k₁, i₁⟩ := a
  obtain ⟨k₂, i₂⟩ := b
  simp only at hnn ⊢
  by_cases hk : k₁ = k₂
  · subst hk
    have hne : i₁.val ≠ i₂.val := fun h => hab (Prod.ext rfl (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := key k₁ i₁ i₂ hlt
      by_cases hcond : i₁.val < i₂.val + ℓ ∧ i₂.val < i₁.val + ℓ
      · simp only [hcond] at this
        simp only [hcond, and_self, ↓reduceIte]
        exact this
      · simp only [hcond, ↓reduceIte] at this
        simp only [hcond, and_false, ↓reduceIte]
        exact this
    · have := key k₁ i₂ i₁ hlt
      have hset : {X : Fin M → Fin N → A |
          factorAt (X k₁) ℓ i₁.val (by omega) = factorAt (X k₁) ℓ i₂.val (by omega)} =
          {X | factorAt (X k₁) ℓ i₂.val (by omega) = factorAt (X k₁) ℓ i₁.val (by omega)} :=
        Set.ext fun X => eq_comm
      rw [hset]
      by_cases hcond : i₁.val < i₂.val + ℓ ∧ i₂.val < i₁.val + ℓ
      · have hcond' : i₂.val < i₁.val + ℓ ∧ i₁.val < i₂.val + ℓ := ⟨hcond.2, hcond.1⟩
        simp only [hcond'] at this
        simp only [hcond, and_self, ↓reduceIte]
        exact this
      · have hcond' : ¬ (i₂.val < i₁.val + ℓ ∧ i₁.val < i₂.val + ℓ) :=
          fun h => hcond ⟨h.2, h.1⟩
        simp only [hcond', ↓reduceIte] at this
        simp only [hcond, and_false, ↓reduceIte]
        exact this
  · rw [measureReal_read_eq_read p k₁ k₂ i₁ i₂ (Or.inl hk)]
    have h1 : (∑ a, (p k₁ a).toReal * (p k₂ a).toReal) ^ ℓ ≤ Real.exp (-(H * ℓ)) := by
      rw [← exp_neg_pow]
      exact pow_le_pow_left₀ (coll_nonneg _ _) (coll_le_exp (hp k₁) (hp k₂)) ℓ
    linarith

private lemma card_close_le (K ℓ i : ℕ) :
    (Finset.univ.filter fun j : Fin K => i < j.val + ℓ ∧ j.val < i + ℓ).card ≤ 2 * ℓ := by
  calc _ ≤ (Finset.range (2 * ℓ)).card := by
        refine Finset.card_le_card_of_injOn (fun j => j.val + ℓ - i) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro j hj j' hj' h
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
          simp only at h
          exact Fin.ext (by omega)
    _ = 2 * ℓ := Finset.card_range _

/-- The union bound over all pairs of occurrences of length `L - 1`. -/
private lemma measureReal_not_isIdentifiable_le {M N L : ℕ} (p : Fin M → PMF A) {H : ℝ}
    (hH : 0 < H) (hp : ∀ m, H ≤ renyiTwo (p m)) (hL : 1 ≤ L) (hLN : L ≤ N) :
    (sampleLaw N p).real {X | ¬ IsIdentifiable L X} ≤
      ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) ^ 2 * Real.exp (-(H * (L - 1 : ℕ))) +
        ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) * (2 * (L - 1 : ℕ)) *
          Real.exp (-(H * (L - 1 : ℕ) / 2)) := by
  classical
  let F : (Fin M × Fin (N + 1 - (L - 1))) × (Fin M × Fin (N + 1 - (L - 1))) →
      Set (Fin M → Fin N → A) := fun q =>
    if q.1 = q.2 then ∅ else
      {X | factorAt (X q.1.1) (L - 1) q.1.2.val (by omega) =
        factorAt (X q.2.1) (L - 1) q.2.2.val (by omega)}
  have hsub : {X : Fin M → Fin N → A | ¬ IsIdentifiable L X} ⊆ ⋃ q, F q := by
    intro X hX
    have hnd : ¬ HasDistinctFactors (L - 1) X :=
      fun h => hX (isIdentifiable_of_hasDistinctFactors hL hLN h)
    simp only [HasDistinctFactors, Function.Injective, not_forall] at hnd
    obtain ⟨a, b, hab, hne⟩ := hnd
    refine Set.mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [F, hne, ↓reduceIte]
    exact hab
  let e₁ := Real.exp (-(H * (L - 1 : ℕ)))
  let e₂ := Real.exp (-(H * (L - 1 : ℕ) / 2))
  have hF : ∀ q, (sampleLaw N p).real (F q) ≤
      e₁ + (if q.1.1 = q.2.1 ∧ q.1.2.val < q.2.2.val + (L - 1) ∧ q.2.2.val < q.1.2.val + (L - 1)
        then e₂ else 0) := by
    intro q
    by_cases hq : q.1 = q.2
    · simp only [F, hq, ↓reduceIte, measureReal_empty]
      have : 0 ≤ (if q.2.1 = q.2.1 ∧ q.2.2.val < q.2.2.val + (L - 1) ∧
          q.2.2.val < q.2.2.val + (L - 1) then e₂ else 0) := by
        split_ifs <;> positivity
      positivity
    · simp only [F, hq, ↓reduceIte]
      exact measureReal_repeat_le p hH hp q.1 q.2 hq
  have hcount : ∀ a : Fin M × Fin (N + 1 - (L - 1)),
      ∑ b : Fin M × Fin (N + 1 - (L - 1)), (if a.1 = b.1 ∧ a.2.val < b.2.val + (L - 1) ∧
        b.2.val < a.2.val + (L - 1) then e₂ else 0) ≤ (2 * (L - 1 : ℕ)) * e₂ := by
    intro a
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ j : Fin (N + 1 - (L - 1)), ∑ b₁ : Fin M,
        (if a.1 = b₁ ∧ a.2.val < j.val + (L - 1) ∧ j.val < a.2.val + (L - 1) then e₂ else 0) =
        if a.2.val < j.val + (L - 1) ∧ j.val < a.2.val + (L - 1) then e₂ else 0 := by
      intro j
      rw [Finset.sum_eq_single a.1]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [Finset.sum_congr rfl fun j _ => hinner j, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hc := card_close_le (N + 1 - (L - 1)) (L - 1) a.2.val
    have hc' : ((Finset.univ.filter fun j : Fin (N + 1 - (L - 1)) =>
        a.2.val < j.val + (L - 1) ∧ j.val < a.2.val + (L - 1)).card : ℝ) ≤ 2 * (L - 1 : ℕ) := by
      exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le
  calc (sampleLaw N p).real {X | ¬ IsIdentifiable L X}
      ≤ (sampleLaw N p).real (⋃ q, F q) := measureReal_mono hsub
    _ ≤ ∑ q, (sampleLaw N p).real (F q) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ q, (e₁ + (if q.1.1 = q.2.1 ∧ q.1.2.val < q.2.2.val + (L - 1) ∧
          q.2.2.val < q.1.2.val + (L - 1) then e₂ else 0)) := Finset.sum_le_sum fun q _ => hF q
    _ = ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) ^ 2 * e₁ +
          ∑ a : Fin M × Fin (N + 1 - (L - 1)), ∑ b : Fin M × Fin (N + 1 - (L - 1)),
            (if a.1 = b.1 ∧ a.2.val < b.2.val + (L - 1) ∧ b.2.val < a.2.val + (L - 1)
              then e₂ else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          Fintype.sum_prod_type]
        push_cast
        ring
    _ ≤ ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) ^ 2 * e₁ +
          ∑ _a : Fin M × Fin (N + 1 - (L - 1)), (2 * (L - 1 : ℕ)) * e₂ := by
        gcongr with a
        exact hcount a
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The union bound at a read length that exceeds the threshold, as a function of the read
length. -/
private lemma measureReal_not_isIdentifiable_le_exp {M N L : ℕ} (p : Fin M → PMF A) {H ε : ℝ}
    (hH : 0 < H) (hε : 0 < ε) (hp : ∀ m, H ≤ renyiTwo (p m)) (hL : 1 ≤ L) (hLN : L ≤ N)
    (hM : 1 ≤ M) (hthr : 2 * (1 + ε) / H * Real.log (M * N) ≤ L) :
    (sampleLaw N p).real {X | ¬ IsIdentifiable L X} ≤
      4 * Real.exp H * Real.exp (-(H * ε / (1 + ε) * L)) +
        4 * Real.exp (H / 2) * L * Real.exp (-(H * ε / (1 + ε) * L / 2)) := by
  have hN : 1 ≤ N := le_trans hL hLN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMN : (0 : ℝ) < M * N := by positivity
  set y := Real.log (M * N) with hy
  have hexpy : Real.exp y = M * N := Real.exp_log hMN
  have h0 : 2 * (1 + ε) * y ≤ L * H := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at hthr
    exact hthr
  have hb := measureReal_not_isIdentifiable_le p hH hp hL hLN
  have hℓ : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub hL]; simp
  rw [hℓ] at hb
  have hK : ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) ≤ 2 * (M * N) := by
    have : M * (N + 1 - (L - 1)) ≤ 2 * (M * N) := by
      calc M * (N + 1 - (L - 1)) ≤ M * (N + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ M * (2 * N) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (M * N) := by ring
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set c := H * ε / (1 + ε) with hc
  have hcL : c * L * (1 + ε) = H * ε * L := by
    rw [hc]
    field_simp
  have hkey : 2 * y + c * L ≤ H * L := by
    have key : (2 * y + c * L) * (1 + ε) ≤ (H * L) * (1 + ε) := by nlinarith
    exact le_of_mul_le_mul_right key (by linarith)
  -- the two terms of the union bound
  have t1 : ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) ^ 2 * Real.exp (-(H * (L - 1))) ≤
      4 * Real.exp H * Real.exp (-(c * L)) := by
    have hsq : ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) ^ 2 ≤ 4 * (M * N) ^ 2 := by nlinarith
    have hexp : (M * N : ℝ) ^ 2 * Real.exp (-(H * (L - 1))) ≤ Real.exp H * Real.exp (-(c * L)) := by
      rw [← hexpy, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    calc _ ≤ 4 * (M * N : ℝ) ^ 2 * Real.exp (-(H * (L - 1))) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = 4 * ((M * N : ℝ) ^ 2 * Real.exp (-(H * (L - 1)))) := by ring
      _ ≤ 4 * (Real.exp H * Real.exp (-(c * L))) := by linarith
      _ = _ := by ring
  have t2 : ((M * (N + 1 - (L - 1)) : ℕ) : ℝ) * (2 * (L - 1)) * Real.exp (-(H * (L - 1) / 2)) ≤
      4 * Real.exp (H / 2) * L * Real.exp (-(c * L / 2)) := by
    have hexp : (M * N : ℝ) * Real.exp (-(H * (L - 1) / 2)) ≤
        Real.exp (H / 2) * Real.exp (-(c * L / 2)) := by
      rw [← hexpy, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    have h2L : (2 * ((L : ℝ) - 1)) ≤ 2 * L := by linarith
    have h2L0 : 0 ≤ 2 * ((L : ℝ) - 1) := by linarith
    calc _ ≤ (2 * (M * N)) * (2 * L) * Real.exp (-(H * (L - 1) / 2)) := by
          gcongr
      _ = 4 * L * ((M * N : ℝ) * Real.exp (-(H * (L - 1) / 2))) := by ring
      _ ≤ 4 * L * (Real.exp (H / 2) * Real.exp (-(c * L / 2))) := by
          gcongr
      _ = _ := by ring
  linarith

public section

/-- **Sufficient read length for metagenome identifiability.** Let
$(M_n, N_n, L_n, P_n)$ be a sequence of metagenomic problems: $M_n$ genomes of length $N_n$ with
letter laws `p n : Fin (M n) → PMF A` on a finite alphabet, read length $L_n \le N_n$, and sample
law `sampleLaw (N n) (p n)`. Suppose $N_n \to \infty$, there is $H_* > 0$ with
$H_2(p^m_n) \ge H_*$ for all $n$ and all genomes $m$, and there is $\epsilon > 0$ such that
$L_n \ge \frac{2(1+\epsilon)}{H_*} \log(M_n N_n)$ for all large $n$. Then the probability that
the sample is identifiable from its length-$L_n$ reads tends to one.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Theorem 1 (Section 2.2), with the proof of Section 4 (Lemmas 4.1 and
4.2). -/
theorem tendsto_measureReal_isIdentifiable_one {M N L : ℕ → ℕ}
    (p : ∀ n, Fin (M n) → PMF A) (hLN : ∀ n, L n ≤ N n) (hN : Tendsto N atTop atTop)
    {H : ℝ} (hH : 0 < H) (hp : ∀ n m, H ≤ renyiTwo (p n m)) {ε : ℝ} (hε : 0 < ε)
    (hthr : ∀ᶠ n in atTop, 2 * (1 + ε) / H * Real.log (M n * N n) ≤ L n) :
    Tendsto (fun n => (sampleLaw (N n) (p n)).real {X | IsIdentifiable (L n) X}) atTop
      (𝓝 1) := by
  set c := H * ε / (1 + ε) with hc
  have hc0 : 0 < c := by positivity
  set κ := 2 * (1 + ε) / H with hκ
  have hκ0 : 0 < κ := by positivity
  let φ : ℝ → ℝ := fun x =>
    4 * Real.exp H * Real.exp (-(c * x)) + 4 * Real.exp (H / 2) * x * Real.exp (-(c * x / 2))
  have hφ : Tendsto φ atTop (𝓝 0) := by
    have t1 : Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
    have t2 : Tendsto (fun x : ℝ => x * Real.exp (-(c * x / 2))) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (show 0 < c / 2 by positivity))).const_mul (2 / c)
      rw [mul_zero] at h
      refine h.congr fun x => ?_
      simp only [Function.comp_apply, id, pow_one]
      rw [show -(c / 2 * x) = -(c * x / 2) by ring]
      field_simp
    have := (t1.const_mul (4 * Real.exp H)).add (t2.const_mul (4 * Real.exp (H / 2)))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    simp only [φ]
    ring
  let x : ℕ → ℝ := fun n => max (L n : ℝ) (κ * Real.log (N n))
  have hx : Tendsto x atTop atTop := by
    have hlog : Tendsto (fun n => κ * Real.log (N n)) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop hκ0
    exact tendsto_atTop_mono (fun n => le_max_right _ _) hlog
  have hcompl : ∀ n, (sampleLaw (N n) (p n)).real {X | IsIdentifiable (L n) X} =
      1 - (sampleLaw (N n) (p n)).real {X | ¬ IsIdentifiable (L n) X} := by
    intro n
    have hm : MeasurableSet {X : Fin (M n) → Fin (N n) → A | ¬ IsIdentifiable (L n) X} :=
      (Set.toFinite _).measurableSet
    have := measureReal_compl (μ := sampleLaw (N n) (p n)) hm
    rw [measureReal_def (s := Set.univ), measure_univ, ENNReal.toReal_one] at this
    rw [← this]
    congr 1
    ext X
    simp
  have hbound : ∀ᶠ n in atTop,
      (sampleLaw (N n) (p n)).real {X | ¬ IsIdentifiable (L n) X} ≤ φ (x n) := by
    filter_upwards [hthr, hN.eventually_ge_atTop 2] with n hn hN2
    by_cases hM : M n = 0
    · have hempty : {X : Fin (M n) → Fin (N n) → A | ¬ IsIdentifiable (L n) X} = ∅ := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro Y _
        refine ⟨Equiv.refl _, funext fun k => ?_⟩
        exact absurd k.isLt (by omega)
      rw [hempty, measureReal_empty]
      have hx0 : 0 ≤ x n := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
      simp only [φ]
      positivity
    · have hM1 : 1 ≤ M n := Nat.one_le_iff_ne_zero.2 hM
      have hlogN : 0 < Real.log (N n) :=
        Real.log_pos (by exact_mod_cast (show 1 < N n by omega))
      have hlogMN : Real.log (N n) ≤ Real.log (M n * N n) := by
        refine Real.log_le_log (by positivity) ?_
        have : (1 : ℝ) ≤ M n := by exact_mod_cast hM1
        nlinarith
      have hLpos : (0 : ℝ) < L n := lt_of_lt_of_le (by positivity) (le_trans
        (mul_le_mul_of_nonneg_left hlogMN hκ0.le) hn)
      have hL1 : 1 ≤ L n := by exact_mod_cast hLpos
      have hxL : x n = L n := max_eq_left (le_trans
        (mul_le_mul_of_nonneg_left hlogMN hκ0.le) hn)
      rw [hxL]
      exact measureReal_not_isIdentifiable_le_exp (p n) hH hε (hp n) hL1 (hLN n) hM1 hn
  have hzero : Tendsto (fun n => (sampleLaw (N n) (p n)).real {X | ¬ IsIdentifiable (L n) X})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hφ.comp hx)
      (Eventually.of_forall fun _ => measureReal_nonneg) hbound
  have := hzero.const_sub 1
  rw [sub_zero] at this
  exact this.congr fun n => (hcompl n).symm

end

/-! ### Repeats with distinct flanks and the necessary read length -/

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma coll_bounds {p q : PMF A} {Fl Fu : ℝ} (hFl : 0 < Fl)
    (hF : Fl ≤ collisionExponent p q ∧ collisionExponent p q ≤ Fu) :
    Real.exp (-Fu) ≤ ∑ a, (p a).toReal * (q a).toReal ∧
      ∑ a, (p a).toReal * (q a).toReal ≤ Real.exp (-Fl) := by
  have h0 := coll_nonneg p q
  have hpos : 0 < ∑ a, (p a).toReal * (q a).toReal := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hF.1
      rw [collisionExponent, ← h, Real.log_zero, neg_zero] at this
      linarith
  have hlog := Real.exp_log hpos
  simp only [collisionExponent] at hF
  constructor
  · rw [← hlog]
    exact Real.exp_le_exp.2 (by linarith [hF.2])
  · rw [← hlog]
    exact Real.exp_le_exp.2 (by linarith [hF.1])

/-- Two different genomes agree on the positions `s, …, s + n - 1` with probability
`(∑ a, p a q a) ^ n`. -/
private lemma measureReal_agree_interval {M N : ℕ} (p : Fin M → PMF A) {k₁ k₂ : Fin M}
    (hk : k₁ ≠ k₂) (s n : ℕ) (hsn : s + n ≤ N) :
    (sampleLaw N p).real {X | ∀ t : Fin N, s ≤ t.val → t.val < s + n → X k₁ t = X k₂ t} =
      (∑ a, (p k₁ a).toReal * (p k₂ a).toReal) ^ n := by
  let u : Fin n → Fin M × Fin N := fun t => (k₁, ⟨s + t.val, by have := t.isLt; omega⟩)
  let v : Fin n → Fin M × Fin N := fun t => (k₂, ⟨s + t.val, by have := t.isLt; omega⟩)
  have hset : {X : Fin M → Fin N → A | ∀ t : Fin N, s ≤ t.val → t.val < s + n →
      X k₁ t = X k₂ t} = {X | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h t
      have := t.isLt
      exact h ⟨s + t.val, by omega⟩ (by change s ≤ s + t.val; omega)
        (by change s + t.val < s + n; omega)
    · intro h t h1 h2
      have e1 : t = ⟨s + (t.val - s), by omega⟩ := Fin.ext (by simp only; omega)
      rw [e1]
      exact h ⟨t.val - s, by omega⟩
  have hu : Function.Injective u := by
    intro x y h
    have := congrArg (fun z : Fin M × Fin N => z.2.val) h
    simp only [u] at this
    exact Fin.ext (by omega)
  have hv : Function.Injective v := by
    intro x y h
    have := congrArg (fun z : Fin M × Fin N => z.2.val) h
    simp only [v] at this
    exact Fin.ext (by omega)
  have huv : ∀ x y, u x ≠ v y := by
    intro x y h
    exact hk (congrArg Prod.fst h)
  rw [hset, measureReal_matching p u v hu hv huv]
  simp [u, v]

/-- Repeats of two pairs of genomes that share no genome, or whose windows are disjoint, are
independent. -/
private lemma measureReal_inter_read_eq_read {M N L : ℕ} (p : Fin M → PMF A)
    {k₁ k₂ k₃ k₄ : Fin M} (h₁₂ : k₁ ≠ k₂) (h₃₄ : k₃ ≠ k₄) (j j' : Fin (N + 1 - L))
    (hdisj : (k₁ ≠ k₃ ∧ k₁ ≠ k₄ ∧ k₂ ≠ k₃ ∧ k₂ ≠ k₄) ∨ j.val + L ≤ j'.val ∨
      j'.val + L ≤ j.val) :
    (sampleLaw N p).real
        ({X | factorAt (X k₁) L j.val (by omega) = factorAt (X k₂) L j.val (by omega)} ∩
          {X | factorAt (X k₃) L j'.val (by omega) = factorAt (X k₄) L j'.val (by omega)}) =
      (∑ a, (p k₁ a).toReal * (p k₂ a).toReal) ^ L *
        (∑ a, (p k₃ a).toReal * (p k₄ a).toReal) ^ L := by
  have hj := j.isLt
  have hj' := j'.isLt
  let u : Fin L ⊕ Fin L → Fin M × Fin N :=
    Sum.elim (fun t => (k₁, ⟨j.val + t.val, by have := t.isLt; omega⟩))
      (fun t => (k₃, ⟨j'.val + t.val, by have := t.isLt; omega⟩))
  let v : Fin L ⊕ Fin L → Fin M × Fin N :=
    Sum.elim (fun t => (k₂, ⟨j.val + t.val, by have := t.isLt; omega⟩))
      (fun t => (k₄, ⟨j'.val + t.val, by have := t.isLt; omega⟩))
  have cross : ∀ (a b : Fin M) (x y : Fin L), (a = k₁ ∨ a = k₂) → (b = k₃ ∨ b = k₄) →
      a = b → j.val + x.val = j'.val + y.val → False := by
    intro a b x y ha hb hab hxy
    have := x.isLt
    have := y.isLt
    rcases hdisj with ⟨h13, h14, h23, h24⟩ | h | h
    · subst hab
      rcases ha with rfl | rfl <;> rcases hb with h | h <;> tauto
    · omega
    · omega
  have hset : ({X : Fin M → Fin N → A |
      factorAt (X k₁) L j.val (by omega) = factorAt (X k₂) L j.val (by omega)} ∩
      {X | factorAt (X k₃) L j'.val (by omega) = factorAt (X k₄) L j'.val (by omega)}) =
      {X | ∀ t, X (u t).1 (u t).2 = X (v t).1 (v t).2} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff, Sum.forall, u, v,
      Sum.elim_inl, Sum.elim_inr]
    exact Iff.rfl
  have hu : Function.Injective u := by
    rintro (x | x) (y | y) h
    · have e : j.val + x.val = j.val + y.val := congrArg (fun z : Fin M × Fin N => z.2.val) h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact (cross k₁ k₃ x y (Or.inl rfl) (Or.inl rfl) (congrArg Prod.fst h)
        (congrArg (fun z : Fin M × Fin N => z.2.val) h)).elim
    · exact (cross k₁ k₃ y x (Or.inl rfl) (Or.inl rfl) (congrArg Prod.fst h).symm
        (congrArg (fun z : Fin M × Fin N => z.2.val) h).symm).elim
    · have e : j'.val + x.val = j'.val + y.val := congrArg (fun z : Fin M × Fin N => z.2.val) h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hv : Function.Injective v := by
    rintro (x | x) (y | y) h
    · have e : j.val + x.val = j.val + y.val := congrArg (fun z : Fin M × Fin N => z.2.val) h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact (cross k₂ k₄ x y (Or.inr rfl) (Or.inr rfl) (congrArg Prod.fst h)
        (congrArg (fun z : Fin M × Fin N => z.2.val) h)).elim
    · exact (cross k₂ k₄ y x (Or.inr rfl) (Or.inr rfl) (congrArg Prod.fst h).symm
        (congrArg (fun z : Fin M × Fin N => z.2.val) h).symm).elim
    · have e : j'.val + x.val = j'.val + y.val := congrArg (fun z : Fin M × Fin N => z.2.val) h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have huv : ∀ x y, u x ≠ v y := by
    rintro (x | x) (y | y) h
    · exact h₁₂ (congrArg Prod.fst h)
    · exact cross k₁ k₄ x y (Or.inl rfl) (Or.inr rfl) (congrArg Prod.fst h)
        (congrArg (fun z : Fin M × Fin N => z.2.val) h)
    · exact cross k₂ k₃ y x (Or.inr rfl) (Or.inl rfl) (congrArg Prod.fst h).symm
        (congrArg (fun z : Fin M × Fin N => z.2.val) h).symm
    · exact h₃₄ (congrArg Prod.fst h)
  rw [hset, measureReal_matching p u v hu hv huv, Fintype.prod_sum_type]
  simp [u, v]

private lemma natCast_sub_ge (n m : ℕ) : (n : ℝ) - m ≤ ((n - m : ℕ) : ℝ) := by
  rcases le_or_gt m n with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h.le]
    have : (n : ℝ) < m := by exact_mod_cast h
    push_cast
    linarith

/-- The second moment bound at a fixed read length: repeats of length `L` at a common start of
two different genomes, away from the ends, occur with high probability, and their flanks
differ with high probability. -/
private lemma measureReal_isIdentifiable_le {M N L a : ℕ} (p : Fin M → PMF A) {Fl Fu : ℝ}
    (hFl : 0 < Fl)
    (hF : ∀ m m', Fl ≤ collisionExponent (p m) (p m') ∧ collisionExponent (p m) (p m') ≤ Fu)
    (hM : 2 ≤ M) (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D) (hDle : D ≤ (N : ℝ) - L - 2 * a) :
    (sampleLaw N p).real {X | IsIdentifiable L X} ≤
      1 / ((M : ℝ) ^ 2 / 2 * D * Real.exp (-(Fu * L))) +
        16 * (M : ℝ) ^ 3 * N * L * Real.exp (-(Fl * L)) /
          ((M : ℝ) ^ 2 / 2 * D * Real.exp (-(Fu * L))) ^ 2 +
        4 * (M : ℝ) ^ 2 * N * Real.exp (-(Fl * a)) := by
  classical
  -- the occurrences: two genomes and a common start
  let valid : Fin M × Fin M × Fin (N + 1 - L) → Prop :=
    fun i => i.1 ≠ i.2.1 ∧ a ≤ i.2.2.val ∧ i.2.2.val + L + a ≤ N
  let B : Fin M × Fin M × Fin (N + 1 - L) → Set (Fin M → Fin N → A) := fun i =>
    if valid i then
      {X | factorAt (X i.1) L i.2.2.val (by omega) = factorAt (X i.2.1) L i.2.2.val (by omega)}
    else ∅
  let r : Fin M × Fin M × Fin (N + 1 - L) → Fin M × Fin M × Fin (N + 1 - L) → Prop :=
    fun i i' => (i.1 = i'.1 ∨ i.1 = i'.2.1 ∨ i.2.1 = i'.1 ∨ i.2.1 = i'.2.1) ∧
      i.2.2.val < i'.2.2.val + L ∧ i'.2.2.val < i.2.2.val + L
  have hr : ∀ i i', r i' i → r i i' := by
    rintro ⟨k₁, k₂, j⟩ ⟨k₃, k₄, j'⟩ ⟨hs, h1, h2⟩
    refine ⟨?_, h2, h1⟩
    rcases hs with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))
  let G : SimpleGraph (Fin M × Fin M × Fin (N + 1 - L)) := SimpleGraph.fromRel r
  set μ := sampleLaw N p with hμ
  have hBm : ∀ i, MeasurableSet (B i) := fun i => (Set.toFinite _).measurableSet
  set e₁ := Real.exp (-(Fl * L)) with he₁
  set e₂ := Real.exp (-(Fu * L)) with he₂
  have hB_le : ∀ i, μ.real (B i) ≤ e₁ := by
    rintro ⟨k₁, k₂, j⟩
    by_cases hv : valid (k₁, k₂, j)
    · simp only [B, hv, ↓reduceIte]
      rw [measureReal_read_eq_read p k₁ k₂ j j (Or.inl hv.1), he₁, ← exp_neg_pow]
      exact pow_le_pow_left₀ (coll_nonneg _ _) (coll_bounds hFl (hF k₁ k₂)).2 L
    · simp only [B, hv, ↓reduceIte, measureReal_empty]
      positivity
  have hB_ge : ∀ i, valid i → e₂ ≤ μ.real (B i) := by
    rintro ⟨k₁, k₂, j⟩ hv
    simp only [B, hv, ↓reduceIte]
    rw [measureReal_read_eq_read p k₁ k₂ j j (Or.inl hv.1), he₂, ← exp_neg_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (coll_bounds hFl (hF k₁ k₂)).1 L
  have hind : ∀ i i', i ≠ i' → ¬ G.Adj i i' →
      μ.real (B i ∩ B i') = μ.real (B i) * μ.real (B i') := by
    rintro ⟨k₁, k₂, j⟩ ⟨k₃, k₄, j'⟩ hne hadj
    have hnr : ¬ r (k₁, k₂, j) (k₃, k₄, j') := fun h =>
      hadj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩)
    by_cases hv : valid (k₁, k₂, j)
    · by_cases hv' : valid (k₃, k₄, j')
      · simp only [B, hv, hv', ↓reduceIte]
        rw [measureReal_read_eq_read p k₁ k₂ j j (Or.inl hv.1),
          measureReal_read_eq_read p k₃ k₄ j' j' (Or.inl hv'.1)]
        refine measureReal_inter_read_eq_read p hv.1 hv'.1 j j' ?_
        simp only [r, not_and_or] at hnr
        rcases hnr with h | h
        · left
          push Not at h
          exact h
        · right
          omega
      · simp [B, hv']
    · simp [B, hv]
  -- expected number of repeats
  have hJ : ((N : ℝ) - L - 2 * a) ≤
      ((Finset.univ.filter fun j : Fin (N + 1 - L) => a ≤ j.val ∧ j.val + L + a ≤ N).card : ℝ) := by
    have hcard : N - (L + 2 * a) ≤
        (Finset.univ.filter fun j : Fin (N + 1 - L) => a ≤ j.val ∧ j.val + L + a ≤ N).card := by
      rcases Nat.eq_zero_or_pos (N - (L + 2 * a)) with h0 | hpos
      · rw [h0]
        exact Nat.zero_le _
      have hK : 0 < N + 1 - L := by omega
      calc N - (L + 2 * a) = (Finset.range (N - (L + 2 * a))).card := (Finset.card_range _).symm
        _ ≤ _ := by
          refine Finset.card_le_card_of_injOn
            (fun t => (⟨(a + t) % (N + 1 - L), Nat.mod_lt _ hK⟩ : Fin (N + 1 - L))) ?_ ?_
          · intro t ht
            simp only [Finset.coe_range, Set.mem_Iio] at ht
            have h : (a + t) % (N + 1 - L) = a + t := Nat.mod_eq_of_lt (by omega)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, h]
            omega
          · intro t ht t' ht' htt
            simp only [Finset.coe_range, Set.mem_Iio] at ht ht'
            have h : (a + t) % (N + 1 - L) = a + t := Nat.mod_eq_of_lt (by omega)
            have h' : (a + t') % (N + 1 - L) = a + t' := Nat.mod_eq_of_lt (by omega)
            simp only [Fin.mk.injEq, h, h'] at htt
            omega
    calc ((N : ℝ) - L - 2 * a) = (N : ℝ) - ((L + 2 * a : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((N - (L + 2 * a) : ℕ) : ℝ) := natCast_sub_ge _ _
      _ ≤ _ := by exact_mod_cast hcard
  have hE : (M : ℝ) ^ 2 / 2 * D * e₂ ≤
      MathlibExt.Probability.Combinatorics.SecondMomentMethod.expectedCount μ B := by
    simp only [MathlibExt.Probability.Combinatorics.SecondMomentMethod.expectedCount]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ k₁ k₂ : Fin M, (if k₁ = k₂ then 0 else D * e₂) ≤
        ∑ j : Fin (N + 1 - L), μ.real (B (k₁, k₂, j)) := by
      intro k₁ k₂
      by_cases hk : k₁ = k₂
      · simp only [hk, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
      · simp only [hk, ↓reduceIte]
        calc D * e₂ ≤ ((Finset.univ.filter fun j : Fin (N + 1 - L) =>
              a ≤ j.val ∧ j.val + L + a ≤ N).card : ℝ) * e₂ :=
              mul_le_mul_of_nonneg_right (hDle.trans hJ) (Real.exp_pos _).le
          _ = ∑ j : Fin (N + 1 - L), (if a ≤ j.val ∧ j.val + L + a ≤ N then e₂ else 0) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs with h
              · exact hB_ge (k₁, k₂, j) ⟨hk, h⟩
              · exact measureReal_nonneg
    have hsum : ∀ k₁ : Fin M, ∑ k₂ : Fin M, (if k₁ = k₂ then 0 else D * e₂) =
        ((M : ℝ) - 1) * (D * e₂) := by
      intro k₁
      have : ∀ k₂ : Fin M, (if k₁ = k₂ then 0 else D * e₂) =
          D * e₂ - (if k₁ = k₂ then D * e₂ else 0) := by
        intro k₂
        split_ifs <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    calc (M : ℝ) ^ 2 / 2 * D * e₂ ≤ ∑ _k₁ : Fin M, ((M : ℝ) - 1) * (D * e₂) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
          have hDe : 0 ≤ D * e₂ := by positivity
          have h2 : 0 ≤ ((M : ℝ) - 2) * M * (D * e₂) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDe
          nlinarith [h2]
      _ = ∑ k₁ : Fin M, ∑ k₂ : Fin M, (if k₁ = k₂ then 0 else D * e₂) :=
          Finset.sum_congr rfl fun k₁ _ => (hsum k₁).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun k₁ _ => ?_
          rw [Fintype.sum_prod_type]
          exact Finset.sum_le_sum fun k₂ _ => hrow k₁ k₂
  have hE₀ : 0 < (M : ℝ) ^ 2 / 2 * D * e₂ := by
    have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    positivity
  -- correlation sum over dependent pairs
  have hrow' : ∀ i, ∑ i', (if r i i' then e₁ else 0) ≤ 4 * M * (2 * L) * e₁ := by
    rintro ⟨k₁, k₂, j⟩
    have hterm : ∀ i' : Fin M × Fin M × Fin (N + 1 - L), (if r (k₁, k₂, j) i' then e₁ else 0) ≤
        ((if k₁ = i'.1 then 1 else 0) + (if k₁ = i'.2.1 then 1 else 0) +
          (if k₂ = i'.1 then 1 else 0) + (if k₂ = i'.2.1 then (1 : ℝ) else 0)) *
          (if j.val < i'.2.2.val + L ∧ i'.2.2.val < j.val + L then e₁ else 0) := by
      intro i'
      have he : 0 ≤ e₁ := (Real.exp_pos _).le
      have hs0 : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := by
        intro P _
        split_ifs <;> norm_num
      have hs1 : ∀ (P : Prop) [Decidable P], P → (if P then (1 : ℝ) else 0) = 1 := by
        intro P _ hP
        simp [hP]
      by_cases h : r (k₁, k₂, j) i'
      · have hs : k₁ = i'.1 ∨ k₁ = i'.2.1 ∨ k₂ = i'.1 ∨ k₂ = i'.2.1 := h.1
        have hc : j.val < i'.2.2.val + L ∧ i'.2.2.val < j.val + L := h.2
        have hl : (if r (k₁, k₂, j) i' then e₁ else 0) = e₁ := by simp only [h, ↓reduceIte]
        have hr' : (if j.val < i'.2.2.val + L ∧ i'.2.2.val < j.val + L then e₁ else 0) = e₁ := by
          simp only [hc, and_self, ↓reduceIte]
        rw [hl, hr']
        have hsum1 : 1 ≤ (if k₁ = i'.1 then 1 else 0) + (if k₁ = i'.2.1 then 1 else 0) +
            (if k₂ = i'.1 then 1 else 0) + (if k₂ = i'.2.1 then (1 : ℝ) else 0) := by
          have := hs0 (k₁ = i'.1)
          have := hs0 (k₁ = i'.2.1)
          have := hs0 (k₂ = i'.1)
          have := hs0 (k₂ = i'.2.1)
          rcases hs with h' | h' | h' | h'
          · linarith [hs1 _ h']
          · linarith [hs1 _ h']
          · linarith [hs1 _ h']
          · linarith [hs1 _ h']
        exact le_mul_of_one_le_left he hsum1
      · have hl : (if r (k₁, k₂, j) i' then e₁ else 0) = 0 := by simp only [h, ↓reduceIte]
        rw [hl]
        apply mul_nonneg
        · have := hs0 (k₁ = i'.1)
          have := hs0 (k₁ = i'.2.1)
          have := hs0 (k₂ = i'.1)
          have := hs0 (k₂ = i'.2.1)
          linarith
        · split_ifs <;> linarith
    calc ∑ i', (if r (k₁, k₂, j) i' then e₁ else 0)
        ≤ ∑ i' : Fin M × Fin M × Fin (N + 1 - L),
            ((if k₁ = i'.1 then 1 else 0) + (if k₁ = i'.2.1 then 1 else 0) +
              (if k₂ = i'.1 then 1 else 0) + (if k₂ = i'.2.1 then (1 : ℝ) else 0)) *
              (if j.val < i'.2.2.val + L ∧ i'.2.2.val < j.val + L then e₁ else 0) :=
          Finset.sum_le_sum fun i' _ => hterm i'
      _ = (∑ k₃ : Fin M, ∑ k₄ : Fin M, ((if k₁ = k₃ then 1 else 0) + (if k₁ = k₄ then 1 else 0) +
              (if k₂ = k₃ then 1 else 0) + (if k₂ = k₄ then (1 : ℝ) else 0))) *
            ∑ j' : Fin (N + 1 - L),
              (if j.val < j'.val + L ∧ j'.val < j.val + L then e₁ else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₃ _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₄ _ => ?_
          rw [Finset.mul_sum]
      _ = (4 * M) * ((Finset.univ.filter fun j' : Fin (N + 1 - L) =>
            j.val < j'.val + L ∧ j'.val < j.val + L).card * e₁) := by
          congr 1
          · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const,
              Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp
            ring
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * M) * ((2 * L) * e₁) := by
          gcongr
          exact_mod_cast card_close_le (N + 1 - L) L j.val
      _ = _ := by ring
  have hΔ : MathlibExt.Probability.Combinatorics.SecondMomentMethod.dependentPairSum μ B G ≤
      16 * (M : ℝ) ^ 3 * N * L * e₁ := by
    simp only [MathlibExt.Probability.Combinatorics.SecondMomentMethod.dependentPairSum]
    calc ∑ i, ∑ i', (if G.Adj i i' then μ.real (B i ∩ B i') else 0)
        ≤ ∑ i : Fin M × Fin M × Fin (N + 1 - L), ∑ i', (if r i i' then e₁ else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h1 h2 h2
          · exact (measureReal_mono Set.inter_subset_left).trans (hB_le i)
          · exfalso
            obtain ⟨-, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h1
            rcases h with h | h
            · exact h2 h
            · exact h2 (hr i i' h)
          · exact (Real.exp_pos _).le
          · exact le_rfl
      _ ≤ ∑ _i : Fin M × Fin M × Fin (N + 1 - L), 4 * M * (2 * L) * e₁ :=
          Finset.sum_le_sum fun i _ => hrow' i
      _ = (M * M * (N + 1 - L) : ℕ) * (4 * M * (2 * L) * e₁) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * M ^ 2 * N : ℝ) * (4 * M * (2 * L) * e₁) := by
          gcongr
          have : M * M * (N + 1 - L) ≤ 2 * M ^ 2 * N := by
            calc M * M * (N + 1 - L) ≤ M * M * (2 * N) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = 2 * M ^ 2 * N := by ring
          exact_mod_cast this
      _ = _ := by ring
  -- the flanks of a repeat
  let Bad : Fin M × Fin M × Fin (N + 1 - L) → Set (Fin M → Fin N → A) := fun i =>
    if valid i then
      {X | ∀ t : Fin N, 0 ≤ t.val → t.val < 0 + i.2.2.val → X i.1 t = X i.2.1 t} ∪
        {X | ∀ t : Fin N, i.2.2.val + L ≤ t.val → t.val < i.2.2.val + L + (N - (i.2.2.val + L)) →
          X i.1 t = X i.2.1 t}
    else ∅
  have hBad : ∀ i, μ.real (Bad i) ≤ 2 * Real.exp (-(Fl * a)) := by
    rintro ⟨k₁, k₂, j⟩
    by_cases hv : valid (k₁, k₂, j)
    · have hv' : k₁ ≠ k₂ ∧ a ≤ j.val ∧ j.val + L + a ≤ N := hv
      obtain ⟨hk, ha, hb⟩ := hv'
      simp only [Bad, hv, ↓reduceIte]
      refine (measureReal_union_le _ _).trans ?_
      rw [measureReal_agree_interval p hv.1 0 j.val (by omega),
        measureReal_agree_interval p hv.1 (j.val + L) (N - (j.val + L)) (by omega)]
      have hc := coll_bounds hFl (hF k₁ k₂)
      have h1 : (∑ a, (p k₁ a).toReal * (p k₂ a).toReal) ^ j.val ≤ Real.exp (-(Fl * a)) := by
        calc _ ≤ Real.exp (-Fl) ^ j.val := pow_le_pow_left₀ (coll_nonneg _ _) hc.2 _
          _ = Real.exp (-(Fl * j.val)) := exp_neg_pow _ _
          _ ≤ _ := Real.exp_le_exp.2 (by
              have : (a : ℝ) ≤ j.val := by exact_mod_cast ha
              nlinarith)
      have h2 : (∑ a, (p k₁ a).toReal * (p k₂ a).toReal) ^ (N - (j.val + L)) ≤
          Real.exp (-(Fl * a)) := by
        calc _ ≤ Real.exp (-Fl) ^ (N - (j.val + L)) := pow_le_pow_left₀ (coll_nonneg _ _) hc.2 _
          _ = Real.exp (-(Fl * (N - (j.val + L) : ℕ))) := exp_neg_pow _ _
          _ ≤ _ := Real.exp_le_exp.2 (by
              have : (a : ℝ) ≤ (N - (j.val + L) : ℕ) := by
                exact_mod_cast (show a ≤ N - (j.val + L) by omega)
              nlinarith)
      linarith
    · simp only [Bad, hv, ↓reduceIte, measureReal_empty]
      positivity
  have hsub : {X : Fin M → Fin N → A | IsIdentifiable L X} ⊆
      {X | ∀ i, X ∉ B i} ∪ ⋃ i, Bad i := by
    intro X hX
    by_cases h : ∀ i, X ∉ B i
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨⟨k₁, k₂, j⟩, hXB⟩ := h
      by_cases hv : valid (k₁, k₂, j)
      · refine Set.mem_iUnion.2 ⟨(k₁, k₂, j), ?_⟩
        simp only [B, hv, ↓reduceIte, Set.mem_ofPred_eq] at hXB
        simp only [Bad, hv, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨ta, -, hta, hXa⟩, ⟨tb, htb, -, hXb⟩⟩ := hcon
        refine not_isIdentifiable_of_swap hv.1 j.val ?_ ⟨ta, by omega, hXa⟩ ⟨tb, htb, hXb⟩ hX
        intro t h1 h2
        have hjl := j.isLt
        have e := congrFun hXB ⟨t.val - j.val, by omega⟩
        simp only [factorAt] at e
        have et : (⟨j.val + (t.val - j.val), by omega⟩ : Fin N) = t :=
          Fin.ext (by change j.val + (t.val - j.val) = t.val; omega)
        rw [et] at e
        exact e
      · simp [B, hv] at hXB
  have hsm := MathlibExt.Probability.Combinatorics.SecondMomentMethod.measureReal_forall_not_mem_le
    (μ := μ) B hBm G hind (lt_of_lt_of_le hE₀ hE)
  set E := MathlibExt.Probability.Combinatorics.SecondMomentMethod.expectedCount μ B
  set Δ := MathlibExt.Probability.Combinatorics.SecondMomentMethod.dependentPairSum μ B G
  set E₀ := (M : ℝ) ^ 2 / 2 * D * e₂
  have hΔ0 : 0 ≤ Δ := by
    simp only [Δ, MathlibExt.Probability.Combinatorics.SecondMomentMethod.dependentPairSum]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => ?_
    split_ifs
    · exact measureReal_nonneg
    · exact le_rfl
  have hratio : (E + Δ) / E ^ 2 ≤ 1 / E₀ + 16 * (M : ℝ) ^ 3 * N * L * e₁ / E₀ ^ 2 := by
    have hEpos : 0 < E := lt_of_lt_of_le hE₀ hE
    rw [add_div, show E / E ^ 2 = 1 / E by field_simp]
    gcongr
  calc μ.real {X | IsIdentifiable L X}
      ≤ μ.real ({X | ∀ i, X ∉ B i} ∪ ⋃ i, Bad i) := measureReal_mono hsub
    _ ≤ μ.real {X | ∀ i, X ∉ B i} + μ.real (⋃ i, Bad i) := measureReal_union_le _ _
    _ ≤ (E + Δ) / E ^ 2 + ∑ i, μ.real (Bad i) := by
        gcongr
        exact measureReal_iUnion_fintype_le Bad
    _ ≤ (1 / E₀ + 16 * (M : ℝ) ^ 3 * N * L * e₁ / E₀ ^ 2) +
          ∑ _i : Fin M × Fin M × Fin (N + 1 - L), 2 * Real.exp (-(Fl * a)) := by
        gcongr with i
        exact hBad i
    _ ≤ (1 / E₀ + 16 * (M : ℝ) ^ 3 * N * L * e₁ / E₀ ^ 2) +
          4 * (M : ℝ) ^ 2 * N * Real.exp (-(Fl * a)) := by
        gcongr
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        have : M * M * (N + 1 - L) ≤ 2 * M ^ 2 * N := by
          calc M * M * (N + 1 - L) ≤ M * M * (2 * N) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * M ^ 2 * N := by ring
        have h' : ((M * M * (N + 1 - L) : ℕ) : ℝ) ≤ 2 * M ^ 2 * N := by exact_mod_cast this
        have he : 0 ≤ Real.exp (-(Fl * a)) := (Real.exp_pos _).le
        push_cast at h' ⊢
        nlinarith
    _ = _ := by ring

private lemma bound_first {m nn l y ε' Fu δ η : ℝ} (hη : η = (1 - δ) / 4) (hη0 : 0 < η)
    (hm : 2 ≤ m) (hmn : m * nn = Real.exp y) (hl1 : Fu * l ≤ (1 - ε') * y)
    (hpos : 0 < m ^ 2 / 2 * ((1 - δ) / 2 * nn) * Real.exp (-(Fu * l))) :
    1 / (m ^ 2 / 2 * ((1 - δ) / 2 * nn) * Real.exp (-(Fu * l))) ≤ Real.exp (-(ε' * y)) / η := by
  rw [div_le_div_iff₀ hpos hη0]
  have hkey : 1 ≤ m * nn * (Real.exp (-(Fu * l)) * Real.exp (-(ε' * y))) := by
    rw [hmn, ← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hE : Real.exp (-(ε' * y)) * (m ^ 2 / 2 * ((1 - δ) / 2 * nn) * Real.exp (-(Fu * l))) =
      η * (m * (m * nn * (Real.exp (-(Fu * l)) * Real.exp (-(ε' * y))))) := by
    rw [hη]
    ring
  rw [hE, one_mul]
  exact le_mul_of_one_le_right hη0.le (one_le_mul_of_one_le_of_one_le (by linarith) hkey)

private lemma bound_second {m nn l y ε' Fu Fl δ η K : ℝ} (hη : η = (1 - δ) / 4)
    (hK : K = 16 / (η ^ 2 * Fu)) (h1δ : 1 - δ ≠ 0) (hFu : 0 < Fu) (hm : 0 ≤ m) (hnn : 0 ≤ nn)
    (hl0 : 0 ≤ l) (hmn : m * nn = Real.exp y) (hl2 : (2 * Fu - Fl) * l ≤ (1 - ε') * y)
    (hl3 : l ≤ y / Fu) (hpos : 0 < m ^ 2 / 2 * ((1 - δ) / 2 * nn) * Real.exp (-(Fu * l))) :
    16 * m ^ 3 * nn * l * Real.exp (-(Fl * l)) /
        (m ^ 2 / 2 * ((1 - δ) / 2 * nn) * Real.exp (-(Fu * l))) ^ 2 ≤
      K * y * Real.exp (-(ε' * y)) := by
  rw [div_le_iff₀ (pow_pos hpos 2)]
  have key : Real.exp (-(Fl * l)) ≤ m * nn * Real.exp (-(ε' * y)) * Real.exp (-(Fu * l)) ^ 2 := by
    rw [hmn, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hFune : Fu ≠ 0 := hFu.ne'
  have hR : K * y * Real.exp (-(ε' * y)) *
      (m ^ 2 / 2 * ((1 - δ) / 2 * nn) * Real.exp (-(Fu * l))) ^ 2 =
      16 / Fu * y * (m ^ 4 * nn ^ 2 * Real.exp (-(ε' * y)) * Real.exp (-(Fu * l)) ^ 2) := by
    rw [hK, hη]
    field_simp
    ring
  rw [hR]
  have hW0 : 0 ≤ m ^ 4 * nn ^ 2 * Real.exp (-(ε' * y)) * Real.exp (-(Fu * l)) ^ 2 := by
    positivity
  calc 16 * m ^ 3 * nn * l * Real.exp (-(Fl * l))
      ≤ 16 * m ^ 3 * nn * l * (m * nn * Real.exp (-(ε' * y)) * Real.exp (-(Fu * l)) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 16 * l * (m ^ 4 * nn ^ 2 * Real.exp (-(ε' * y)) * Real.exp (-(Fu * l)) ^ 2) := by ring
    _ ≤ 16 * (y / Fu) * (m ^ 4 * nn ^ 2 * Real.exp (-(ε' * y)) * Real.exp (-(Fu * l)) ^ 2) := by
        gcongr
    _ = _ := by ring

private lemma bound_third {m nn a Fl η : ℝ} (hm : 0 < m) (hnn : 0 < nn) (hFl : 0 < Fl)
    (ha : η * nn - 1 < a) :
    4 * m ^ 2 * nn * Real.exp (-(Fl * a)) ≤
      4 * Real.exp Fl * Real.exp (2 * Real.log m + Real.log nn - Fl * η * nn) := by
  have hgeq : Real.exp (2 * Real.log m + Real.log nn - Fl * η * nn) =
      m ^ 2 * nn * Real.exp (-(Fl * η * nn)) := by
    rw [show 2 * Real.log m + Real.log nn - Fl * η * nn =
        (Real.log (m ^ 2) + Real.log nn) + -(Fl * η * nn) by
          rw [Real.log_pow]; push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hnn]
  have hexp : Real.exp (-(Fl * a)) ≤ Real.exp Fl * Real.exp (-(Fl * η * nn)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left ha.le hFl.le
    linarith
  rw [hgeq]
  calc 4 * m ^ 2 * nn * Real.exp (-(Fl * a))
      ≤ 4 * m ^ 2 * nn * (Real.exp Fl * Real.exp (-(Fl * η * nn))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- The bound of the second moment argument at one problem, in terms of `log (M N)`. -/
private lemma measureReal_isIdentifiable_le_exp {M N L : ℕ} (p : Fin M → PMF A)
    {Fl Fu δ ε' C : ℝ} (hFl : 0 < Fl) (hFu : 0 < Fu)
    (hF : ∀ m m', Fl ≤ collisionExponent (p m) (p m') ∧ collisionExponent (p m) (p m') ≤ Fu)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hδ1 : δ < 1) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2) (hC0 : 0 < C)
    (hCu : C * Fu ≤ 1) (hCv : C * (2 * Fu - Fl) ≤ 1) (hLδ : (L : ℝ) ≤ δ * N)
    (hthr : (L : ℝ) ≤ C * (1 - ε') * Real.log (M * N)) :
    (sampleLaw N p).real {X | IsIdentifiable L X} ≤
      Real.exp (-(ε' * Real.log (M * N))) / ((1 - δ) / 4) +
        16 / (((1 - δ) / 4) ^ 2 * Fu) * Real.log (M * N) *
          Real.exp (-(ε' * Real.log (M * N))) +
        4 * Real.exp Fl *
          Real.exp (2 * Real.log M + Real.log N - Fl * ((1 - δ) / 4) * N) := by
  have hFlu : Fl ≤ Fu := by
    have h := hF ⟨0, by omega⟩ ⟨0, by omega⟩
    exact h.1.trans h.2
  have hv : 0 < 2 * Fu - Fl := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hm2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hnn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set y := Real.log (M * N) with hy
  have hmn : (M : ℝ) * N = Real.exp y := (Real.exp_log (by positivity)).symm
  have hy0 : 0 ≤ y := Real.log_nonneg (by nlinarith)
  have hl0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hl1 : Fu * L ≤ (1 - ε') * y := by
    have : 0 ≤ (1 - ε') * y := mul_nonneg (by linarith) hy0
    calc Fu * L ≤ Fu * (C * (1 - ε') * y) := mul_le_mul_of_nonneg_left hthr hFu.le
      _ = (C * Fu) * ((1 - ε') * y) := by ring
      _ ≤ 1 * ((1 - ε') * y) := mul_le_mul_of_nonneg_right hCu this
      _ = _ := one_mul _
  have hl2 : (2 * Fu - Fl) * L ≤ (1 - ε') * y := by
    have : 0 ≤ (1 - ε') * y := mul_nonneg (by linarith) hy0
    calc (2 * Fu - Fl) * L ≤ (2 * Fu - Fl) * (C * (1 - ε') * y) :=
          mul_le_mul_of_nonneg_left hthr hv.le
      _ = (C * (2 * Fu - Fl)) * ((1 - ε') * y) := by ring
      _ ≤ 1 * ((1 - ε') * y) := mul_le_mul_of_nonneg_right hCv this
      _ = _ := one_mul _
  have hl3 : (L : ℝ) ≤ y / Fu := by
    have hC1 : C ≤ 1 / Fu := by
      rw [le_div_iff₀ hFu]
      exact hCu
    calc (L : ℝ) ≤ C * (1 - ε') * y := hthr
      _ ≤ C * 1 * y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0.le) hy0
      _ = C * y := by ring
      _ ≤ 1 / Fu * y := mul_le_mul_of_nonneg_right hC1 hy0
      _ = y / Fu := by ring
  set η := (1 - δ) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have ha1 : (⌊η * N⌋₊ : ℝ) ≤ η * N := Nat.floor_le (by positivity)
  have ha2 : η * N - 1 < ⌊η * N⌋₊ := by
    have := Nat.lt_floor_add_one (η * N)
    linarith
  have hD : 0 < (1 - δ) / 2 * (N : ℝ) := mul_pos (by linarith) (by positivity)
  have hDle : (1 - δ) / 2 * (N : ℝ) ≤ N - L - 2 * ⌊η * N⌋₊ := by
    have : η * (N : ℝ) = (1 - δ) / 4 * N := by rw [hη]
    linarith
  have hfix := measureReal_isIdentifiable_le p hFl hF hM hN hD hDle
  have hpos : 0 < (M : ℝ) ^ 2 / 2 * ((1 - δ) / 2 * N) * Real.exp (-(Fu * L)) :=
    mul_pos (mul_pos (by positivity) hD) (Real.exp_pos _)
  have T1 := bound_first (ε' := ε') hη hη0 hm2 hmn hl1 hpos
  have T2 := bound_second (K := 16 / (η ^ 2 * Fu)) hη rfl h1δ.ne' hFu (by positivity)
    (by positivity) hl0 hmn hl2 hl3 hpos
  have T3 := bound_third (by positivity : (0 : ℝ) < M) (by positivity : (0 : ℝ) < N) hFl ha2
  linarith

public section

/-- **Necessary read length for metagenome identifiability.** Let $(M_n, N_n, L_n, P_n)$ be a
sequence of metagenomic problems: $M_n$ genomes of length $N_n$ with letter laws
`p n : Fin (M n) → PMF A` on a finite alphabet, read length $L_n$, and sample law
`sampleLaw (N n) (p n)`. Suppose that $M_n \ge 2$ for all $n$, that $N_n \to \infty$, that
$\log(M_n)/N_n \to 0$, that there are $F_*, F^* \in (0, \infty)$ with
$F_* \le F(p^m_n, p^{m'}_n) \le F^*$ for all $n$ and all genomes $m, m'$, that there is
$\delta \in (0, 1)$ with $L_n \le \delta N_n$ for all large $n$, and that, with
$C = \min\{1/F^*, 1/(2F^* - F_*)\}$, there is $\epsilon > 0$ such that
$L_n \le C(1-\epsilon)\log(M_n N_n)$ for all large $n$. Then the probability that the sample is
identifiable from its length-$L_n$ reads tends to zero.

Source: Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*,
arXiv:2201.05029 (2022), Theorem 2 (Section 2.3), with the proof of Section 5 (Lemmas 3.4, 3.5
and 5.1 to 5.4). -/
theorem tendsto_measureReal_isIdentifiable_zero {M N L : ℕ → ℕ}
    (p : ∀ n, Fin (M n) → PMF A) (hM : ∀ n, 2 ≤ M n) (hN : Tendsto N atTop atTop)
    (hMN : Tendsto (fun n => Real.log (M n) / N n) atTop (𝓝 0)) {Fl Fu : ℝ} (hFl : 0 < Fl)
    (hFu : 0 < Fu)
    (hF : ∀ n m m', Fl ≤ collisionExponent (p n m) (p n m') ∧
      collisionExponent (p n m) (p n m') ≤ Fu)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hLδ : ∀ᶠ n in atTop, (L n : ℝ) ≤ δ * N n)
    {ε : ℝ} (hε : 0 < ε)
    (hthr : ∀ᶠ n in atTop,
      (L n : ℝ) ≤ min (1 / Fu) (1 / (2 * Fu - Fl)) * (1 - ε) * Real.log (M n * N n)) :
    Tendsto (fun n => (sampleLaw (N n) (p n)).real {X | IsIdentifiable (L n) X}) atTop
      (𝓝 0) := by
  have hFlu : Fl ≤ Fu := by
    have h := hF 0 ⟨0, by have := hM 0; omega⟩ ⟨0, by have := hM 0; omega⟩
    exact h.1.trans h.2
  have hv : 0 < 2 * Fu - Fl := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  set C := min (1 / Fu) (1 / (2 * Fu - Fl)) with hC
  have hC0 : 0 < C := lt_min (by positivity) (by positivity)
  have hCu : C * Fu ≤ 1 := by
    calc C * Fu ≤ 1 / Fu * Fu := mul_le_mul_of_nonneg_right (min_le_left _ _) hFu.le
      _ = 1 := by field_simp
  have hCv : C * (2 * Fu - Fl) ≤ 1 := by
    calc C * (2 * Fu - Fl) ≤ 1 / (2 * Fu - Fl) * (2 * Fu - Fl) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le
      _ = 1 := by field_simp
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  set η := (1 - δ) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set K := 16 / (η ^ 2 * Fu) with hK
  let y : ℕ → ℝ := fun n => Real.log (M n * N n)
  let g : ℕ → ℝ := fun n => 2 * Real.log (M n) + Real.log (N n) - Fl * η * N n
  have hNr : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hy : Tendsto y atTop atTop := by
    have hlogN : Tendsto (fun n => Real.log (N n)) atTop atTop := Real.tendsto_log_atTop.comp hNr
    refine tendsto_atTop_mono' _ ?_ hlogN
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ N n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ M n := by exact_mod_cast (show 1 ≤ M n by have := hM n; omega)
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hf : Tendsto (fun t : ℝ => Real.exp (-(ε' * t)) / η + K * t * Real.exp (-(ε' * t)))
      atTop (𝓝 0) := by
    have t1 : Tendsto (fun t : ℝ => Real.exp (-(ε' * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε'0)
    have t2 : Tendsto (fun t : ℝ => t * Real.exp (-(ε' * t))) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hε'0)).const_mul (1 / ε')
      rw [mul_zero] at h
      refine h.congr fun t => ?_
      simp only [Function.comp_apply, id, pow_one]
      field_simp
    have := (t1.div_const η).add (t2.const_mul K)
    simp only [zero_div, mul_zero, add_zero] at this
    refine this.congr fun t => ?_
    ring
  have hg : Tendsto g atTop atBot := by
    have hlogNN : Tendsto (fun n => Real.log (N n) / N n) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hNr
      refine h.congr fun n => ?_
      simp
    have hbr : Tendsto (fun n => 2 * (Real.log (M n) / N n) + Real.log (N n) / N n - Fl * η)
        atTop (𝓝 (-(Fl * η))) := by
      have := ((hMN.const_mul 2).add hlogNN).sub_const (Fl * η)
      simpa using this
    have hprod := Tendsto.atTop_mul_neg (by nlinarith : -(Fl * η) < 0) hNr hbr
    refine hprod.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hne : (N n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N n := by exact_mod_cast hn
      positivity
    simp only [g]
    calc (N n : ℝ) * (2 * (Real.log (M n) / N n) + Real.log (N n) / N n - Fl * η)
        = 2 * ((N n : ℝ) * (Real.log (M n) / N n)) + (N n : ℝ) * (Real.log (N n) / N n) -
            Fl * η * N n := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
  have hU := (hf.comp hy).add ((Real.tendsto_exp_atBot.comp hg).const_mul (4 * Real.exp Fl))
  simp only [mul_zero, add_zero] at hU
  have hbound : ∀ᶠ n in atTop,
      (sampleLaw (N n) (p n)).real {X | IsIdentifiable (L n) X} ≤
        ((fun t : ℝ => Real.exp (-(ε' * t)) / η + K * t * Real.exp (-(ε' * t))) ∘ y) n +
          4 * Real.exp Fl * (Real.exp ∘ g) n := by
    filter_upwards [hthr, hLδ, hN.eventually_ge_atTop 1] with n hthrn hLn hNn
    have hy0 : 0 ≤ y n := by
      have h1 : (1 : ℝ) ≤ N n := by exact_mod_cast hNn
      have h2 : (1 : ℝ) ≤ M n := by exact_mod_cast (show 1 ≤ M n by have := hM n; omega)
      exact Real.log_nonneg (by nlinarith)
    have hthr' : (L n : ℝ) ≤ C * (1 - ε') * Real.log (M n * N n) := by
      calc (L n : ℝ) ≤ C * (1 - ε) * y n := hthrn
        _ ≤ C * (1 - ε') * y n := by nlinarith [mul_nonneg hC0.le hy0]
    exact measureReal_isIdentifiable_le_exp (p n) hFl hFu (hF n) (hM n) hNn hδ1 hε'0 hε'1 hC0
      hCu hCv hLn hthr'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => measureReal_nonneg) hbound

end

end Domains.Biology.ComputationalBiology.MetagenomeIdentifiability
