/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Optimal coverage for haplotype assembly from a fixed number of mate-pair reads

`fixedObsLaw p n N S` is the law of the read counts when exactly `N` mate-pair reads cover
adjacent SNPs, `FixedSuffices p n N ε` says that some assembler reconstructs every haplotype
with probability at least `1 - ε` from `N` reads, and `IsOptimalFixedCoverage p c` says that
`⌊(c - ε) n log n⌋₊` reads do not suffice while `⌊(c + ε) n log n⌋₊` reads suffice, for every
`0 < ε < 1` and all large `n`. The main result, `optimal_coverage_adjacent_snp_fixedReadCount`,
gives the optimal fixed-count coverage `1 / (1 - exp (-D(1/2 ‖ θ)))` with `θ = 2 p (1 - p)` for
`0 < p < 1`, `p ≠ 1/2`, the coverage `1` at `p = 0` and `p = 1`, and the noiseless threshold
`1` for exactly `⌊c (n - 1) log (n - 1)⌋₊` reads.

## Proof

Write `ρ = 2 √(θ (1 - θ))`; it equals `exp (-D(1/2 ‖ θ))` for `0 < θ < 1`
(`Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage.exp_neg_halfDivergence`) and is
`0` at `θ = 0`.

* Enough reads. The majority-vote assembler errs at a pair only if the reads of that pair
  reporting the wrong parity are at least as many as those reporting the right one. Giving each
  wrong-parity read of the pair the weight `√((1 - θ)/θ)` and each right-parity read its inverse
  (a Chernoff bound), this has probability at most `(1 - (1 - ρ)/(n - 1))ᴺ` under `N`
  independent reads. A union bound over the `n - 1` pairs then gives failure probability at most
  `(n - 1) (1 - (1 - ρ)/(n - 1))ᴺ`, which tends to `0` for `N = ⌊(c + ε) n log n⌋₊` with
  `c = 1 / (1 - ρ)`, and for `N = ⌊c (n - 1) log (n - 1)⌋₊` with `c > 1` and `ρ = 0`.
* Too few reads. Summed over all parity vectors, the success of any assembler is at most that of
  the majority calls, which maximize the likelihood of every sequence of reads. Dropping the
  first of `N + 1` reads shows that this summed success of the majority calls does not decrease
  with `N`. A Poisson number of reads with mean `c' (n - 1) log n`, for a coverage `c'` slightly
  above that of `N` with `c' (1 - ρ) < 1`, is at least `N` with probability at least `1/2` by
  Chebyshev's inequality. So the summed fixed-count success is at most twice the summed Poisson
  success, which the per-pair tie bound of
  `Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage.le_blockLaw_tie` makes
  `o(2 ^ (n - 1))`.

The source treats a Poisson number of reads and remarks that this does not affect the result;
the fixed-count arguments above (the Chernoff bound for exactly `N` reads, the comparison of the
majority calls with any assembler, the monotonicity in `N` and the Chebyshev comparison with a
Poisson number of reads) are derived here.

## References

* G. M. Kamath, E. Şaşoğlu and D. Tse, *Optimal haplotype assembly from high-throughput
  mate-pair reads*, 2015 IEEE International Symposium on Information Theory, pp. 914–918,
  https://doi.org/10.1109/ISIT.2015.7282588; arXiv:1502.01975 v1, Section II (noiseless reads
  and the coupon-collector threshold for `c (n - 1) log (n - 1)` reads) and Section III
  (Eqs. (1)–(9), Theorem 3.1 and its proof, and the remark that a Poisson number of reads does
  not affect the result), pp. 3–4.
-/

@[expose] public section

namespace WantedExt.Biology.HaplotypeAssemblyCoverageWanted

open MeasureTheory Filter Finset
open Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

/-- The observation from exactly `N` independent mate-pair reads with allele-error
probability `p`, each with law `readLaw p S`, a probability law for `2 ≤ n` and `0 ≤ p ≤ 1`
(`readLaw_isProbabilityMeasure`): the pair index is uniform, the homologue is a fair coin, and
the two calls err independently.

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Sections II and III. -/
noncomputable def fixedObsLaw (p : ℝ) (n N : ℕ) (S : Fin n → Bool) :
    Measure (Observation n) :=
  (Measure.pi fun _ : Fin N => readLaw p S).map
    fun (x : Fin N → Read n) i ab => #{j | x j = (i, ab)}

/-- For allele-error probability `p` on `n` SNPs, some single assembler reconstructs every
haplotype up to swapping homologues with probability at least `1 - ε` from exactly `N` reads.

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Section III. -/
def FixedSuffices (p : ℝ) (n N : ℕ) (ε : ℝ) : Prop :=
  ∃ est : Observation n → Fin n → Bool, ∀ S : Fin n → Bool,
    1 - ε ≤ (fixedObsLaw p n N S).real {ω | parity (est ω) = parity S}

/-- The integer read count `⌊c m log m⌋₊`; rounding changes the count by less than one when
`c ≥ 0` and `2 ≤ m` (`Nat.floor_le` and `Nat.lt_floor_add_one`).

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Sections II and III. -/
noncomputable def fixedReadCount (c : ℝ) (m : ℕ) : ℕ :=
  Nat.floor (c * (m : ℝ) * Real.log m)

/-- Optimal coverage for allele-error probability `p` with exactly `⌊(c ± ε) n log n⌋₊` reads:
for every `0 < ε < 1`, eventually the lower count is insufficient and the upper count is
sufficient, with success probability at least `1 - ε`. This uses a
fixed count, whereas `IsOptimalCoverage` uses a Poisson count of mean `c (n - 1) log n`.

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Section III. -/
def IsOptimalFixedCoverage (p c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∀ᶠ n in atTop, ¬ FixedSuffices p n (fixedReadCount (c - ε) n) ε) ∧
      ∀ᶠ n in atTop, FixedSuffices p n (fixedReadCount (c + ε) n) ε


section Proof

open ProbabilityTheory Real
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem readLaw_singleton' (p : ℝ) (S : Fin n → Bool) (r : Read n) :
    readLaw p S {r} = ENNReal.ofReal (readProb p S r) := by
  rw [readLaw, Measure.sum_smul_dirac_singleton]

private theorem theta_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ theta p := by
  unfold theta
  have : 0 ≤ 1 - p := by linarith
  positivity

private theorem theta_le_half' (p : ℝ) : theta p ≤ 1 / 2 := by
  unfold theta
  nlinarith [sq_nonneg (2 * p - 1)]

private theorem readProb_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Fin n → Bool)
    (r : Read n) : 0 ≤ readProb p S r := by
  obtain ⟨i, a, b⟩ := r
  rw [readProb_eq]
  have h0 := theta_nonneg' hp0 hp1
  have h1 := theta_le_half' p
  refine mul_nonneg (by positivity) ?_
  split_ifs <;> linarith

/-- The histogram of a finite sequence of reads. -/
private def hist (N : ℕ) (x : Fin N → Read n) : Observation n := fun i ab => #{j | x j = (i, ab)}

/-- The weight of a finite sequence of reads. -/
private noncomputable def seqWeight (p : ℝ) (S : Fin n → Bool) {N : ℕ} (x : Fin N → Read n) : ℝ :=
  ∏ j, readProb p S (x j)

private theorem seqWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Fin n → Bool) {N : ℕ}
    (x : Fin N → Read n) : 0 ≤ seqWeight p S x :=
  Finset.prod_nonneg fun j _ => readProb_nonneg' hp0 hp1 S (x j)

private theorem fixedObsLaw_real_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Fin n → Bool) (N : ℕ)
    (Q : Observation n → Prop) [DecidablePred Q] :
    (fixedObsLaw p n N S).real {ω | Q ω} =
      ∑ x : Fin N → Read n with Q (hist N x), seqWeight p S x := by
  rw [measureReal_def, fixedObsLaw,
    Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  have hpre : (fun (x : Fin N → Read n) i ab => #{j | x j = (i, ab)}) ⁻¹' {ω | Q ω} =
      ↑(Finset.univ.filter fun x => Q (hist N x)) := by
    ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_preimage]
    exact Iff.rfl
  rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum (fun x _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [readLaw_singleton', ENNReal.toReal_ofReal (readProb_nonneg' hp0 hp1 S _)]

/-- Reads of pair `i` reporting parity `d`, counted in a sequence. -/
private theorem parityCount_hist (N : ℕ) (x : Fin N → Read n) (i : Fin (n - 1)) (d : Bool) :
    parityCount (hist N x i) d = #{j | (x j).1 = i ∧ xor (x j).2.1 (x j).2.2 = d} := by
  classical
  unfold parityCount hist
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => (x j).2)
    (t := Finset.univ.filter fun ab : Bool × Bool => xor ab.1 ab.2 = d)]
  · refine Finset.sum_congr rfl fun ab hab => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [h]
      exact ⟨⟨rfl, hab⟩, rfl⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact Prod.ext h1 h2
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    exact hj.2

/-- Weights used in the Chernoff bound for pair `i`: `b` on reads of pair `i` with parity `L`,
`a` on reads of pair `i` with the other parity, and `1` on reads of other pairs. -/
private noncomputable def cf (i : Fin (n - 1)) (L : Bool) (a b : ℝ) (r : Read n) : ℝ :=
  if r.1 = i then (if xor r.2.1 r.2.2 = L then b else a) else 1

private theorem cf_nonneg (i : Fin (n - 1)) (L : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r : Read n) :
    0 ≤ cf i L a b r := by
  unfold cf
  split_ifs <;> linarith

private theorem prod_cf (N : ℕ) (x : Fin N → Read n) (i : Fin (n - 1)) (L : Bool) (a b : ℝ) :
    ∏ j, cf i L a b (x j) =
      a ^ parityCount (hist N x i) (!L) * b ^ parityCount (hist N x i) L := by
  have h : ∀ r : Read n, cf i L a b r =
      a ^ (if r.1 = i ∧ xor r.2.1 r.2.2 = !L then 1 else 0) *
        b ^ (if r.1 = i ∧ xor r.2.1 r.2.2 = L then 1 else 0) := by
    intro r
    unfold cf
    by_cases h1 : r.1 = i
    · simp only [h1, true_and]
      cases xor r.2.1 r.2.2 <;> cases L <;> simp
    · simp [h1]
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, parityCount_hist,
    Finset.card_filter]

private theorem sum_seq_prod (N : ℕ) (g : Read n → ℝ) :
    ∑ x : Fin N → Read n, ∏ j, g (x j) = (∑ r, g r) ^ N := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin N => Finset.univ)
    (fun _ r => g r), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_readProb_cf {p : ℝ} (hn : 2 ≤ n) (S : Fin n → Bool) (i : Fin (n - 1))
    (a b : ℝ) :
    ∑ r, readProb p S r * cf i (parity S i) a b r =
      1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - ((1 - theta p) * b + theta p * a)) := by
  set m : ℝ := ((n - 1 : ℕ) : ℝ) with hm
  have hm0 : m ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    rw [hm]
    positivity
  have key : ∀ k : Fin (n - 1),
      ∑ ab : Bool × Bool, readProb p S (k, ab) * cf i (parity S i) a b (k, ab) =
      m⁻¹ + (if k = i then m⁻¹ * ((1 - theta p) * b + theta p * a) - m⁻¹ else 0) := by
    intro k
    rw [Fintype.sum_prod_type]
    simp only [readProb_eq, cf, Fintype.sum_bool]
    by_cases hk : k = i
    · subst hk
      cases parity S k <;> simp <;> ring
    · simp only [hk]
      cases parity S k <;> simp <;> ring
  rw [Fintype.sum_prod_type]
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← hm]
  field_simp
  ring

private theorem fail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (S : Fin n → Bool) (N : ℕ)
    (i : Fin (n - 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ∀ x : Fin N → Read n,
      parityCount (hist N x i) (parity S i) ≤ parityCount (hist N x i) (!parity S i) →
        0 < seqWeight p S x →
          1 ≤ a ^ parityCount (hist N x i) (!parity S i) *
            b ^ parityCount (hist N x i) (parity S i)) :
    ∑ x : Fin N → Read n with
        parityCount (hist N x i) (parity S i) ≤ parityCount (hist N x i) (!parity S i),
        seqWeight p S x ≤
      (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - ((1 - theta p) * b + theta p * a))) ^ N := by
  calc _ ≤ ∑ x : Fin N → Read n with
        parityCount (hist N x i) (parity S i) ≤ parityCount (hist N x i) (!parity S i),
        seqWeight p S x * ∏ j, cf i (parity S i) a b (x j) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [prod_cf]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases (seqWeight_nonneg hp0 hp1 S x).eq_or_lt with h | h
        · rw [← h]
          simp
        · have := hab x hx h
          nlinarith
    _ ≤ ∑ x : Fin N → Read n, seqWeight p S x * ∏ j, cf i (parity S i) a b (x j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
        exact mul_nonneg (seqWeight_nonneg hp0 hp1 S x)
          (Finset.prod_nonneg fun j _ => cf_nonneg i _ ha hb _)
    _ = (∑ r, readProb p S r * cf i (parity S i) a b r) ^ N := by
        simp_rw [seqWeight, ← Finset.prod_mul_distrib]
        exact sum_seq_prod N fun r => readProb p S r * cf i (parity S i) a b r
    _ = _ := by rw [sum_readProb_cf hn]

private theorem sum_readProb' {p : ℝ} (hn : 2 ≤ n) (S : Fin n → Bool) :
    ∑ r, readProb p S r = 1 := by
  have h := sum_readProb_cf (p := p) hn S ⟨0, by omega⟩ 1 1
  have h1 : ∀ r : Read n, cf ⟨0, by omega⟩ (parity S ⟨0, by omega⟩) 1 1 r = 1 := by
    intro r
    unfold cf
    split_ifs <;> rfl
  simp only [h1, mul_one] at h
  rw [h]
  ring

private theorem sum_seqWeight {p : ℝ} (hn : 2 ≤ n) (S : Fin n → Bool) (N : ℕ) :
    ∑ x : Fin N → Read n, seqWeight p S x = 1 := by
  simp_rw [seqWeight]
  rw [sum_seq_prod, sum_readProb' hn, one_pow]

/-- The Bhattacharyya coefficient `2 √(θ (1 - θ))` of the parity of one read. -/
private noncomputable def rho (p : ℝ) : ℝ := 2 * √(theta p * (1 - theta p))

private theorem fail_le_rho {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (S : Fin n → Bool)
    (N : ℕ)
    (i : Fin (n - 1)) :
    ∑ x : Fin N → Read n with
        parityCount (hist N x i) (parity S i) ≤ parityCount (hist N x i) (!parity S i),
        seqWeight p S x ≤ (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - rho p)) ^ N := by
  have ht0 := theta_nonneg' hp0 hp1
  have ht1 := theta_le_half' p
  rcases ht0.eq_or_lt with h0 | h0
  · -- no read has the wrong parity
    have h := fail_le hp0 hp1 hn S N i (a := 1) (b := 0) zero_le_one le_rfl ?_
    · rw [rho, ← h0] at *
      simpa using h
    intro x hx hw
    have hW : parityCount (hist N x i) (!parity S i) = 0 := by
      rw [parityCount_hist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j - ⟨hj1, hj2⟩
      have hpos : 0 < readProb p S (x j) := by
        rcases (readProb_nonneg' hp0 hp1 S (x j)).eq_or_lt with h | h
        · exfalso
          have : seqWeight p S x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h.symm
          linarith
        · exact h
      have hxj : x j = ((x j).1, (x j).2.1, (x j).2.2) := rfl
      rw [hxj, readProb_eq, hj1] at hpos
      split_ifs at hpos with hc
      · rw [hj2] at hc
        cases h : parity S i <;> simp [h] at hc
      · rw [← h0] at hpos
        simp at hpos
    rw [hW] at hx ⊢
    rw [Nat.le_zero.1 hx]
    simp
  · set s := √(theta p * (1 - theta p)) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
    have hsq : s ^ 2 = theta p * (1 - theta p) := Real.sq_sqrt (by nlinarith)
    have hτ : 1 ≤ s / theta p := by
      rw [le_div_iff₀ h0, one_mul, hs, Real.le_sqrt h0.le (by nlinarith)]
      nlinarith
    have h := fail_le hp0 hp1 hn S N i (a := s / theta p) (b := (s / theta p)⁻¹)
      (by positivity) (by positivity) ?_
    · have heq : (1 - theta p) * (s / theta p)⁻¹ + theta p * (s / theta p) = rho p := by
        rw [rho, ← hs, inv_div]
        field_simp
        nlinarith [hsq]
      rw [heq] at h
      exact h
    intro x hx _
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos (by positivity) _)]
    exact pow_le_pow_right₀ hτ hx

private theorem majority_success {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (S : Fin n → Bool)
    (N : ℕ) :
    1 - ((n - 1 : ℕ) : ℝ) * (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - rho p)) ^ N ≤
      (fixedObsLaw p n N S).real {ω | parity (majorityAssembly ω) = parity S} := by
  classical
  rw [fixedObsLaw_real_eq hp0 hp1]
  set fail : Fin (n - 1) → (Fin N → Read n) → Prop := fun i x =>
    parityCount (hist N x i) (parity S i) ≤ parityCount (hist N x i) (!parity S i) with hfail
  have hcover : ∀ x : Fin N → Read n, ¬ parity (majorityAssembly (hist N x)) = parity S →
      ∃ i, fail i x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    apply hx
    rw [majorityAssembly, parity_ofParities]
    funext i
    have hi := hcon i
    simp only [hfail, not_le] at hi
    unfold majorityParity
    cases h : parity S i <;> rw [h] at hi <;> simp at hi ⊢ <;> omega
  have htot := sum_seqWeight (p := p) hn S N
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N → Read n)))
    (p := fun x => parity (majorityAssembly (hist N x)) = parity S) (f := seqWeight p S)] at htot
  have hbad : ∑ x : Fin N → Read n with ¬ parity (majorityAssembly (hist N x)) = parity S,
      seqWeight p S x ≤ ∑ i, ∑ x : Fin N → Read n with fail i x, seqWeight p S x := by
    calc _ ≤ ∑ x : Fin N → Read n with ¬ parity (majorityAssembly (hist N x)) = parity S,
          ∑ i, (if fail i x then seqWeight p S x else 0) := by
          refine Finset.sum_le_sum fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hcover x hx
          calc seqWeight p S x = (if fail i x then seqWeight p S x else 0) := by
                simp only [hi, ite_true]
            _ ≤ ∑ i, (if fail i x then seqWeight p S x else 0) :=
              Finset.single_le_sum (f := fun i => if fail i x then seqWeight p S x else 0)
                (fun i _ => by split_ifs <;> simp [seqWeight_nonneg hp0 hp1 S x])
                (Finset.mem_univ i)
      _ ≤ ∑ x : Fin N → Read n, ∑ i, (if fail i x then seqWeight p S x else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            Finset.sum_nonneg fun i _ => by split_ifs <;> simp [seqWeight_nonneg hp0 hp1 S x]
      _ = ∑ i, ∑ x : Fin N → Read n with fail i x, seqWeight p S x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
  have hfail_le : ∀ i, ∑ x : Fin N → Read n with fail i x, seqWeight p S x ≤
      (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - rho p)) ^ N := fun i => fail_le_rho hp0 hp1 hn S N i
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hfail_le i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private theorem fixedSuffices_of_le {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (N : ℕ)
    (h : ((n - 1 : ℕ) : ℝ) * (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - rho p)) ^ N ≤ ε) :
    FixedSuffices p n N ε :=
  ⟨majorityAssembly, fun S => le_trans (by linarith) (majority_success hp0 hp1 hn S N)⟩

private theorem one_sub_pow_le_exp {q : ℝ} (hq1 : q ≤ 1) (N : ℕ) :
    (1 - q) ^ N ≤ Real.exp (-(q * N)) := by
  calc (1 - q) ^ N ≤ (Real.exp (-q)) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) N
    _ = Real.exp (-(q * N)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Achievability asymptotics with `n` SNPs and `⌊c n log n⌋₊` reads. -/
private theorem eventually_bound_le {ρ c δ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hc : 1 + δ ≤ c * (1 - ρ)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) *
      (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - ρ)) ^ (⌊c * (n : ℝ) * Real.log n⌋₊) ≤ ε := by
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => Real.exp (1 - δ * Real.log n)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => δ * Real.log n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hδ).2 hlog
    have h2 : Tendsto (fun n : ℕ => 1 - δ * Real.log n) atTop atBot :=
      (tendsto_atBot_add_const_left atTop 1 (tendsto_neg_atTop_atBot.comp h1)).congr fun n => by
        simp only [Function.comp_apply]
        ring
    exact Real.tendsto_exp_atBot.comp h2
  filter_upwards [hexp.eventually (ge_mem_nhds hε), eventually_ge_atTop 2] with n hn hn2
  set m : ℝ := ((n - 1 : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := by
    have : 1 ≤ n - 1 := by omega
    rw [hm]
    exact_mod_cast this
  have hmn : m ≤ n := by rw [hm]; exact_mod_cast Nat.sub_le n 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set q := m⁻¹ * (1 - ρ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, inv_mul_le_iff₀ (by linarith)]
    linarith
  set N := ⌊c * (n : ℝ) * Real.log n⌋₊ with hN
  have hNlb : c * (n : ℝ) * Real.log n - 1 ≤ N := by
    have := Nat.lt_floor_add_one (c * (n : ℝ) * Real.log n)
    linarith
  have hqN : (1 + δ) * Real.log n - 1 ≤ q * N := by
    have h1 : q * (c * (n : ℝ) * Real.log n - 1) ≤ q * N := mul_le_mul_of_nonneg_left hNlb hq0
    have h2 : (1 + δ) * Real.log n ≤ q * (c * (n : ℝ) * Real.log n) := by
      rw [hq]
      have : (1 + δ) * Real.log n ≤ c * (1 - ρ) * Real.log n := mul_le_mul_of_nonneg_right hc hlogn
      have h3 : c * (1 - ρ) * Real.log n * m ≤ c * (1 - ρ) * Real.log n * n :=
        mul_le_mul_of_nonneg_left hmn (by nlinarith)
      rw [show m⁻¹ * (1 - ρ) * (c * (n : ℝ) * Real.log n) = c * (1 - ρ) * Real.log n * n / m by
        field_simp]
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  calc m * (1 - q) ^ N ≤ m * Real.exp (-(q * N)) :=
        mul_le_mul_of_nonneg_left (one_sub_pow_le_exp hq1 N) (by linarith)
    _ ≤ n * Real.exp (1 - (1 + δ) * Real.log n) :=
        mul_le_mul hmn (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hn0.le
    _ = Real.exp (1 - δ * Real.log n) := by
        rw [← Real.exp_log hn0, ← Real.exp_add, Real.exp_log hn0]
        ring_nf
    _ ≤ ε := hn

/-- Achievability asymptotics with `n` SNPs and `⌊c (n - 1) log (n - 1)⌋₊` noiseless reads. -/
private theorem eventually_bound_le_sub {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) *
      (1 - ((n - 1 : ℕ) : ℝ)⁻¹ * (1 - 0)) ^
        (⌊c * ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ)⌋₊) ≤ ε := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
  have hexp : Tendsto (fun n : ℕ => Real.exp (1 - (c - 1) * Real.log ((n - 1 : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (c - 1) * Real.log ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by linarith)).2 hlog
    have h2 : Tendsto (fun n : ℕ => 1 - (c - 1) * Real.log ((n - 1 : ℕ) : ℝ)) atTop atBot :=
      (tendsto_atBot_add_const_left atTop 1 (tendsto_neg_atTop_atBot.comp h1)).congr fun n => by
        simp only [Function.comp_apply]
        ring
    exact Real.tendsto_exp_atBot.comp h2
  filter_upwards [hexp.eventually (ge_mem_nhds hε), eventually_ge_atTop 2] with n hn hn2
  set m : ℝ := ((n - 1 : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := by
    have : 1 ≤ n - 1 := by omega
    rw [hm]
    exact_mod_cast this
  have hm0 : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  set q := m⁻¹ * (1 - 0) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, sub_zero, mul_one]
    exact inv_le_one_of_one_le₀ hm1
  set N := ⌊c * m * Real.log m⌋₊ with hN
  have hNlb : c * m * Real.log m - 1 ≤ N := by
    have := Nat.lt_floor_add_one (c * m * Real.log m)
    linarith
  have hqN : c * Real.log m - 1 ≤ q * N := by
    have h1 : q * (c * m * Real.log m - 1) ≤ q * N := mul_le_mul_of_nonneg_left hNlb hq0
    have h2 : q * (c * m * Real.log m - 1) = c * Real.log m - m⁻¹ := by
      rw [hq, sub_zero, mul_one]
      field_simp
    have h3 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    linarith
  calc m * (1 - q) ^ N ≤ m * Real.exp (-(q * N)) :=
        mul_le_mul_of_nonneg_left (one_sub_pow_le_exp hq1 N) (by linarith)
    _ ≤ m * Real.exp (1 - c * Real.log m) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)
    _ = Real.exp (1 - (c - 1) * Real.log m) := by
        rw [← Real.exp_log hm0, ← Real.exp_add, Real.exp_log hm0]
        ring_nf
    _ ≤ ε := hn

/-! ### Part B: the converse -/

/-- Majority calls of all pairs. -/
private def majP (ω : Observation n) : Fin (n - 1) → Bool := fun i => majorityParity (ω i)

private theorem readProb_ofParities (p : ℝ) (L : Fin (n - 1) → Bool) (r : Read n) :
    readProb p (ofParities L) r = ((n - 1 : ℕ) : ℝ)⁻¹ *
      (if xor r.2.1 r.2.2 = L r.1 then (1 - theta p) / 2 else theta p / 2) := by
  obtain ⟨i, a, b⟩ := r
  rw [readProb_eq, parity_ofParities]

/-- The likelihood of an observation under the parities `L`, up to the factor `(n - 1)⁻ᴺ`. -/
private noncomputable def lik (p : ℝ) (L : Fin (n - 1) → Bool) (ω : Observation n) : ℝ :=
  ∏ k, ((1 - theta p) / 2) ^ parityCount (ω k) (L k) * (theta p / 2) ^ parityCount (ω k) (!L k)

private theorem seqWeight_ofParities (p : ℝ) (L : Fin (n - 1) → Bool) {N : ℕ} (x : Fin N → Read n) :
    seqWeight p (ofParities L) x = (((n - 1 : ℕ) : ℝ)⁻¹) ^ N * lik p L (hist N x) := by
  unfold seqWeight
  simp_rw [readProb_ofParities]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h : ∀ r : Read n, (if xor r.2.1 r.2.2 = L r.1 then (1 - theta p) / 2 else theta p / 2) =
      ∏ k, ((1 - theta p) / 2) ^ (if r.1 = k ∧ xor r.2.1 r.2.2 = L k then 1 else 0) *
        (theta p / 2) ^ (if r.1 = k ∧ xor r.2.1 r.2.2 = !L k then 1 else 0) := by
    intro r
    rw [Finset.prod_eq_single r.1]
    · cases xor r.2.1 r.2.2 <;> cases L r.1 <;> simp
    · intro k _ hk
      have : ¬ r.1 = k := fun h => hk h.symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [h]
  rw [Finset.prod_comm]
  unfold lik
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    parityCount_hist, parityCount_hist, Finset.card_filter, Finset.card_filter]

private theorem pow_mul_pow_le' {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) {u v : ℕ} (huv : u ≤ v) :
    A ^ u * B ^ v ≤ A ^ v * B ^ u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  have hA : 0 ≤ A := hB.trans hBA
  rw [pow_add, pow_add]
  have h1 : B ^ d ≤ A ^ d := pow_le_pow_left₀ hB hBA d
  have h2 : 0 ≤ A ^ u * B ^ u := by positivity
  nlinarith

private theorem lik_le_majP {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : Fin (n - 1) → Bool)
    (ω : Observation n) : lik p L ω ≤ lik p (majP ω) ω := by
  have ht0 := theta_nonneg' hp0 hp1
  have ht1 := theta_le_half' p
  refine Finset.prod_le_prod₀
    (fun k _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) fun k _ => ?_
  by_cases hk : L k = majP ω k
  · rw [hk]
  · have hLk : L k = !majP ω k := by
      revert hk
      cases L k <;> cases majP ω k <;> simp
    rw [hLk, Bool.not_not]
    have hle : parityCount (ω k) (!majP ω k) ≤ parityCount (ω k) (majP ω k) := by
      unfold majP majorityParity
      by_cases h : parityCount (ω k) false < parityCount (ω k) true
      · simp only [h, decide_true, Bool.not_true]
        omega
      · simp only [h, decide_false, Bool.not_false]
        omega
    exact pow_mul_pow_le' (by positivity) (by linarith) hle

private theorem bayes_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    (F : (Fin N → Read n) → Fin (n - 1) → Bool) :
    ∑ L, ∑ x : Fin N → Read n with F x = L, seqWeight p (ofParities L) x ≤
      ∑ L, ∑ x : Fin N → Read n with majP (hist N x) = L, seqWeight p (ofParities L) x := by
  have key : ∀ G : (Fin N → Read n) → Fin (n - 1) → Bool,
      ∑ L, ∑ x : Fin N → Read n with G x = L, seqWeight p (ofParities L) x =
        ∑ x, seqWeight p (ofParities (G x)) x := by
    intro G
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [key F, key (fun x => majP (hist N x))]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [seqWeight_ofParities, seqWeight_ofParities]
  exact mul_le_mul_of_nonneg_left (lik_le_majP hp0 hp1 _ _) (by positivity)

private theorem sum_tail {p : ℝ} (hn : 2 ≤ n) (S : Fin n → Bool) (k : ℕ)
    (Q : (Fin k → Read n) → Prop) [DecidablePred Q] :
    ∑ x : Fin (k + 1) → Read n with Q (Fin.tail x), seqWeight p S x =
      ∑ y : Fin k → Read n with Q y, seqWeight p S y := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← (Fin.consEquiv fun _ : Fin (k + 1) => Read n).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.tail_cons]
  simp_rw [seqWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, sum_readProb' hn, one_mul]
  · simp

/-- The Bayes success, summed over the parities, of the majority calls from `N` reads. -/
private noncomputable def bayesA (p : ℝ) (n N : ℕ) : ℝ :=
  ∑ L : Fin (n - 1) → Bool, ∑ x : Fin N → Read n with majP (hist N x) = L,
    seqWeight p (ofParities L) x

private theorem bayesA_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) : 0 ≤ bayesA p n N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun x _ => seqWeight_nonneg hp0 hp1 _ x

private theorem bayesA_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) :
    Monotone (bayesA p n) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold bayesA
  calc ∑ L : Fin (n - 1) → Bool, ∑ y : Fin k → Read n with majP (hist k y) = L,
        seqWeight p (ofParities L) y
      = ∑ L : Fin (n - 1) → Bool, ∑ x : Fin (k + 1) → Read n with
          majP (hist k (Fin.tail x)) = L, seqWeight p (ofParities L) x :=
        Finset.sum_congr rfl fun L _ => (sum_tail hn _ k (fun y => majP (hist k y) = L)).symm
    _ ≤ _ := bayes_le hp0 hp1 (k + 1) (fun x => majP (hist k (Fin.tail x)))

private theorem bayesA_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    ∑ L, (fixedObsLaw p n N (ofParities L)).real {ω | majP ω = L} = bayesA p n N :=
  Finset.sum_congr rfl fun L _ => fixedObsLaw_real_eq hp0 hp1 _ N (fun ω => majP ω = L)

private theorem isFiniteMeasure_fixedObsLaw (p : ℝ) (n N : ℕ) (S : Fin n → Bool) :
    IsFiniteMeasure (fixedObsLaw p n N S) := by
  unfold fixedObsLaw
  infer_instance

private theorem bayesA_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (c : ℝ) (N : ℕ) :
    bayesA p n N * (poissonMeasure (readRate c n)).real {k | N ≤ k} ≤
      ∑ L, (parityLaw p c n L).real {ω | majP ω = L} := by
  set P := poissonMeasure (readRate c n) with hP
  have hL : ∀ L : Fin (n - 1) → Bool, parityLaw p c n L {ω | majP ω = L} =
      ∫⁻ k, fixedObsLaw p n k (ofParities L) {ω | majP ω = L} ∂P := by
    intro L
    have h := obsLaw_eq_parityLaw hp0 hp1 c hn (ofParities L)
    rw [parity_ofParities] at h
    rw [← h, obsLaw, Measure.bind_apply (Set.to_countable _).measurableSet
      (measurable_of_countable _).aemeasurable]
    rfl
  have hsum : ∑ L, parityLaw p c n L {ω | majP ω = L} =
      ∫⁻ k, ENNReal.ofReal (bayesA p n k) ∂P := by
    simp_rw [hL]
    rw [← lintegral_finsetSum' _ fun L _ => (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun k => ?_
    rw [← bayesA_eq hp0 hp1 k, ENNReal.ofReal_sum_of_nonneg fun L _ => measureReal_nonneg]
    refine Finset.sum_congr rfl fun L _ => ?_
    have := isFiniteMeasure_fixedObsLaw p n k (ofParities L)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlow : ENNReal.ofReal (bayesA p n N) * P {k | N ≤ k} ≤
      ∫⁻ k, ENNReal.ofReal (bayesA p n k) ∂P := by
    rw [← lintegral_indicator_const (Set.to_countable _).measurableSet]
    refine lintegral_mono fun k => ?_
    by_cases hk : N ≤ k
    · rw [Set.indicator_of_mem (by exact hk)]
      exact ENNReal.ofReal_le_ofReal (bayesA_mono hp0 hp1 hn hk)
    · rw [Set.indicator_of_notMem (by exact hk)]
      exact bot_le
  rw [← hsum] at hlow
  have hfin : ∑ L, parityLaw p c n L {ω | majP ω = L} ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun L _ => measure_ne_top _ _
  calc bayesA p n N * P.real {k | N ≤ k}
      = (ENNReal.ofReal (bayesA p n N) * P {k | N ≤ k}).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (bayesA_nonneg hp0 hp1 N), measureReal_def]
    _ ≤ (∑ L, parityLaw p c n L {ω | majP ω = L}).toReal := ENNReal.toReal_mono hfin hlow
    _ = ∑ L, (parityLaw p c n L).real {ω | majP ω = L} := by
        rw [ENNReal.toReal_sum fun L _ => measure_ne_top _ _]
        rfl

/-- The tie lower bound of `le_blockLaw_tie`. -/
private noncomputable def tieBound (p c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(perPairRate c n * (1 - 2 * √(theta p * (1 - theta p))))) /
    (Real.exp 4 * (perPairRate c n * √(theta p * (1 - theta p)) + 1))

private theorem sum_parityLaw_majP_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ) :
    ∑ L, (parityLaw p c n L).real {ω | majP ω = L} ≤ (2 - tieBound p c n) ^ (n - 1) := by
  set t := tieBound p c n with ht
  have hq : ∀ b, (blockLaw p c n b).real {x | majorityParity x = b} ≤ if b then 1 - t else 1 := by
    intro b
    cases b
    · simp
    · simp only [ite_true]
      have hsub : {x | majorityParity x = true} ⊆
          {x | parityCount x true = parityCount x (!true)}ᶜ := by
        intro x hx hx'
        change majorityParity x = true at hx
        change parityCount x true = parityCount x (!true) at hx'
        simp [majorityParity] at hx hx'
        omega
      have htie := le_blockLaw_tie hp0 hp1 c n true
      have htie' : t ≤ (blockLaw p c n true).real
          {x | parityCount x true = parityCount x (!true)} :=
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 htie
      calc (blockLaw p c n true).real {x | majorityParity x = true}
          ≤ (blockLaw p c n true).real {x | parityCount x true = parityCount x (!true)}ᶜ :=
            measureReal_mono hsub
        _ = 1 - (blockLaw p c n true).real {x | parityCount x true = parityCount x (!true)} := by
            rw [measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
        _ ≤ 1 - t := by linarith
  have h2 : ∑ L, (parityLaw p c n L).real {ω | majP ω = L} =
      ∏ _i : Fin (n - 1), ∑ b : Bool, (blockLaw p c n b).real {x | majorityParity x = b} := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hset : {ω : Observation n | majP ω = L} =
        {ω | ∀ i, ω i ∈ {x | majorityParity x = L i}} := by
      ext ω
      simp [majP, funext_iff]
    rw [hset, measureReal_def, parityLaw_forall_mem, ENNReal.toReal_prod]
    rfl
  rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg) ?_ _
  rw [Fintype.sum_bool]
  have := hq true
  have := hq false
  simp only [ite_true, Bool.false_eq_true, ite_false] at *
  linarith

/-- The converse at a fixed number of SNPs. -/
private theorem le_of_fixedSuffices {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (c : ℝ)
    (N : ℕ)
    (h : FixedSuffices p n N ε) :
    (1 - ε) * (poissonMeasure (readRate c n)).real {k | N ≤ k} ≤
      (1 - tieBound p c n / 2) ^ (n - 1) := by
  obtain ⟨est, hest⟩ := h
  have hsucc : ∀ L : Fin (n - 1) → Bool, 1 - ε ≤
      ∑ x : Fin N → Read n with parity (est (hist N x)) = L, seqWeight p (ofParities L) x := by
    intro L
    have := hest (ofParities L)
    rwa [parity_ofParities, fixedObsLaw_real_eq hp0 hp1 _ N (fun ω => parity (est ω) = L)] at this
  have hcard : (∑ _L : Fin (n - 1) → Bool, (1 - ε)) = 2 ^ (n - 1) * (1 - ε) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : 2 ^ (n - 1) * (1 - ε) ≤ bayesA p n N := by
    rw [← hcard]
    exact (Finset.sum_le_sum fun L _ => hsucc L).trans (bayes_le hp0 hp1 N _)
  set P := (poissonMeasure (readRate c n)).real {k | N ≤ k} with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have h2 := bayesA_mul_le hp0 hp1 hn c N
  have h3 := sum_parityLaw_majP_le hp0 hp1 c n
  have h4 : 2 ^ (n - 1) * ((1 - ε) * P) ≤ 2 ^ (n - 1) * (1 - tieBound p c n / 2) ^ (n - 1) := by
    rw [← mul_pow, show (2 : ℝ) * (1 - tieBound p c n / 2) = 2 - tieBound p c n by ring]
    nlinarith [mul_le_mul_of_nonneg_right h1 hP0]
  exact le_of_mul_le_mul_left h4 (by positivity)

private theorem half_le_poisson_ge (r : ℝ≥0) (N : ℕ) (hN : (N : ℝ) < r)
    (h : 2 * (r : ℝ) ≤ ((r : ℝ) - N) ^ 2) :
    1 / 2 ≤ (poissonMeasure r).real {k | N ≤ k} := by
  set d : ℝ := (r : ℝ) - N with hd
  have hd0 : 0 < d := by linarith
  have hmem : MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure r)
  have hcheb := meas_ge_le_variance_div_sq hmem hd0
  rw [variance_natCast_poissonMeasure, integral_natCast_poissonMeasure] at hcheb
  have hsub : {k : ℕ | k < N} ⊆ {k : ℕ | d ≤ |(k : ℝ) - r|} := by
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have hlt : (poissonMeasure r).real {k | k < N} ≤ 1 / 2 := by
    have h1 : (poissonMeasure r) {k | k < N} ≤ ENNReal.ofReal (r / d ^ 2) :=
      (measure_mono hsub).trans hcheb
    have h2 : (r : ℝ) / d ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (poissonMeasure r).real {k | k < N} ≤ r / d ^ 2 := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      _ ≤ 1 / 2 := h2
  have hcompl : {k : ℕ | N ≤ k} = {k : ℕ | k < N}ᶜ := by
    ext k
    simp
  rw [hcompl, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
  linarith

private theorem eventually_pow_lt {p c η : ℝ} (hc0 : 0 ≤ c)
    (hcβ : c * (1 - 2 * √(theta p * (1 - theta p))) < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (1 - tieBound p c n / 2) ^ (n - 1) < η := by
  set r := √(theta p * (1 - theta p)) with hr
  set δ := 1 - c * (1 - 2 * r) with hδ
  have hδ0 : 0 < δ := by linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrh : r ≤ 1 / 2 := by
    rw [hr, Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (theta p - 1 / 2)]
  set C := δ ^ 2 / (8 * exp 4 * (c * r + 1)) with hC
  have hC0 : 0 < C := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(hlog.const_mul_atTop hC0).eventually_gt_atTop (-Real.log η),
    hlog.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hn hlogn hn2
  set κ : ℝ := (perPairRate c n : ℝ) with hκ
  set y : ℝ := Real.log n with hy
  have hκ0 : 0 ≤ κ := NNReal.coe_nonneg _
  have hκK : κ ≤ c * y := by
    rw [hκ, perPairRate, Real.coe_toNNReal']
    exact max_le le_rfl (mul_nonneg hc0 (by linarith))
  have hβ0 : 0 ≤ 1 - 2 * r := by linarith
  set t := tieBound p c n with ht
  have htdef : t = exp (-(κ * (1 - 2 * r))) / (exp 4 * (κ * r + 1)) := rfl
  have hN : (n : ℝ) = exp y := (Real.exp_log (by positivity)).symm
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have ht1 : exp (δ * y) / ((n : ℝ) * (exp 4 * ((c * r + 1) * y))) ≤ t := by
    rw [htdef]
    have hnum : exp (-(c * (1 - 2 * r) * y)) ≤ exp (-(κ * (1 - 2 * r))) :=
      exp_le_exp.2 (by nlinarith)
    have hden : exp 4 * (κ * r + 1) ≤ exp 4 * ((c * r + 1) * y) := by
      gcongr
      nlinarith
    have heq : exp (δ * y) / (n : ℝ) = exp (-(c * (1 - 2 * r) * y)) := by
      rw [hN, ← exp_sub]
      congr 1
      rw [hδ]
      ring
    calc exp (δ * y) / ((n : ℝ) * (exp 4 * ((c * r + 1) * y)))
        = exp (-(c * (1 - 2 * r) * y)) / (exp 4 * ((c * r + 1) * y)) := by
          rw [← heq, div_div]
      _ ≤ exp (-(κ * (1 - 2 * r))) / (exp 4 * ((c * r + 1) * y)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ exp (-(κ * (1 - 2 * r))) / (exp 4 * (κ * r + 1)) :=
          div_le_div_of_nonneg_left (exp_pos _).le (by positivity) hden
  have hexp : (δ * y) ^ 2 / 2 ≤ exp (δ * y) := by
    have := Real.pow_div_factorial_le_exp (δ * y) (by positivity) 2
    simpa using this
  have hbig : C * y ≤ ((n : ℝ) - 1) * t / 2 := by
    have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have hy0 : 0 < y := by linarith
    calc C * y = (δ * y) ^ 2 / 2 / (4 * (exp 4 * ((c * r + 1) * y))) := by
          rw [hC]
          field_simp
          ring
      _ ≤ exp (δ * y) / (4 * (exp 4 * ((c * r + 1) * y))) := by gcongr
      _ = (n : ℝ) / 2 * (exp (δ * y) / ((n : ℝ) * (exp 4 * ((c * r + 1) * y)))) / 2 := by
          field_simp
          ring
      _ ≤ ((n : ℝ) - 1) * t / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hn1 ht1 (by positivity) (by linarith))
            (by norm_num)
  have hpow : (1 - t / 2) ^ (n - 1) ≤ exp (-(((n : ℝ) - 1) * t / 2)) := by
    have h1 : 0 ≤ 1 - t / 2 := by
      have : t ≤ 1 := by
        rw [htdef, div_le_one (by positivity)]
        calc exp (-(κ * (1 - 2 * r))) ≤ 1 := by
              rw [exp_le_one_iff]
              nlinarith
          _ ≤ exp 4 * 1 := by rw [mul_one]; exact one_le_exp (by norm_num)
          _ ≤ exp 4 * (κ * r + 1) := by gcongr; nlinarith
      linarith
    calc (1 - t / 2) ^ (n - 1) ≤ exp (-(t / 2)) ^ (n - 1) :=
          pow_le_pow_left₀ h1 (by linarith [Real.add_one_le_exp (-(t / 2))]) _
      _ = exp (-(((n : ℝ) - 1) * t / 2)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one]
          congr 1
          ring
  have hfin : exp (-(((n : ℝ) - 1) * t / 2)) < η := by
    rw [← Real.exp_log hη, exp_lt_exp]
    linarith
  linarith

private theorem readRate_coe {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (readRate c n : ℝ) = c * ((n : ℝ) - 1) * Real.log n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [readRate, Real.coe_toNNReal', Nat.cast_sub hn, Nat.cast_one]
  exact max_eq_left (mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg hn'))

private theorem one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_three]

private theorem rho_nonneg (p : ℝ) : 0 ≤ rho p := by
  unfold rho
  positivity

private theorem rho_zero : rho 0 = 0 := by simp [rho, theta]

private theorem rho_one : rho 1 = 0 := by simp [rho, theta]

private theorem eventually_not_fixedSuffices {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : rho p < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ¬ FixedSuffices p n (fixedReadCount (1 / (1 - rho p) - ε) n) ε := by
  set c := 1 / (1 - rho p) with hc
  have h1ρ : 0 < 1 - rho p := by linarith
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ h1ρ]
    linarith [rho_nonneg p]
  set c' := c - ε / 2 with hc'
  have hc'0 : 0 ≤ c' := by linarith
  have hc'β : c' * (1 - 2 * √(theta p * (1 - theta p))) < 1 := by
    have h2 : 2 * √(theta p * (1 - theta p)) = rho p := rfl
    have h3 : c * (1 - rho p) = 1 := by rw [hc]; field_simp
    rw [h2, hc', sub_mul, h3]
    have : 0 < ε / 2 * (1 - rho p) := by positivity
    linarith
  filter_upwards [eventually_pow_lt hc'0 hc'β (by linarith : 0 < (1 - ε) / 2),
    eventually_ge_atTop 3, eventually_ge_atTop ⌈4 * c' / ε⌉₊,
    eventually_ge_atTop ⌈32 * c' / ε ^ 2⌉₊] with n hpow hn3 hnA hnB
  intro hsuff
  have hn2 : 2 ≤ n := by omega
  have key := le_of_fixedSuffices hp0 hp1 hn2 c' _ hsuff
  set N := fixedReadCount (c - ε) n with hN
  set y := Real.log n with hy
  have hy1 : 1 ≤ y := one_le_log_of_three_le hn3
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnA' : 4 * c' / ε ≤ n := Nat.ceil_le.1 hnA
  have hnB' : 32 * c' / ε ^ 2 ≤ n := Nat.ceil_le.1 hnB
  have hlam : (readRate c' n : ℝ) = c' * ((n : ℝ) - 1) * y := readRate_coe hc'0 (by omega)
  have hNle : (N : ℝ) ≤ (c - ε) * n * y :=
    Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hA : c' ≤ ε * n / 4 := by
    rw [div_le_iff₀ hε0] at hnA'
    linarith
  have hgap : ε / 4 * n * y ≤ (readRate c' n : ℝ) - N := by
    rw [hlam]
    have h1 : c' * ((n : ℝ) - 1) * y - (c - ε) * n * y = (ε / 2 * n - c') * y := by
      rw [hc']
      ring
    have h2 : ε / 4 * n * y ≤ (ε / 2 * n - c') * y := by
      have : ε / 4 * n ≤ ε / 2 * n - c' := by linarith
      nlinarith
    linarith
  have hpos : 0 < ε / 4 * n * y := by positivity
  have hB : 2 * c' ≤ ε ^ 2 / 16 * n := by
    rw [div_le_iff₀ (by positivity)] at hnB'
    linarith
  have hsq : 2 * (readRate c' n : ℝ) ≤ ((readRate c' n : ℝ) - N) ^ 2 := by
    have h1 : 2 * (readRate c' n : ℝ) ≤ 2 * c' * n * y := by
      rw [hlam]
      have : c' * ((n : ℝ) - 1) * y ≤ c' * n * y := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith : (n : ℝ) - 1 ≤ n) hc'0) (by linarith : (0 : ℝ) ≤ y)
        linarith
      linarith
    have h2 : 2 * c' * n * y ≤ (ε / 4 * n * y) ^ 2 := by
      have : 2 * c' * n * y ≤ ε ^ 2 / 16 * n * n * y := by
        have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ n * y)
        nlinarith
      nlinarith
    have h3 : (ε / 4 * n * y) ^ 2 ≤ ((readRate c' n : ℝ) - N) ^ 2 :=
      pow_le_pow_left₀ hpos.le hgap 2
    linarith
  have hP := half_le_poisson_ge (readRate c' n) N (by linarith) hsq
  have h4 : (1 - ε) * (1 / 2) ≤ (1 - ε) * (poissonMeasure (readRate c' n)).real {k | N ≤ k} :=
    mul_le_mul_of_nonneg_left hP (by linarith)
  linarith

private theorem eventually_not_fixedSuffices_zero {c ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ¬ FixedSuffices 0 n (fixedReadCount c (n - 1)) ε := by
  set c' := (1 + c) / 2 with hc'
  have hc'0 : 0 ≤ c' := by linarith
  have hc'β : c' * (1 - 2 * √(theta 0 * (1 - theta 0))) < 1 := by
    simp only [theta]
    norm_num
    linarith
  have hgap0 : 0 < (1 - c) / 2 := by linarith
  filter_upwards [eventually_pow_lt hc'0 hc'β (by linarith : 0 < (1 - ε) / 2),
    eventually_ge_atTop 3, eventually_ge_atTop (⌈8 * c' / ((1 - c) / 2) ^ 2⌉₊ + 1)]
    with n hpow hn3 hnB
  intro hsuff
  have hn2 : 2 ≤ n := by omega
  have key := le_of_fixedSuffices le_rfl zero_le_one hn2 c' _ hsuff
  set N := fixedReadCount c (n - 1) with hN
  set y := Real.log n with hy
  have hy1 : 1 ≤ y := one_le_log_of_three_le hn3
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnB' : 8 * c' / ((1 - c) / 2) ^ 2 ≤ (n : ℝ) - 1 := by
    have : ⌈8 * c' / ((1 - c) / 2) ^ 2⌉₊ ≤ n - 1 := by omega
    rw [← hm]
    exact Nat.ceil_le.1 this
  have hlam : (readRate c' n : ℝ) = c' * ((n : ℝ) - 1) * y := readRate_coe hc'0 (by omega)
  have hlogm : Real.log ((n - 1 : ℕ) : ℝ) ≤ y := by
    rw [hy]
    exact Real.log_le_log (by rw [hm]; linarith) (by rw [hm]; linarith)
  have hlogm0 : 0 ≤ Real.log ((n - 1 : ℕ) : ℝ) := Real.log_nonneg (by rw [hm]; linarith)
  have hNle : (N : ℝ) ≤ c * ((n : ℝ) - 1) * y := by
    have h1 : (N : ℝ) ≤ c * ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) :=
      Nat.floor_le (mul_nonneg (mul_nonneg hc0 (by rw [hm]; linarith)) hlogm0)
    have h2 : c * ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) ≤ c * ((n - 1 : ℕ) : ℝ) * y :=
      mul_le_mul_of_nonneg_left hlogm (mul_nonneg hc0 (by rw [hm]; linarith))
    have h3 : c * ((n - 1 : ℕ) : ℝ) * y = c * ((n : ℝ) - 1) * y := by rw [hm]
    linarith
  have hgap : (1 - c) / 2 * ((n : ℝ) - 1) * y ≤ (readRate c' n : ℝ) - N := by
    rw [hlam]
    have : c' * ((n : ℝ) - 1) * y - c * ((n : ℝ) - 1) * y = (1 - c) / 2 * ((n : ℝ) - 1) * y := by
      rw [hc']
      ring
    linarith
  have hpos : 0 < (1 - c) / 2 * ((n : ℝ) - 1) * y := by
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  have hB : 2 * c' ≤ ((1 - c) / 2) ^ 2 * ((n : ℝ) - 1) := by
    rw [div_le_iff₀ (by positivity)] at hnB'
    linarith
  have hsq : 2 * (readRate c' n : ℝ) ≤ ((readRate c' n : ℝ) - N) ^ 2 := by
    have h2 : 2 * (c' * ((n : ℝ) - 1) * y) ≤ ((1 - c) / 2 * ((n : ℝ) - 1) * y) ^ 2 := by
      have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
      have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ ((n : ℝ) - 1) * y)
      nlinarith
    have h3 : ((1 - c) / 2 * ((n : ℝ) - 1) * y) ^ 2 ≤ ((readRate c' n : ℝ) - N) ^ 2 :=
      pow_le_pow_left₀ hpos.le hgap 2
    rw [hlam] at h3 ⊢
    linarith
  have hP := half_le_poisson_ge (readRate c' n) N (by linarith) hsq
  have h4 : (1 - ε) * (1 / 2) ≤ (1 - ε) * (poissonMeasure (readRate c' n)).real {k | N ≤ k} :=
    mul_le_mul_of_nonneg_left hP (by linarith)
  linarith

private theorem eventually_fixedSuffices {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : rho p < 1)
    (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, FixedSuffices p n (fixedReadCount (1 / (1 - rho p) + ε) n) ε := by
  have h1ρ : 0 < 1 - rho p := by linarith
  have hc : 1 + ε * (1 - rho p) ≤ (1 / (1 - rho p) + ε) * (1 - rho p) := by
    rw [add_mul, div_mul_cancel₀ _ h1ρ.ne']
  filter_upwards [eventually_bound_le (rho_nonneg p) hρ (by positivity) hc hε0,
    eventually_ge_atTop 2] with n h hn
  exact fixedSuffices_of_le hp0 hp1 hn _ h

private theorem eventually_fixedSuffices_zero {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, FixedSuffices 0 n (fixedReadCount c (n - 1)) ε := by
  filter_upwards [eventually_bound_le_sub hc hε0, eventually_ge_atTop 2] with n h hn
  refine fixedSuffices_of_le le_rfl zero_le_one hn _ ?_
  rw [rho_zero]
  exact h

private theorem isOptimalFixedCoverage_rho {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : rho p < 1) :
    IsOptimalFixedCoverage p (1 / (1 - rho p)) := fun _ hε0 hε1 =>
  ⟨eventually_not_fixedSuffices hp0 hp1 hρ hε0 hε1, eventually_fixedSuffices hp0 hp1 hρ hε0⟩

private theorem rho_lt_one {p : ℝ} (hp : p ≠ 1 / 2) : rho p < 1 := by
  have hθ : theta p ≠ 1 / 2 := by
    intro h
    apply hp
    unfold theta at h
    have : (2 * p - 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  have hlt : theta p * (1 - theta p) < 1 / 4 := by
    have : 0 < (theta p - 1 / 2) ^ 2 := by
      have : theta p - 1 / 2 ≠ 0 := sub_ne_zero.2 hθ
      positivity
    nlinarith
  unfold rho
  have : √(theta p * (1 - theta p)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

end Proof

/-- **Optimal coverage for adjacent-SNP mate-pairs with a fixed read count.** For allele-error
probability `0 < p < 1`, `p ≠ 1/2`, the threshold is
`1 / (1 - exp (-halfDivergence (theta p)))`, where `theta p = 2 p (1 - p)` and the divergence
is in nats. At `p = 0` and `p = 1` the threshold is `1`: here the wrong-parity probability
is zero, so the exponential of minus the extended divergence is zero; the real-valued
`halfDivergence` is not evaluated at this endpoint.

In the noiseless case, exactly `⌊c (n - 1) log (n - 1)⌋₊` reads suffice with probability
arbitrarily close to one for `c > 1`, and do not suffice for any fixed positive target
success probability for `0 ≤ c < 1`. This is the coupon-collector refinement on the `n - 1`
adjacent pairs. Read counts are rounded down to integers; `n ≥ 2` holds eventually.
The probability restrictions make `p` a valid error rate. The Poissonized result is already
`Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage.optimal_coverage_adjacent_snp`.

Source: G. M. Kamath, E. Şaşoğlu and D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, 2015 IEEE International Symposium on Information Theory, pp. 914–918,
https://doi.org/10.1109/ISIT.2015.7282588; arXiv:1502.01975 v1,
https://doi.org/10.48550/arXiv.1502.01975, Sections II and III, pp. 3–4,
Eqs. (1)–(9), Theorem 3.1 and its proof. -/
theorem optimal_coverage_adjacent_snp_fixedReadCount :
    (∀ p : ℝ, 0 < p → p < 1 → p ≠ 1 / 2 →
      IsOptimalFixedCoverage p (1 / (1 - Real.exp (-halfDivergence (theta p))))) ∧
    IsOptimalFixedCoverage 0 1 ∧ IsOptimalFixedCoverage 1 1 ∧
    (∀ c : ℝ, 0 ≤ c →
      (1 < c → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, FixedSuffices 0 n (fixedReadCount c (n - 1)) ε) ∧
      (c < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ n in atTop, ¬ FixedSuffices 0 n (fixedReadCount c (n - 1)) ε)) := by
  refine ⟨fun p hp0 hp1 hp => ?_, ?_, ?_, fun c hc0 =>
    ⟨fun hc _ hε0 => eventually_fixedSuffices_zero hc hε0,
      fun hc _ _ hε1 => eventually_not_fixedSuffices_zero hc0 hc hε1⟩⟩
  · have hθ0 : 0 < theta p := by
      unfold theta
      have : 0 < 1 - p := by linarith
      positivity
    have hθ1 : theta p < 1 := by linarith [theta_le_half' p]
    rw [exp_neg_halfDivergence hθ0 hθ1]
    exact isOptimalFixedCoverage_rho hp0.le hp1.le (rho_lt_one hp)
  · have h := isOptimalFixedCoverage_rho (p := 0) le_rfl zero_le_one (by rw [rho_zero]; norm_num)
    rwa [rho_zero, sub_zero, div_one] at h
  · have h := isOptimalFixedCoverage_rho (p := 1) zero_le_one le_rfl (by rw [rho_one]; norm_num)
    rwa [rho_one, sub_zero, div_one] at h

end WantedExt.Biology.HaplotypeAssemblyCoverageWanted
