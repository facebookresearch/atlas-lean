/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
public import MathlibExt.InformationTheory.ExtractorSamplerTradeoff
import MathlibExt.InformationTheory.RandomStrongExtractor
import Mathlib.Tactic

/-!
# Output capacity of an ordinary random-table extractor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Theorem 6.14, p. 176. Vadhan proves existence with seed length log₂(n−k)+2log₂(1/ε)+O(1)
and output k+d−2log₂(1/ε)−O(1). Here the finite counts, rounded sufficient bit lengths and
endpoint conventions are explicit; no efficient implementation is asserted.
-/

open Finset MeasureTheory ProbabilityTheory Real

namespace InformationTheory.RandomWeakExtractor

/-- **Ordinary extraction against every output event.** The table has $N$ rows and $D$ seeds.
For any source probabilities $p_x$ bounded by $1/K$ and any subset of the $M$ outputs,
its probability under an independent uniform seed exceeds the uniform event probability by
at most $ε$. Used with positive $K,D,M$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Definition 6.13, p. 176, defines closeness of the output alone for all min-entropy
sources. Here finite distributions are normalized real weights. -/
public def Extracts {N D M : ℕ} (E : Fin N × Fin D → Fin M) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ p : Fin N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 → (∀ x, p x ≤ 1 / K) →
    ∀ T : Finset (Fin M),
      (∑ x, p x * ((∑ s : Fin D, if E (x, s) ∈ T then (1 : ℝ) else 0) / D)) ≤ T.card / M + ε

/-- **Event extraction is extraction with an atom cap.** For a table with $N$ rows, a positive
number $D$ of seeds and a positive number $M$ of outputs, `Extracts E K ε` holds exactly when
the table, read as a function of row and seed, is an `ExtractorSampler.Extractor` with atom cap
$1/K$ and error $ε$: every source with atom masses at most $1/K$ gives an output within $ε$ of
uniform in half-$\ell_1$ distance.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3(7), p. 169: statistical
difference is the largest absolute event-probability gap and equals half the $\ell_1$ distance.
The Lean proof goes through `ExtractorSampler.extractor_iff_events`. -/
public theorem extracts_iff_extractor {N D M : ℕ} (hd : 0 < D) (hm : 0 < M)
    (E : Fin N × Fin D → Fin M) (K : ℕ) (ε : ℝ) :
    Extracts E K ε ↔ ExtractorSampler.Extractor (fun x d ↦ E (x, d)) (1 / K) ε := by
  have : Nonempty (Fin D) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hm⟩⟩
  have hmean (T : Finset (Fin M)) (x : Fin N) :
      ExtractorSampler.mean (ExtractorSampler.ind T ∘ fun d ↦ E (x, d)) =
        (∑ s : Fin D, if E (x, s) ∈ T then (1 : ℝ) else 0) / D := by
    simp only [ExtractorSampler.mean, ExtractorSampler.ind, Function.comp_def, Fintype.card_fin]
    congr 2 with s
    split_ifs <;> rfl
  rw [ExtractorSampler.extractor_iff_events]
  simp only [hmean, Fintype.card_fin]
  exact ⟨fun h w hw hn T ↦ h w (fun x ↦ (hw x).1) hn (fun x ↦ (hw x).2) T,
    fun h p h0 hn hc T ↦ h p (fun x ↦ ⟨h0 x, hc x⟩) hn T⟩

/-- **Flat supports exactly characterize ordinary extraction.** For $1≤K≤N$, a fixed table
passes every capped source if and only if it passes every uniform $K$-point input support and
all output events. On the right the unnormalized sum of the row acceptance probabilities is
compared to $K$ times the allowed event probability; $D$ is the number of seeds, $M$ outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, p. 173, reduces capped laws to mixtures of flat laws. Here a maximizing
subset gives the same test criterion without requiring $K$ to divide $N$. -/
public theorem flat_iff {N K D M : ℕ} (hk : 0 < K) (hN : K ≤ N)
    (E : Fin N × Fin D → Fin M) (ε : ℝ) : Extracts E K ε ↔
    ∀ T : Finset (Fin M), ∀ S : Finset (Fin N), S.card = K →
      (∑ x ∈ S, ((∑ s : Fin D, if E (x, s) ∈ T then (1 : ℝ) else 0) / D)) ≤
        K * (T.card / M + ε) := by
  have hK : 0 < (K : ℝ) := by exact_mod_cast hk
  constructor
  · intro h T S hS
    let p (x : Fin N) : ℝ := if x ∈ S then 1 / K else 0
    have hp (x) : 0 ≤ p x := by dsimp [p]; split_ifs <;> positivity
    have hs : ∑ x, p x = 1 := by simp [p, sum_ite_mem, hS, hK.ne']
    have hc (x) : p x ≤ 1 / K := by dsimp [p]; split_ifs <;> first | rfl | positivity
    have hh := h p hp hs hc T
    simp only [p, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum] at hh
    rw [one_div_mul_eq_div, div_le_iff₀ hK, mul_comm] at hh
    exact hh
  · intro h p hp hs hc T
    obtain ⟨S, hS, hb⟩ := RandomStrongExtractor.capped_max hk hN
      (fun x ↦ (∑ s : Fin D, if E (x, s) ∈ T then (1 : ℝ) else 0) / D)
    exact (hb p (fun x ↦ ⟨hp x, hc x⟩) hs).trans ((div_le_iff₀' hK).mpr (h T S hS))

/-- **Absolute error of an output test.** For positive seed and output sizes, a table passing
the one-sided tests has absolute event-probability error at most $ε$ for every normalized
nonnegative source capped at $1/K$. Thus both directions use the same error, with no factor two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Definition 6.13, p. 176, requires statistical closeness. Here testing the complementary
output event supplies the lower bound for the finite table. -/
public theorem abs_error {N K D M : ℕ} (hd : 0 < D) (hm : 0 < M) {E : Fin N × Fin D → Fin M}
    {ε : ℝ} (hE : Extracts E K ε) (p : Fin N → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hc : ∀ x, p x ≤ 1 / K) (T : Finset (Fin M)) :
    |(∑ x, p x * ((∑ s : Fin D, if E (x, s) ∈ T then (1 : ℝ) else 0) / D)) - T.card / M| ≤ ε := by
  let A (U : Finset (Fin M)) := ∑ x,
    p x * ((∑ s : Fin D, if E (x, s) ∈ U then (1 : ℝ) else 0) / D)
  have ha : A T + A Tᶜ = 1 := by
    rw [← hs]; unfold A; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    rw [← mul_add, ← add_div, ← sum_add_distrib]
    have h (s : Fin D) : (if E (x, s) ∈ T then (1 : ℝ) else 0) +
        (if E (x, s) ∈ Tᶜ then (1 : ℝ) else 0) = 1 := by by_cases h : E (x, s) ∈ T <;> simp [h]
    simp only [h]; simp [hd.ne']
  have ht : (T.card : ℝ) / M + Tᶜ.card / M = 1 := by
    rw [← add_div, ← Nat.cast_add]; simp [hm.ne']
  change |A T - _| ≤ ε
  have hu : A T ≤ T.card / M + ε := hE p hp hs hc T
  have hl : A Tᶜ ≤ Tᶜ.card / M + ε := hE p hp hs hc Tᶜ
  rw [abs_le]; constructor <;> linarith

-- The proof tests the image of a `K`-point support, which has at most `K * D` outputs.
/-- **Support obstruction for ordinary extraction.** For $1≤K≤N$, $D>0$ and $M>0$, a table
with $N$ rows, $D$ seeds and $M$ outputs that extracts with error $ε$ from every source
capped at $1/K$ satisfies $1≤KD/M+ε$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Definition 6.13 and Theorem 6.14, p. 176, concern the seed and output lengths. §6.2,
Definition 6.19 and Proposition 6.20, p. 182, characterize a $(k,ε)$-disperser by every $K$-set
having at least $(1-ε)M$ neighbors; §6.1.3, p. 177, says the output length of Theorem 6.14 is
tight up to additive constants, and §6.5, p. 211, credits Radhakrishnan and Ta-Shma with the
matching upper bound on output length. -/
public theorem support_bound {N K D M : ℕ} (hk : 0 < K) (hN : K ≤ N) (hd : 0 < D)
    (hm : 0 < M) {E : Fin N × Fin D → Fin M} {ε : ℝ} (hE : Extracts E K ε) :
    1 ≤ K * (D : ℝ) / M + ε := by
  obtain ⟨S, _, hS⟩ := (univ : Finset (Fin N)).exists_subset_card_eq (by simpa using hN)
  let T := (S ×ˢ (univ : Finset (Fin D))).image E
  have hT : T.card ≤ K * D := card_image_le.trans_eq (by simp [hS])
  have hh := (flat_iff hk hN E ε).mp hE T S hS
  have hrow (x) (hx : x ∈ S) : (∑ s : Fin D, if E (x, s) ∈ T then (1 : ℝ) else 0) / D = 1 := by
    have hx' (s : Fin D) : E (x, s) ∈ T := mem_image_of_mem E (mem_product.mpr ⟨hx, mem_univ _⟩)
    simp [hx', hd.ne']
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul, hS, mul_one] at hh
  have hK : (0 : ℝ) < K := by exact_mod_cast hk
  have hc : 1 ≤ (T.card : ℝ) / M + ε := le_of_mul_le_mul_left (by simpa using hh) hK
  exact hc.trans (by gcongr; exact_mod_cast hT)

/-- **Finite random-table existence criterion.** Let $1≤K≤N$ and $D,M>0$. If the product of
$\binom NK$ input supports, $2^M$ output tests and $\exp(-2KDε^2)$ is below one,
a single table extracts with error $ε≥0$ from every probability vector capped at $1/K$.
No divisibility or power-of-two assumption is made on any of the three alphabets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Theorem 6.14, pp. 176–177, uses a union bound over flat sources. Here the explicit
exponent is for a fixed output test; maximizing over supports extends the result directly to
capped distributions, without choosing a decomposition. -/
public theorem finite_capacity {N K D M : ℕ} (hk : 0 < K) (hN : K ≤ N) (hd : 0 < D)
    (hm : 0 < M) {ε : ℝ} (he : 0 ≤ ε)
    (budget : (N.choose K : ℝ) * 2 ^ M * exp (-2 * K * D * ε ^ 2) < 1) :
    ∃ E : Fin N × Fin D → Fin M, Extracts E K ε := by
  classical
  let : NeZero M := ⟨hm.ne'⟩
  let A := (univ : Finset (Fin N)).powersetCard K
  let P := RandomStrongExtractor.randomTable N D M
  -- Output tests ignore the seed, so only these 2^M rectangles enter the union bound.
  let U (T : Finset (Fin M)) := (univ : Finset (Fin D)) ×ˢ T
  let B (S : A) (T : Finset (Fin M)) := {E : Fin N × Fin D → Fin M |
    ε ≤ (∑ x ∈ S.val, RandomStrongExtractor.row E (U T) x) / K - (U T).card / (D * M : ℝ)}
  have hU : P.real (⋃ S, ⋃ T, B S T) < 1 := by
    calc P.real _ ≤ ∑ S, P.real (⋃ T, B S T) := measureReal_iUnion_fintype_le _
         _ ≤ ∑ S, ∑ T, P.real (B S T) := sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _
         _ ≤ ∑ _S : A, ∑ _T : Finset (Fin M), exp (-2 * K * D * ε ^ 2) := by
           exact sum_le_sum fun S _ ↦ sum_le_sum fun T _ ↦
             RandomStrongExtractor.flat_tail S.val (mem_powersetCard.mp S.property).2 hk (U T) he
         _ = _ := by simp [A, Fintype.card_finset, mul_assoc]
         _ < 1 := budget
  obtain ⟨E, hE⟩ : ∃ E, E ∉ (⋃ S, ⋃ T, B S T) := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, probReal_univ] at hU
    exact lt_irrefl _ hU
  refine ⟨E, (flat_iff hk hN E ε).mpr ?_⟩
  intro T S hS
  let S' : A := ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩
  have hbad : E ∉ B S' T := fun h ↦ hE (Set.mem_iUnion.mpr ⟨S', Set.mem_iUnion.mpr ⟨T, h⟩⟩)
  change ¬ _ ≤ _ at hbad
  rw [← div_le_iff₀' (Nat.cast_pos.mpr hk), ← sub_le_iff_le_add']
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simpa only [S', U, RandomStrongExtractor.row, mem_product, mem_univ, true_and,
    card_product, card_univ, Fintype.card_fin, Nat.cast_mul, mul_div_mul_left _ _ hD]
    using (lt_of_not_ge hbad).le

private theorem choose_bound (K g : ℕ) : ((K * 2 ^ g).choose K : ℝ) ≤ exp (K * (g + 1 : ℝ)) := by
  have two : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc ((K * 2 ^ g).choose K : ℝ) ≤ ((K * 2 ^ g : ℕ) : ℝ) ^ K / K.factorial :=
         Nat.choose_le_pow_div _ _
       _ = ((K : ℝ) ^ K / K.factorial) * ((2 : ℝ) ^ g) ^ K := by push_cast; ring
       _ ≤ exp K * ((exp 1) ^ g) ^ K := by
         gcongr; exact pow_div_factorial_le_exp _ (by positivity) _
       _ = exp (K * (g + 1 : ℝ)) := by
         rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; ring

/-- **Ordinary extractor at dyadic accuracy.** For $0≤k≤n$ and $r≥0$ take error $2^{-r}$.
With $b=\lceil\log_2(n-k+2)\rceil$, use $d=b+2r$ uniform seed bits and return $m=k+b$
bits, i.e. exactly $k+d-2r$. A single table works for all source laws of min-entropy at
least $k$ bits. Here $t$ bits are represented by integers below $2^t$. The $+2$ in the
ceiling covers $k=n$ without a logarithm of zero. Existence gives no efficient evaluation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Theorem 6.14, pp. 176–177, states the seed length and output loss up to additive
constants. These base-two roundings for dyadic error are derived here. -/
public theorem dyadic (n k r : ℕ) (hk : k ≤ n) :
    let b := Nat.clog 2 (n - k + 2)
    ∃ E : Fin (2 ^ n) × Fin (2 ^ (b + 2 * r)) → Fin (2 ^ (k + b)),
      Extracts E (2 ^ k) (1 / (2 : ℝ) ^ r) := by
  intro b
  let K := 2 ^ k
  let g := n - k
  let B := 2 ^ b
  have hB : g + 2 ≤ B := Nat.le_pow_clog (by decide : 1 < 2) _
  have hsmall : (g : ℝ) + 1 < B := by exact_mod_cast (by omega : g + 1 < B)
  have hpow : 2 ^ n = K * 2 ^ g := by rw [← pow_add, show k + g = n by dsimp [g]; omega]
  apply finite_capacity (by positivity) (Nat.pow_le_pow_right (by decide) hk) (by positivity)
    (by positivity) (by positivity)
  rw [hpow, pow_add 2 k b]
  change (((K * 2 ^ g).choose K : ℕ) : ℝ) * 2 ^ (K * B) *
    exp (-2 * K * (2 ^ (b + 2 * r) : ℕ) * (1 / (2 : ℝ) ^ r) ^ 2) < 1
  have hex : -2 * (K : ℝ) * (2 ^ (b + 2 * r) : ℕ) * (1 / (2 : ℝ) ^ r) ^ 2 = -2 * K * B := by
    dsimp [B]; push_cast; rw [pow_add, mul_comm 2 r, pow_mul]; field_simp
  rw [hex]
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc _ ≤ exp (K * (g + 1 : ℝ)) * (exp 1) ^ (K * B) * exp (-2 * K * B) := by
         gcongr; exact choose_bound K g
       _ < 1 := by
         rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_lt_one_iff]; push_cast
         have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
         nlinarith [mul_lt_mul_of_pos_left hsmall hK]

/-- **Rounded lengths for any requested error.** For $0<ε$ use the nonnegative ceiling
$r=\lceil\log_2(1/ε)\rceil_+$ (zero if $ε≥1$). With $k≤n$ and
$b=\lceil\log_2(n-k+2)\rceil$, a table on $n$ input bits and $b+2r$ independent seed bits
returns $k+b$ bits with error at most $ε$ on every source capped at $2^{-k}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Theorem 6.14, pp. 176–177, gives ordinary extractor existence. The nonnegative ceiling
and these precise lengths follow here by dyadic rounding. -/
public theorem capacity (n k : ℕ) (hk : k ≤ n) {ε : ℝ} (he : 0 < ε) :
    let b := Nat.clog 2 (n - k + 2)
    let r := ⌈logb 2 (1 / ε)⌉₊
    ∃ E : Fin (2 ^ n) × Fin (2 ^ (b + 2 * r)) → Fin (2 ^ (k + b)), Extracts E (2 ^ k) ε := by
  intro b r
  obtain ⟨E, hE⟩ := dyadic n k r hk
  refine ⟨E, fun p hp hs hc T ↦ (hE p hp hs hc T).trans (add_le_add_right ?_ _)⟩
  have hr : logb 2 (1 / ε) ≤ (r : ℝ) := Nat.le_ceil _
  have h := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hr
  rw [rpow_natCast, div_le_iff₀ he] at h
  rw [div_le_iff₀ (by positivity), mul_comm]; exact h

end InformationTheory.RandomWeakExtractor
