/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.GoldreichLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Coding.HadamardSoftScores
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import MathlibExt.Complexity.AffineHash
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldreich–Levin list decoding of the Hadamard code with oracle access

Given unary $n$ and $m$ with $m \ge 1$ and any Boolean oracle, a polynomial-time algorithm returns
a polynomial-size list of $n$-bit messages that, with probability at least $1/2$, contains every
message whose parity agrees with the oracle on at least a $1/2 + 1/m$ fraction of inputs.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*
  (Theorem 7.8)][goldreich2008complexity] (not read; unverified).
* [O. Goldreich and L. A. Levin, *A Hard-Core Predicate for All One-Way Functions*
  (STOC 1989, pp. 25–32)][goldreichlevin1989hardcore] (not read; unverified).
-/

set_option autoImplicit false

namespace Cslib.GoldreichLevinOracleListDecodingWanted

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

@[expose] public section

/-- **Oracle answers from a Boolean function.** For `B : {0, 1} ^ n → {0, 1}` and a query
bitstring `q`, answer with `B` applied to the `n`-bit string whose `i`-th bit is the `i`-th
bit of `q`, or `false` when `q` is not `n` bits long. The intended machine only issues
`n`-bit queries. -/
def queryOracle {n : ℕ} (B : (Fin n → Bool) → Bool) (q : List Bool) : Bool :=
  if q.length = n then B (fun i => q.getD i.val false) else false

/-- **Decoding the output bitstring into candidate codewords.** Split the output bitstring
into consecutive blocks of `n` bits, dropping a trailing partial block, and read each block
as one `n`-bit string. For `n = 0` there is a single empty word, which is returned. -/
def decodeCandidates (n : ℕ) (out : List Bool) : List (Fin n → Bool) :=
  match n with
  | 0 => [fun i => nomatch i]
  | n + 1 =>
    (List.range (out.length / (n + 1))).map fun j i =>
      out.getD (j * (n + 1) + i.val) false

/-- **The candidate list produced by one run.** Run the oracle machine that chooses queries
with `nextQ` and outputs with `final`, with oracle answers from `B`, query-length cap `cap`
and at most `fuel` adaptive queries, on the bitstring encoding of the unary input tapes and the
coins, starting from the empty history; then decode the output bitstring into candidates. -/
def glList (nextQ : List Bool × List (List Bool × Bool) → List Bool)
    (final : List Bool × List (List Bool × Bool) → List Bool)
    {n : ℕ} (B : (Fin n → Bool) → Bool)
    (ntape mtape : List Bool) (cap fuel : ℕ) (coins : List Bool) :
    List (Fin n → Bool) :=
  decodeCandidates n (evalOracle cap nextQ final (queryOracle B)
    (MetaMathlibExt.BitstringEncoding.bitEncode (ntape, mtape, coins)) fuel [])

/-- **Heavy codewords.** An `n`-bit string `x` is heavy for `B` at accuracy `1 / m` when the
fraction of `r ∈ {0, 1} ^ n` with `B r = ⟨x, r⟩` is at least `1 / 2 + 1 / m`, where `⟨x, r⟩`
is the inner product modulo 2 (`xorDot`). For `m = 0`, the reciprocal term is taken to be zero, so
the agreement threshold is `1 / 2`. -/
def isHeavy {n : ℕ} (B : (Fin n → Bool) → Bool) (m : ℕ) (x : Fin n → Bool) : Prop :=
  (1 / 2 : ℚ) + 1 / (m : ℚ) ≤
    (Set.ncard {r : Fin n → Bool |
      B r = MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin.xorDot x r} : ℚ) /
      (2 : ℚ) ^ n

end

open MathlibExt.Complexity.AffineHash Matrix Finset
open scoped BigOperators

private lemma pair_average {k n : ℕ} {u v : Bits k} (huv : u ≠ v)
    (f : Bits n × Bits n → ℚ) :
    (𝔼 s : Seed k n, f (eval s u, eval s v)) = 𝔼 y, f y := by
  classical
  let pair (s : Seed k n) := (eval s u, eval s v)
  have joint (y : Bits n × Bits n) :
      (𝔼 s : Seed k n, if pair s = y then (1 : ℚ) else 0) =
        (Fintype.card (Bits n × Bits n) : ℚ)⁻¹ := by
    obtain ⟨a, b⟩ := y
    simpa only [Fintype.expect_eq_sum_div_card, sum_boole, jointProbability, jointCount, pair] using
      isPairwiseIndependent_eval k n huv a b
  calc
    _ = 𝔼 s : Seed k n, ∑ y, f y * (if pair s = y then 1 else 0) := by simp [pair]
    _ = ∑ y, f y * (Fintype.card (Bits n × Bits n) : ℚ)⁻¹ := by
      simp only [expect_sum_comm, ← mul_expect, joint]
    _ = _ := by rw [← sum_mul, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]

-- Over uniform affine seeds, the sample sum of a centered bounded function has second
-- moment at most the sample size. Distinct sample points have zero cross moment.
private lemma sample_moment {k n : ℕ} (f : Bits n → ℚ) (hmean : (𝔼 y, f y) = 0)
    (hb : ∀ y, (f y) ^ 2 ≤ 1) :
    (𝔼 s : Seed k n, (∑ u : Bits k, f (eval s u)) ^ 2) ≤ 2 ^ k := by
  classical
  have bound (u v : Bits k) : (𝔼 s : Seed k n, f (eval s u) * f (eval s v)) ≤
      (if u = v then 1 else 0) := by
    split_ifs with e
    · subst v
      exact expect_le univ_nonempty fun s _ => by simpa [sq] using hb (eval s u)
    · rw [pair_average e (fun y => f y.1 * f y.2)]
      rw [← univ_product_univ, expect_product]
      simp [← mul_expect, hmean]
  simp only [sq, sum_mul_sum, expect_sum_comm]
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => bound u v).trans ?_
  simp [Bits, ZMod.card]

private def mass {n : ℕ} (B : Bits n → ZMod 2) (x : Bits n) : ℚ :=
  𝔼 y, if B y = x ⬝ᵥ y then (1 : ℚ) else 0

private lemma mass_eq_score {n : ℕ} (B : Bits n → ZMod 2) (x : Bits n) :
    (mass B x : ℝ) = Cslib.CodingTheory.Hadamard.softScore B x + 1 / 2 := by
  classical
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Bits n)))
    (fun y => B y = x ⬝ᵥ y)
  rw [card_univ, Cslib.CodingTheory.Hadamard.card_positions] at hc
  rw [mass, Fintype.expect_eq_sum_div_card, sum_boole, Cslib.CodingTheory.Hadamard.card_positions]
  push_cast
  unfold Cslib.CodingTheory.Hadamard.softScore
  change _ = 1 / 2 - (((univ.filter fun y => B y ≠ x ⬝ᵥ y).card : ℕ) : ℝ) / _ + 1 / 2
  field_simp
  linarith only [show (↑(#{y | B y = x ⬝ᵥ y}) : ℝ) + ↑(#{y | B y ≠ x ⬝ᵥ y}) = 2 ^ n by
    exact_mod_cast hc]

-- Parseval bounds the number of words for which the algorithm must succeed jointly.
private lemma heavy_count {n m : ℕ} (B : Bits n → ZMod 2) (hm : 0 < m) :
    (univ.filter (fun x => (1 / 2 : ℚ) + 1 / m ≤ mass B x)).card ≤ m ^ 2 := by
  classical
  let H := univ.filter (fun x => (1 / 2 : ℚ) + 1 / m ≤ mass B x)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have score (x) (hx : x ∈ H) : 1 / (m : ℝ) ≤ Cslib.CodingTheory.Hadamard.softScore B x := by
    have he := (mem_filter.mp hx).2
    have he' := (Rat.cast_le (K := ℝ)).2 he
    push_cast at he'
    linarith only [mass_eq_score B x, he']
  have h : (H.card : ℝ) * (1 / (m : ℝ)) ^ 2 ≤ 1 / 4 := calc
    _ = ∑ _x ∈ H, (1 / (m : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ H, Cslib.CodingTheory.Hadamard.softScore B x ^ 2 :=
      sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (score x hx) _
    _ ≤ ∑ x, Cslib.CodingTheory.Hadamard.softScore B x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = _ := (Cslib.CodingTheory.Hadamard.softScore_parseval B).1
  rw [_root_.one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (sq_pos_of_pos hm')] at h
  exact_mod_cast (show (H.card : ℝ) ≤ (m : ℝ) ^ 2 by linarith [sq_nonneg (m : ℝ)])

private def agreementCount {k n : ℕ} (B : Bits n → ZMod 2) (x : Bits n) (i : Fin n)
    (s : Seed k n) : ℕ :=
  (univ.filter fun u : Bits k =>
    let y := eval s u + Pi.single i 1
    B y = x ⬝ᵥ y).card

private lemma agreementCount_moment {k n : ℕ} (B : Bits n → ZMod 2) (x : Bits n) (i : Fin n) :
    (𝔼 s : Seed k n, ((agreementCount B x i s : ℚ) - 2 ^ k * mass B x) ^ 2) ≤ 2 ^ k := by
  let f (y : Bits n) : ℚ := if B y = x ⬝ᵥ y then 1 else 0
  let μ := mass B x
  have hf (y) : 0 ≤ f y ∧ f y ≤ 1 := by dsimp [f]; split <;> norm_num
  have hμ : 0 ≤ μ ∧ μ ≤ 1 :=
    ⟨le_expect univ_nonempty (fun y _ => (hf y).1), expect_le univ_nonempty (fun y _ => (hf y).2)⟩
  let g (y : Bits n) := f (y + Pi.single i 1) - μ
  have hmean : (𝔼 y, g y) = 0 := by
    dsimp only [g]
    rw [expect_sub_distrib, Fintype.expect_const]
    exact sub_eq_zero.mpr (Fintype.expect_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2))) _ f
      fun _ => rfl)
  have hb (y) : g y ^ 2 ≤ 1 := by
    obtain ⟨ha, hb⟩ := hf (y + Pi.single i 1)
    have lo : 0 ≤ 1 + g y := by dsimp [g]; linarith [hμ.2]
    have hi : 0 ≤ 1 - g y := by dsimp [g]; linarith [hμ.1]
    nlinarith only [mul_nonneg lo hi]
  have sum_eq (s : Seed k n) : ∑ u, g (eval s u) = agreementCount B x i s - (2 : ℚ) ^ k * μ := by
    simp [g, f, agreementCount, sum_sub_distrib, Bits, ZMod.card]
  simpa only [sum_eq] using sample_moment (k := k) g hmean hb

private lemma miss_probability {k n m : ℕ} (B : Bits n → ZMod 2) (x : Bits n) (i : Fin n)
    (hm : 0 < m) (hx : (1 / 2 : ℚ) + 1 / m ≤ mass B x) :
    (𝔼 s : Seed k n, if 2 * agreementCount B x i s ≤ 2 ^ k then (1 : ℚ) else 0) * 2 ^ k ≤
      m ^ 2 := by
  let q : ℚ := 2 ^ k
  have hq : 0 < q := by dsimp [q]; positivity
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  let d (s : Seed k n) : ℚ := q * mass B x - agreementCount B x i s
  have le (s : Seed k n) :
      (if 2 * agreementCount B x i s ≤ 2 ^ k then (1 : ℚ) else 0) * q ^ 2 ≤ m ^ 2 * d s ^ 2 := by
    split_ifs with h
    · have hh : (2 : ℚ) * agreementCount B x i s ≤ q := by dsimp [q]; exact_mod_cast h
      have hd : q / m ≤ d s := by
        dsimp only [d]
        have hmargin := mul_le_mul_of_nonneg_left hx hq.le
        rw [mul_add, mul_one_div, mul_one_div] at hmargin
        linarith only [hmargin, hh]
      have he := pow_le_pow_left₀ hq.le ((div_le_iff₀ hm').mp hd) 2
      simpa only [one_mul, mul_pow, mul_comm ((d s) ^ 2)] using he
    · simp only [zero_mul]; positivity
  have hav := expect_le_expect (s := univ) (fun s _ => le s)
  rw [← expect_mul, ← mul_expect] at hav
  have var : (𝔼 s : Seed k n, d s ^ 2) ≤ q := by
    simpa only [d, sub_sq_comm (q * mass B x)] using agreementCount_moment (k := k) B x i
  have hv := hav.trans (mul_le_mul_of_nonneg_left var (sq_nonneg (m : ℚ)))
  rw [sq q, ← mul_assoc] at hv
  exact le_of_mul_le_mul_right hv hq

private def seedGood {k n : ℕ} (B : Bits n → ZMod 2) (m : ℕ) (s : Seed k n) :=
  ∀ x : Bits n, (1 / 2 : ℚ) + 1 / m ≤ mass B x →
    ∀ i : Fin n, 2 ^ k < 2 * agreementCount B x i s

private lemma good_seeds {k n m : ℕ} (B : Bits n → ZMod 2) (hm : 0 < m)
    (hk : 2 * n * m ^ 4 ≤ 2 ^ k) :
    Fintype.card (Seed k n) ≤ 2 * Set.ncard {s : Seed k n | seedGood B m s} := by
  classical
  let H := univ.filter fun x => (1 / 2 : ℚ) + 1 / m ≤ mass B x
  let err (s : Seed k n) (x : Bits n) (i : Fin n) : ℚ :=
    if 2 * agreementCount B x i s ≤ 2 ^ k then 1 else 0
  have nn (s x i) : 0 ≤ err s x i := by dsimp [err]; split <;> norm_num
  have union (s : Seed k n) : (if seedGood B m s then (0 : ℚ) else 1) ≤
      ∑ x ∈ H, ∑ i, err s x i := by
    split_ifs with h
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn ..
    · simp only [seedGood, not_forall, not_lt] at h
      obtain ⟨x, hx, i, hi⟩ := h
      calc
        (1 : ℚ) = err s x i := by simp [err, hi]
        _ ≤ ∑ j, err s x j := single_le_sum (fun j _ => nn s x j) (mem_univ i)
        _ ≤ _ := single_le_sum (f := fun y => ∑ j, err s y j)
          (fun _ _ => sum_nonneg fun _ _ => nn ..) (mem_filter.mpr ⟨mem_univ _, hx⟩)
  have hsum := expect_le_expect (s := univ) fun s _ => union s
  simp only [expect_sum_comm] at hsum
  have bound : (𝔼 s : Seed k n, if seedGood B m s then (0 : ℚ) else 1) * 2 ^ k ≤
      (n : ℚ) * m ^ 4 := calc
    _ ≤ (∑ x ∈ H, ∑ i, 𝔼 s, err s x i) * 2 ^ k := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ ∑ _x ∈ H, ∑ _i : Fin n, (m : ℚ) ^ 2 := by
      simp only [sum_mul]
      exact sum_le_sum fun x hx => sum_le_sum fun i _ =>
        miss_probability B x i hm (mem_filter.mp hx).2
    _ = H.card * (n * (m : ℚ) ^ 2) := by simp [nsmul_eq_mul]
    _ ≤ (m : ℚ) ^ 2 * (n * (m : ℚ) ^ 2) := by
      gcongr
      exact_mod_cast heavy_count B hm
    _ = _ := by ring
  have hcap : (2 : ℚ) * n * m ^ 4 ≤ 2 ^ k := by exact_mod_cast hk
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  have half : (𝔼 s : Seed k n, if seedGood B m s then (0 : ℚ) else 1) ≤ 1 / 2 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [bound, hcap]
  have tot := card_filter_add_card_filter_not (s := (univ : Finset (Seed k n))) (seedGood B m)
  rw [card_univ] at tot
  have bad : 2 * (univ.filter fun s : Seed k n => ¬seedGood B m s).card ≤
      Fintype.card (Seed k n) := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at half
    have swap (s : Seed k n) : (if seedGood B m s then (0 : ℚ) else 1) =
        (if ¬seedGood B m s then 1 else 0) := by split_ifs <;> rfl
    simp only [swap, sum_boole] at half
    exact_mod_cast (show (2 : ℚ) * ↑(#{s : Seed k n | ¬seedGood B m s}) ≤ Fintype.card (Seed k n) by
      linarith only [half])
  have e : {s : Seed k n | seedGood B m s} =
      ((univ.filter (seedGood (k := k) B m) : Finset (Seed k n)) : Set _) := by ext; simp
  rw [e, Set.ncard_coe_finset]
  omega

-- For each possible restriction of a hidden parity to the sampled affine subspace,
-- subtract that affine label from each shifted oracle reply and take a strict majority.
private def candidate {k n : ℕ} (B : Bits n → ZMod 2) (s : Seed k n)
    (g : Bits k) (b : ZMod 2) (i : Fin n) : ZMod 2 :=
  if 2 ^ k < 2 * (univ.filter fun u : Bits k =>
      B (eval s u + Pi.single i 1) ≠ g ⬝ᵥ u + b).card then 1 else 0

private lemma candidate_correct {k n : ℕ} (B : Bits n → ZMod 2) (s : Seed k n) (x : Bits n)
    (h : ∀ i, 2 ^ k < 2 * agreementCount B x i s) :
    candidate B s (x ᵥ* s.1) (x ⬝ᵥ s.2) = x := by
  funext i
  let label := fun u : Bits k => (x ᵥ* s.1) ⬝ᵥ u + x ⬝ᵥ s.2
  have dot (u : Bits k) : x ⬝ᵥ (eval s u + Pi.single i 1) = label u + x i := by
    simp only [label, eval, dotProduct_add, dotProduct_single_one, dotProduct_mulVec]
  let T := univ.filter fun u : Bits k => B (eval s u + Pi.single i 1) ≠ label u
  change (if 2 ^ k < 2 * T.card then 1 else 0) = x i
  have count := h i
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x i) with hi | hi
  · have sum : agreementCount B x i s + T.card = 2 ^ k := by
      simpa only [agreementCount, dot, hi, add_zero, T, card_univ, Bits, Fintype.card_fun,
        Fintype.card_fin, ZMod.card] using
        card_filter_add_card_filter_not (s := (univ : Finset (Bits k)))
          (fun u => B (eval s u + Pi.single i 1) = label u)
    rw [ite_eq_right (by omega), hi]
  · have eq : agreementCount B x i s = T.card := by
      unfold agreementCount T
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, dot, hi]
      exact (by decide : ∀ a b : ZMod 2, a = b + 1 ↔ a ≠ b) _ _
    rw [ite_eq_left (eq ▸ count), hi]

private abbrev asBool : ZMod 2 ≃ Bool := finTwoEquiv

private abbrev wordEquiv (n : ℕ) : Bits n ≃ (Fin n → Bool) :=
  Equiv.piCongrRight fun _ => asBool

private def fieldOracle {n : ℕ} (B : (Fin n → Bool) → Bool) (r : Bits n) : ZMod 2 :=
  asBool.symm (B (wordEquiv n r))

private lemma dot_eq {n : ℕ} (x y : Bits n) :
    MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin.xorDot (wordEquiv n x) (wordEquiv n y) =
      asBool (x ⬝ᵥ y) := by
  let S := univ.filter fun i => asBool (x i) && asBool (y i)
  have e : (S.card : ZMod 2) = x ⬝ᵥ y := by
    rw [show S = _ from rfl, natCast_card_filter]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ a b : ZMod 2,
      (if asBool a && asBool b then 1 else 0) = a * b) _ _
  change decide (S.card % 2 = 1) = _
  rw [← e]
  change decide (S.card % 2 = 1) = decide (((S.card : ZMod 2).val) = 1)
  rw [ZMod.val_natCast]

private lemma heavy_mass {n m : ℕ} (B : (Fin n → Bool) → Bool) (x : Bits n) :
    isHeavy B m (wordEquiv n x) ↔ (1 / 2 : ℚ) + 1 / m ≤ mass (fieldOracle B) x := by
  classical
  let P := fun r =>
    B r = MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin.xorDot (wordEquiv n x) r
  have hset : {r | P r} = (↑(univ.filter P) : Set (Fin n → Bool)) := by ext; simp
  have hc : (univ.filter fun r : Bits n => fieldOracle B r = x ⬝ᵥ r).card =
      (univ.filter P).card := by
    apply card_equiv (wordEquiv n)
    intro y
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, P, dot_eq, fieldOracle, Equiv.symm_apply_eq]
  change (_ ≤ ((Set.ncard {r | P r} : ℕ) : ℚ) / _) ↔ _
  rw [mass, Fintype.expect_eq_sum_div_card, sum_boole, hset, Set.ncard_coe_finset, hc,
    Cslib.CodingTheory.Hadamard.card_positions, Nat.cast_pow, Nat.cast_ofNat]

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The uniform machine works on framed bitstrings. All ranges below have a polynomial
-- bound in the input length, including the range of guesses for the affine labels.
private abbrev Tapes := List Bool × List Bool × List Bool
private abbrev History := List (List Bool × Bool)

private lemma polyOnes : PolyRaw (fun l : List Bool => l.count true) := by
  let bitList (b : Bool) := if b then [true] else []
  have h : PolyRaw (fun p : List Bool × Bool => bitList p.2) :=
    PolyRaw.ite PolyRaw.snd (PolyRaw.const _) (PolyRaw.const _)
  refine ((PolyRaw.listFlatMap (h := id) (f := fun _ b => bitList b) PolyRaw.id h).comp
    PolyRaw.length).congr ?_
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all [bitList]

private lemma polyBits : PolyRaw encodeNat :=
  ⟨bitEncode, polyEncode, fun _ => rfl⟩

private lemma polyDecodeNat : PolyRaw decodeNat := by
  have h := PolyRaw.decodeElim polyCanonical_nat FrameLoop.polyDecodable_nat
    (PolyRaw.id (α := ℕ)) 0
  exact PolyRaw.of_bits h

private lemma polyPower (α : Type) [BitstringEncoding α] :
    PolyRaw (fun l : List α => 2 ^ l.length) := by
  have zeros : PolyRaw (fun l : List α => l.map (fun _ => false)) :=
    PolyRaw.listMap (h := id) (f := fun _ _ => false) PolyRaw.id (PolyRaw.const _)
  refine ((zeros.append (PolyRaw.const [true])).comp polyDecodeNat).congr fun l => ?_
  rw [List.map_const', ← Cslib.Complexity.Karp.Emit3.encodeNat_two_pow, decode_encodeNat]

private def budget (L : ℕ) := 2 * (L + 1) ^ 5
private def dim (L : ℕ) := (budget L).size
private def samples (L : ℕ) := 2 ^ dim L

private lemma samples_le (L : ℕ) : samples L ≤ 2 * budget L := by
  have hp : 0 < dim L := Nat.size_pos.mpr (by unfold budget; positivity)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h : 2 ^ j ≤ budget L := Nat.lt_size.mp (by change j < dim L; omega)
  rw [samples, hj, pow_succ]; omega

private lemma polyBudget : PolyRaw budget := by
  let mul := BinaryNatArith.natMul_raw
  have power (j : ℕ) : PolyRaw (fun n : ℕ => (n + 1) ^ j) := by
    induction j with
    | zero => simpa using (PolyRaw.const (α := ℕ) (1 : ℕ))
    | succ j hj => simpa only [pow_succ] using (hj.pair PolyRaw.succ).comp mul
  exact ((PolyRaw.const 2).pair (power 5)).comp mul

private lemma polyDim : PolyRaw dim := by
  exact ((polyBudget.comp polyBits).comp PolyRaw.length).congr fun L =>
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat _

private lemma polySamples : PolyRaw samples :=
  ((polyBudget.comp polyBits).comp (polyPower Bool)).congr fun L => by
    simp [samples, dim]

private abbrev Params := Tapes × History
private def lengthTape (d : Params) := d.1.1 ++ d.1.2.1
private def ids (a : List Bool) := List.range (samples a.length)
private def dirs (a : List Bool) := List.range (dim a.length)
private def bitAt (u j : ℕ) := (encodeNat u).getD j false
private def oddCount (l : List Bool) := decide (l.count true % 2 = 1)

private lemma polyIds : PolyRaw ids := by
  apply PolyRaw.range (PolyRaw.length.comp polySamples) (4 * (Polynomial.X + 1) ^ 5)
  intro l
  apply (samples_le _).trans
  simp only [budget, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right
    (PolyRaw.length_le_encode_list l) 1) 5)

private lemma polyDirs : PolyRaw dirs := by
  refine (PolyRaw.length.comp (polyBudget.comp (polyBits.comp PolyRaw.rangeLength))).congr ?_
  intro l; simp [dirs, dim]

private lemma polyOdd : PolyRaw oddCount :=
  ((((polyOnes.pair (PolyRaw.const 2)).comp BinaryNatArith.natMod_raw).pair
    (PolyRaw.const 1)).comp PolyRaw.natEq)

private def queryBit (d : Params) (row : ℕ) :=
  let a := lengthTape d
  let width := dim a.length
  let t := d.2.length
  let j := t % samples a.length
  (oddCount ((dirs a).map fun c => bitAt j c && d.1.2.2.getD (row * width + c) false) ^^
    d.1.2.2.getD (d.1.1.length * width + row) false) ^^ decide (row = t / samples a.length)

private def ask (d : Params) := (List.range d.1.1.length).map (queryBit d)

private def guessBit (d : Params) (v : ℕ) (b : Bool) (i : ℕ) :=
  let a := lengthTape d
  let votes := (ids a).map fun j =>
    let lab := oddCount ((dirs a).map fun c => bitAt v c && bitAt j c) ^^ b
    let reply := (d.2.getD (i * samples a.length + j) ([], false)).2
    reply ^^ lab
  decide (samples a.length < 2 * votes.count true)

-- Each guess yields one contiguous n-bit output block.
private def emit (d : Params) :=
  (ids (lengthTape d)).flatMap fun v => [false, true].flatMap fun b =>
    (List.range d.1.1.length).map (guessBit d v b)

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private lemma compFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun x => (f x).1) :=
  h.comp PolyRaw.fst
private lemma compSnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun x => (f x).2) :=
  h.comp PolyRaw.snd

end

section
variable {α : Type} [BitstringEncoding α]

private lemma compGet {β : Type} [BitstringEncoding β] (d : β) {l : α → List β} {i : α → ℕ}
    (hl : PolyRaw l) (hi : PolyRaw i) : PolyRaw (fun x => (l x).getD (i x) d) :=
  (hl.pair hi).comp (PolyRaw.getD d)

private lemma compBit {u c : α → ℕ} (hu : PolyRaw u) (hc : PolyRaw c) :
    PolyRaw (fun x => bitAt (u x) (c x)) := compGet false (hu.comp polyBits) hc

private lemma compLen {β : Type} [BitstringEncoding β] {f : α → List β} (hf : PolyRaw f) :
    PolyRaw (fun x => (f x).length) := hf.comp PolyRaw.length

private lemma compTape {f : α → Params} (hf : PolyRaw f) : PolyRaw (fun x => lengthTape (f x)) :=
  (compFst (compFst hf)).append (compFst (compSnd (compFst hf)))

private lemma compAdd {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => u x + v x) := (hu.pair hv).comp BinaryNatArith.natAdd_raw
private lemma compMul {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => u x * v x) := (hu.pair hv).comp BinaryNatArith.natMul_raw
private lemma compDiv {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => u x / v x) := (hu.pair hv).comp BinaryNatArith.natDiv_raw
private lemma compMod {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => u x % v x) := (hu.pair hv).comp BinaryNatArith.natMod_raw
private lemma compEq {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => decide (u x = v x)) := (hu.pair hv).comp PolyRaw.natEq
private lemma compLt {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => decide (u x < v x)) := (hu.pair hv).comp PolyRaw.natLt

private lemma compQueryBit {d : α → Params} {r : α → ℕ} (hd : PolyRaw d) (hr : PolyRaw r) :
    PolyRaw (fun x => queryBit (d x) (r x)) := by
  have ha := compTape hd
  have hw := (compLen ha).comp polyDim
  have hs := (compLen ha).comp polySamples
  have ht := compLen (compSnd hd)
  have coins := compSnd (compSnd (compFst hd))
  have hrow := compMul hr hw
  have hj := compMod ht hs
  unfold queryBit
  apply PolyRaw.boolOp Bool.xor
  · apply PolyRaw.boolOp Bool.xor
    · refine PolyRaw.comp (PolyRaw.listMap (ha.comp polyDirs) ?_) polyOdd
      apply PolyRaw.boolOp Bool.and
      · exact compBit (PolyRaw.fst.comp hj) PolyRaw.snd
      · exact compGet false (PolyRaw.fst.comp coins) (compAdd (PolyRaw.fst.comp hrow) PolyRaw.snd)
    · exact compGet false coins (compAdd (compMul (compLen (compFst (compFst hd))) hw) hr)
  · exact compEq hr (compDiv ht hs)

private lemma compLabel {a : α → List Bool} {v j : α → ℕ} (ha : PolyRaw a)
    (hv : PolyRaw v) (hj : PolyRaw j) :
    PolyRaw (fun x => oddCount ((dirs (a x)).map fun c => bitAt (v x) c && bitAt (j x) c)) := by
  refine PolyRaw.comp (PolyRaw.listMap (ha.comp polyDirs) ?_) polyOdd
  exact PolyRaw.boolOp Bool.and (compBit (PolyRaw.fst.comp hv) PolyRaw.snd)
    (compBit (PolyRaw.fst.comp hj) PolyRaw.snd)

private lemma compGuessBit {d : α → Params} {v i : α → ℕ} {b : α → Bool}
    (hd : PolyRaw d) (hv : PolyRaw v) (hb : PolyRaw b) (hi : PolyRaw i) :
    PolyRaw (fun x => guessBit (d x) (v x) (b x) (i x)) := by
  have ha := compTape hd
  have hs := (compLen ha).comp polySamples
  unfold guessBit
  apply compLt hs
  apply compMul (PolyRaw.const 2)
  refine PolyRaw.comp (PolyRaw.listMap (ha.comp polyIds) ?_) polyOnes
  apply PolyRaw.boolOp Bool.xor
  · apply compSnd
    exact compGet ([], false) (PolyRaw.fst.comp (compSnd hd))
      (compAdd (PolyRaw.fst.comp (compMul hi hs)) PolyRaw.snd)
  · exact PolyRaw.boolOp Bool.xor
      (compLabel (PolyRaw.fst.comp ha) (PolyRaw.fst.comp hv) PolyRaw.snd) (PolyRaw.fst.comp hb)

end

private lemma polyAsk : PolyRaw ask :=
  PolyRaw.listMap ((compFst PolyRaw.fst).comp PolyRaw.rangeLength)
    (compQueryBit PolyRaw.fst PolyRaw.snd)

private lemma polyEmit : PolyRaw emit := by
  unfold emit
  apply PolyRaw.listFlatMap ((compTape PolyRaw.id).comp polyIds)
  apply PolyRaw.listFlatMap (PolyRaw.const [false, true])
  apply PolyRaw.listMap
  · exact (compFst (compFst (compFst PolyRaw.fst))).comp PolyRaw.rangeLength
  · exact compGuessBit (compFst (compFst PolyRaw.fst)) (compSnd (compFst PolyRaw.fst))
      (compSnd PolyRaw.fst) PolyRaw.snd

private def unpack (w : List Bool) : Tapes := (bitDecode w).elim ([], [], []) id

private lemma polyUnpack : PolyRaw unpack := by
  have c := polyCanonical_list polyCanonical_bool
  have d := FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool
  exact PolyRaw.of_bits (PolyRaw.decodeElim (polyCanonical_prod c (polyCanonical_prod c c))
    (FrameLoop.polyDecodable_prod d (FrameLoop.polyDecodable_prod d d)) PolyRaw.id ([], [], []))

private def runOnTapes (f : Params → List Bool) (p : List Bool × History) := f (unpack p.1, p.2)

private lemma polyRunOnTapes {f : Params → List Bool} (hf : PolyRaw f) :
    IsPolyTime (runOnTapes f) :=
  (((PolyRaw.fst.comp polyUnpack).pair PolyRaw.snd).comp hf).isPolyTime

private lemma bitAt_eq (j c : ℕ) : bitAt j c = j.testBit c := by
  induction c generalizing j with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · rfl
    · rw [bitAt, TM2Recursive.encodeNat_eq_cons hj]; simp [Nat.testBit_zero]
  | succ c ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · simp [bitAt, TM2Recursive.encodeNat_zero]
    · rw [bitAt, TM2Recursive.encodeNat_eq_cons hj]
      change bitAt (j / 2) c = _
      rw [ih, Nat.testBit_succ]

private def mask {k : ℕ} (j : Fin (2 ^ k)) : Bits k :=
  fun c => asBool.symm (bitAt j.val c.val)

private lemma mask_bijective (k : ℕ) : Function.Bijective (mask (k := k)) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp [Bits, ZMod.card]⟩
  intro a b e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < k
  · exact (bitAt_eq ..).symm.trans
      ((asBool.symm.injective (congrFun e ⟨c, hc⟩)).trans (bitAt_eq ..))
  · have bound : 2 ^ k ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le bound),
      Nat.testBit_lt_two_pow (b.isLt.trans_le bound)]

private lemma map_range_ofFn {β : Type} (f : ℕ → β) (n : ℕ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

private lemma odd_map {n : ℕ} (f g : Fin n → Bool) :
    oddCount (List.ofFn (fun i => f i && g i)) =
      MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin.xorDot f g := by
  unfold oddCount MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin.xorDot
  congr 3
  rw [List.count_eq_countP, List.countP_ofFn]
  simp

private def seedOf {n k : ℕ} (coins : List Bool) : Seed k n :=
  (fun i c => asBool.symm (coins.getD (i.val * k + c.val) false),
    fun i => asBool.symm (coins.getD (n * k + i.val) false))

private lemma bool_add (u v : ZMod 2) : asBool (u + v) = (asBool u ^^ asBool v) := by
  decide +revert

private lemma odd_field {k : ℕ} (f g : Fin k → Bool) :
    oddCount (List.ofFn (fun i => f i && g i)) =
    asBool ((fun i => asBool.symm (f i)) ⬝ᵥ fun i => asBool.symm (g i)) := by
  have h (v : Fin k → Bool) : wordEquiv k (fun i => asBool.symm (v i)) = v :=
    funext fun i => asBool.apply_symm_apply (v i)
  rw [odd_map, ← dot_eq, h, h]

set_option maxHeartbeats 1200000 in
-- Elaboration identifies the tape-derived width in both the matrix and the binary mask.
private lemma query_word (d : Params) (i : Fin d.1.1.length)
    (j : Fin (samples (lengthTape d).length))
    (hj : d.2.length = i.val * samples (lengthTape d).length + j.val) :
    ask d = List.ofFn (wordEquiv _ (eval (seedOf d.1.2.2) (mask j) + Pi.single i 1)) := by
  let k := dim (lengthTape d).length
  let s : Seed k d.1.1.length := seedOf d.1.2.2
  have hmod : d.2.length % samples (lengthTape d).length = j.val := by
    rw [hj, Nat.mul_comm i.val, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hdiv : d.2.length / samples (lengthTape d).length = i.val := by
    rw [hj, Nat.mul_comm i.val, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  rw [ask, map_range_ofFn]
  apply congrArg List.ofFn
  funext r
  simp only [queryBit, dirs, map_range_ofFn, hmod, hdiv, odd_field]
  change (asBool (mask j ⬝ᵥ s.1 r) ^^ d.1.2.2.getD _ false ^^ decide (r.val = i.val)) =
    asBool ((s.1 r ⬝ᵥ mask j + s.2 r) + (Pi.single i 1 : Bits d.1.1.length) r)
  rw [bool_add, bool_add, dotProduct_comm (s.1 r)]
  simp only [s, seedOf, Equiv.apply_symm_apply]
  congr 1
  by_cases he : r = i
  · subst i; simp [show asBool 1 = true from rfl]
  · simp [Pi.single_eq_of_ne he, show asBool 0 = false from rfl, Fin.val_ne_of_ne he]

private def widthOf (w : Tapes) := dim (w.1 ++ w.2.1).length
private def rowsOf (w : Tapes) := samples (w.1 ++ w.2.1).length
private def answerAt (w : Tapes) (B : (Fin w.1.length → Bool) → Bool) (i : Fin w.1.length)
    (j : Fin (rowsOf w)) := B (wordEquiv _
      (eval (seedOf (k := widthOf w) w.2.2) (mask j) + Pi.single i 1))

-- A transcript records each coordinate shift in a contiguous row of replies.
private def proper (w : Tapes) (B : (Fin w.1.length → Bool) → Bool) (h : History) :=
  ∀ (i : Fin w.1.length) (j : Fin (rowsOf w)), i.val * rowsOf w + j.val < h.length →
    (h.getD (i.val * rowsOf w + j.val) ([], false)).2 = answerAt w B i j

private lemma query_ofFn {n : ℕ} (B : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    queryOracle B (List.ofFn y) = B y := by
  simp only [queryOracle, List.length_ofFn, ↓reduceIte]
  congr 1
  funext i
  rw [List.getD_eq_getElem, List.getElem_ofFn]
  simp

private lemma proper_step (w : Tapes) (B : (Fin w.1.length → Bool) → Bool) (h : History)
    (hh : proper w B h) : proper w B (h ++ [(ask (w, h), queryOracle B (ask (w, h)))]) := by
  intro i j ht
  simp only [List.length_append, List.length_singleton] at ht
  by_cases ha : i.val * rowsOf w + j.val < h.length
  · rw [List.getD_append _ _ _ _ ha]; exact hh i j ha
  have he : i.val * rowsOf w + j.val = h.length := by omega
  rw [he, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  change queryOracle B (ask (w, h)) = _
  rw [query_word (w, h) i j he.symm, query_ofFn]
  rfl

private lemma transcript (w : Tapes) (B : (Fin w.1.length → Bool) → Bool) (cap fuel : ℕ)
    (hc : w.1.length ≤ cap) (h : History) (hh : proper w B h) :
    ∃ H : History, H.length = h.length + fuel ∧ proper w B H ∧
      evalOracle cap (runOnTapes ask) (runOnTapes emit) (queryOracle B) (bitEncode w) fuel h =
        emit (w, H) := by
  induction fuel generalizing h with
  | zero => exact ⟨h, rfl, hh, by simp [evalOracle, runOnTapes, unpack]⟩
  | succ fuel ih =>
    have hl : (ask (w, h)).length ≤ cap := by simpa [ask] using hc
    obtain ⟨H, hlen, hh', he⟩ := ih _ (proper_step w B h hh)
    refine ⟨H, ?_, hh', ?_⟩
    · simp only [List.length_append, List.length_singleton] at hlen; omega
    · simpa only [evalOracle, runOnTapes, unpack, bitDecode_bitEncode, Option.elim_some, id_eq,
        ite_eq_left hl] using he

private lemma guess_correct (w : Tapes) (B : (Fin w.1.length → Bool) → Bool) (h : History)
    (hh : proper w B h) (hlen : w.1.length * rowsOf w ≤ h.length)
    (v : Fin (rowsOf w)) (b : Bool) (i : Fin w.1.length) :
    guessBit (w, h) v b i =
      asBool (candidate (fieldOracle B) (seedOf w.2.2) (mask v) (asBool.symm b) i) := by
  let k := widthOf w
  let s : Seed k w.1.length := seedOf w.2.2
  let P (u : Bits k) := fieldOracle B (eval s u + Pi.single i 1) ≠ mask v ⬝ᵥ u + asBool.symm b
  let vote (j : ℕ) := (h.getD (i.val * rowsOf w + j) ([], false)).2 ^^
    (oddCount ((List.range k).map fun c => bitAt v c && bitAt j c) ^^ b)
  have hvote (j : Fin (rowsOf w)) : vote j = true ↔ P (mask j) := by
    have bound : i.val * rowsOf w + j.val < h.length := calc
      _ < i.val * rowsOf w + rowsOf w := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * rowsOf w := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := (Nat.mul_le_mul_right _ i.isLt).trans hlen
    have labelEq : oddCount ((List.range k).map fun c => bitAt v c && bitAt j c) =
        asBool (mask v ⬝ᵥ mask j) := by rw [map_range_ofFn, odd_field]; rfl
    dsimp only [vote, P]
    rw [hh i j bound, labelEq]
    change (answerAt w B i j ^^ (asBool (mask v ⬝ᵥ mask j) ^^ b)) = true ↔
      asBool.symm (answerAt w B i j) ≠ mask v ⬝ᵥ mask j + asBool.symm b
    simp only [ne_eq, Equiv.symm_apply_eq, bool_add, Equiv.apply_symm_apply]
    exact (by decide : ∀ a b : Bool, (a ^^ b) = true ↔ a ≠ b) _ _
  have hc : ((List.range (rowsOf w)).map vote).count true = (univ.filter P).card := by
    rw [map_range_ofFn, List.count_eq_countP, List.countP_ofFn]
    let e : Fin (rowsOf w) ≃ Bits k := Equiv.ofBijective _ (mask_bijective k)
    apply card_equiv e
    intro j
    simp only [mem_filter, mem_univ, true_and, beq_iff_eq]
    exact hvote j
  change decide (rowsOf w < 2 * ((List.range (rowsOf w)).map vote).count true) = _
  rw [hc]
  change decide (rowsOf w < 2 * (univ.filter P).card) =
    asBool (if rowsOf w < 2 * (univ.filter P).card then 1 else 0)
  split <;> simp [*, show asBool 1 = true from rfl, show asBool 0 = false from rfl]

private def blocks {n : ℕ} (l : List (Fin n → Bool)) := (l.map List.ofFn).flatten

private lemma blocks_length {n : ℕ} (l : List (Fin n → Bool)) :
    (blocks l).length = l.length * n := by
  induction l with
  | nil => simp [blocks]
  | cons a l ih =>
    change (List.ofFn a ++ blocks l).length = (l.length + 1) * n
    rw [List.length_append, List.length_ofFn, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma blocks_get {n : ℕ} (l : List (Fin n → Bool)) (j : ℕ) (hj : j < l.length) (i : Fin n) :
    (blocks l).getD (j * n + i.val) false = (l[j]) i := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    change (List.ofFn a ++ blocks l).getD _ _ = _
    cases j with
    | zero =>
      have hi : i.val < (List.ofFn a).length := List.length_ofFn ▸ i.isLt
      rw [Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi,
        List.getElem_ofFn]
      rfl
    | succ j =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega), List.length_ofFn,
        Nat.succ_mul, Nat.add_right_comm (j * n) n, Nat.add_sub_cancel]
      exact ih j (by simpa using hj)

private lemma decode_blocks {n : ℕ} (hn : 0 < n) (l : List (Fin n → Bool)) :
    decodeCandidates n (blocks l) = l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [decodeCandidates, blocks_length, Nat.mul_div_cancel _ hn]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    funext c
    simpa only [List.getElem_map, List.getElem_range] using blocks_get l i hj c

private def messages (w : Tapes) (h : History) : List (Fin w.1.length → Bool) :=
  (List.range (rowsOf w)).flatMap fun v =>
    [fun i => guessBit (w, h) v false i, fun i => guessBit (w, h) v true i]

private lemma emit_blocks (w : Tapes) (h : History) : emit (w, h) = blocks (messages w h) := by
  unfold emit blocks messages
  change (List.range (rowsOf w)).flatMap _ =
    (List.map _ ((List.range (rowsOf w)).flatMap _)).flatten
  generalize List.range (rowsOf w) = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.map_cons, List.flatten_cons, List.append_assoc, map_range_ofFn] at ih ⊢
    rw [ih]

private lemma messages_length (w : Tapes) (h : History) : (messages w h).length = 2 * rowsOf w := by
  simp [messages, List.length_flatMap, Nat.mul_comm]

private lemma output_size (w : Tapes) (h : History) :
    (decodeCandidates w.1.length (emit (w, h))).length ≤ 2 * rowsOf w + 1 := by
  rcases Nat.eq_zero_or_pos w.1.length with hz | hp
  · have z {n : ℕ} (hz : n = 0) (out : List Bool) : (decodeCandidates n out).length = 1 := by
      subst n; rfl
    rw [z hz]; omega
  · rw [emit_blocks, decode_blocks hp, messages_length]; omega

private lemma output_contains (w : Tapes) (B : (Fin w.1.length → Bool) → Bool) (h : History)
    (hh : proper w B h) (hlen : w.1.length * rowsOf w ≤ h.length)
    (hs : seedGood (fieldOracle B) w.2.1.length (seedOf (k := widthOf w) w.2.2))
    (x : Fin w.1.length → Bool) (hx : isHeavy B w.2.1.length x) :
    x ∈ decodeCandidates w.1.length (emit (w, h)) := by
  rcases Nat.eq_zero_or_pos w.1.length with hz | hp
  · have z {n : ℕ} (hz : n = 0) (out : List Bool) (x : Fin n → Bool) :
        x ∈ decodeCandidates n out := by
      subst n; exact List.mem_singleton.mpr (Subsingleton.elim ..)
    exact z hz _ x
  rw [emit_blocks, decode_blocks hp]
  let y := (wordEquiv _).symm x
  let s : Seed (widthOf w) w.1.length := seedOf w.2.2
  have he : wordEquiv _ y = x := Equiv.apply_symm_apply _ _
  have hgood := candidate_correct (fieldOracle B) s y (hs y ((heavy_mass B y).1 (he ▸ hx)))
  obtain ⟨v, hv⟩ := (mask_bijective (widthOf w)).2 (y ᵥ* s.1)
  let b := asBool (y ⬝ᵥ s.2)
  have hb : asBool.symm b = y ⬝ᵥ s.2 := Equiv.symm_apply_apply _ _
  have win : (fun i : Fin w.1.length => guessBit (w, h) v b i.val) = x := by
    rw [← he]; funext i
    rw [guess_correct w B h hh hlen v b i]
    change asBool (candidate (fieldOracle B) s (mask (k := widthOf w) v) (asBool.symm b) i) =
      asBool (y i)
    rw [hv, hb, hgood]
  apply List.mem_flatMap.mpr
  refine ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  rw [← win]
  cases b <;> simp

-- Split off the unused suffix of the random tape; it multiplies both counts equally.
private def coinEquiv (k n r : ℕ) :
    (Fin (n * k + n + r) → Bool) ≃ Seed k n × (Fin r → Bool) :=
  let matrix : (Fin (n * k) → Bool) ≃ Matrix (Fin n) (Fin k) (ZMod 2) :=
    (finProdFinEquiv.symm.arrowCongr asBool.symm).trans (Equiv.curry _ _ _)
  let seed := (Fin.appendEquiv (α := Bool) (n * k) n).symm.trans
    (matrix.prodCongr (wordEquiv n).symm)
  (Fin.appendEquiv (α := Bool) _ r).symm.trans (seed.prodCongr (Equiv.refl _))

private lemma coinEquiv_fst (k n r : ℕ) (c : Fin (n * k + n + r) → Bool) :
    ((coinEquiv k n r) c).1 = seedOf (List.ofFn c) := by
  apply Prod.ext
  · funext i j
    let a : Fin (n * k + n + r) := ((finProdFinEquiv (i, j)).castAdd n).castAdd r
    change asBool.symm (c a) = asBool.symm ((List.ofFn c).getD (i.val * k + j.val) false)
    have ha : a.val = i.val * k + j.val := by dsimp [a, finProdFinEquiv]; ac_rfl
    rw [← ha, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · funext i
    let a : Fin (n * k + n + r) := (i.natAdd (n * k)).castAdd r
    change asBool.symm (c a) = asBool.symm ((List.ofFn c).getD a.val false)
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private lemma padded_count {k n t : ℕ} (ht : n * k + n ≤ t) (P : Seed k n → Prop)
    (hp : Fintype.card (Seed k n) ≤ 2 * Set.ncard {s | P s}) :
    2 ^ t ≤ 2 * Set.ncard {c : Fin t → Bool | P (seedOf (List.ofFn c))} := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  let e := coinEquiv k n r
  let good := univ.filter P
  let allPad := (univ : Finset (Fin r → Bool))
  have eq : (univ.filter (fun c : Fin (n * k + n + r) → Bool => P (seedOf (List.ofFn c)))).card =
      (good ×ˢ allPad).card := by
    apply card_equiv e
    intro c
    simp [good, allPad, e, coinEquiv_fst]
  have toFin {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
      Set.ncard {x | p x} = (univ.filter p).card := by
    rw [show {x | p x} = (↑(univ.filter p) : Set α) by ext; simp, Set.ncard_coe_finset]
  rw [toFin] at hp ⊢
  rw [eq, card_product, ← Nat.mul_assoc]
  have he := Fintype.card_congr e
  rw [Fintype.card_prod] at he
  convert (Nat.mul_le_mul_right allPad.card hp) using 1
  simpa [allPad] using he

/-- **Goldreich–Levin list decoding of the Hadamard code with oracle access.** There is a
probabilistic oracle algorithm `GL` that, on input `n` and `ε = 1 / m` (given in unary),
runs in time polynomial in `n` and `m` and, for every oracle `B : {0, 1} ^ n → {0, 1}` (with
no efficiency assumption on `B`), outputs with probability at least `1 / 2` a list `L` of
`n`-bit strings, of size polynomial in `n` and `m`, such that every `x ∈ {0, 1} ^ n` with
`Pr_{r ← {0, 1} ^ n}[B(r) = ⟨x, r⟩] ≥ 1 / 2 + ε` belongs to `L`, simultaneously for all such
`x`, where `⟨x, r⟩` is the inner product modulo 2.

The algorithm is the shared `evalOracle` model: polynomial-time next-query and output
functions with a polynomial number of adaptive queries. The inputs are bitstring tapes whose
lengths are `n` and `m` (the repository's unary convention); the number of coins, the number
of queries and the query-length cap are given by polynomials in `n + m`, so polynomial time
per call in the input length is polynomial time in `n` and `m` overall. The output list
length is bounded by a further polynomial, making explicit the page's "(whose size is
polynomial in `n` and `m`, by the running time)". Queries naming `n`-bit strings are answered
by `B`, and simultaneity is the single list: one successful run covers every heavy `x`.
The bound `1 ≤ m`, so `ε = 1 / m` is positive, is the source's `ε > 0`.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge
University Press, 2008, Theorem 7.8.

Source: O. Goldreich and L. A. Levin, "A Hard-Core Predicate for All One-Way Functions",
Proceedings of the 21st Annual ACM Symposium on Theory of Computing (STOC), 1989. -/
public theorem goldreich_levin_oracle_list_decoding :
    ∃ t p q s : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → List Bool,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ (ntape mtape : List Bool), 1 ≤ mtape.length →
      ∀ B : (Fin ntape.length → Bool) → Bool,
        (∀ coins : Fin (t.eval (ntape.length + mtape.length)) → Bool,
          (glList nextQ final B ntape mtape (q.eval (ntape.length + mtape.length))
            (p.eval (ntape.length + mtape.length)) (List.ofFn coins)).length ≤
            s.eval (ntape.length + mtape.length)) ∧
        2 * Set.ncard {coins : Fin (t.eval (ntape.length + mtape.length)) → Bool |
          ∀ x : Fin ntape.length → Bool, isHeavy B mtape.length x →
            x ∈ glList nextQ final B ntape mtape (q.eval (ntape.length + mtape.length))
              (p.eval (ntape.length + mtape.length)) (List.ofFn coins)} ≥
          2 ^ (t.eval (ntape.length + mtape.length)) := by
  let b : Polynomial ℕ := 2 * (Polynomial.X + 1) ^ 5
  let p : Polynomial ℕ := (Polynomial.X + 1) * (2 * b + 1)
  let s : Polynomial ℕ := 4 * b + 1
  refine ⟨p, p, Polynomial.X, s, runOnTapes ask, runOnTapes emit, polyRunOnTapes polyAsk,
    polyRunOnTapes polyEmit, ?_⟩
  intro nt mt hm B
  let L := nt.length + mt.length
  let k := dim L
  have hL : nt.length ≤ L := Nat.le_add_right ..
  have hb : b.eval L = budget L := by simp [b, budget]
  have hp : p.eval L = (L + 1) * (2 * budget L + 1) := by simp [p, hb]
  have hk : k ≤ budget L := Nat.size_le.mpr Nat.lt_two_pow_self
  have ht : nt.length * k + nt.length ≤ p.eval L := calc
    _ = nt.length * (k + 1) := by ring
    _ ≤ (L + 1) * (2 * budget L + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := hp.symm
  have hrows := samples_le L
  have hf : nt.length * samples L ≤ p.eval L := by
    rw [hp]; exact Nat.mul_le_mul (by omega) (by omega)
  have hcap : 2 * nt.length * mt.length ^ 4 ≤ 2 ^ k := calc
    _ ≤ 2 * (L + 1) * (L + 1) ^ 4 := by gcongr <;> dsimp [L] <;> omega
    _ = budget L := by unfold budget; ring
    _ ≤ _ := (Nat.lt_size_self _).le
  let w (c : Fin (p.eval L) → Bool) : Tapes := (nt, mt, List.ofFn c)
  have run (c : Fin (p.eval L) → Bool) : ∃ H : History,
      nt.length * rowsOf (w c) ≤ H.length ∧ proper (w c) B H ∧
      glList (runOnTapes ask) (runOnTapes emit) B nt mt (Polynomial.X.eval L)
        (p.eval L) (List.ofFn c) = decodeCandidates nt.length (emit (w c, H)) := by
    have hc : (w c).1.length ≤ Polynomial.X.eval L := by simpa [w] using hL
    obtain ⟨H, hl, hH, he⟩ := transcript (w c) B _ (p.eval L) hc [] (by intro i j h; simp at h)
    refine ⟨H, ?_, hH, congrArg (decodeCandidates nt.length) he⟩
    simpa [rowsOf, w, L, hl] using hf
  constructor
  · intro c
    obtain ⟨H,-,-, he⟩ := run c
    rw [he]
    have hsz := output_size (w c) H
    change (decodeCandidates nt.length (emit (w c, H))).length ≤ s.eval L
    apply hsz.trans
    simpa [rowsOf, w, s, b, budget, L] using
      (show 2 * samples L + 1 ≤ 4 * budget L + 1 by omega)
  · have hcount := padded_count ht (seedGood (fieldOracle B) mt.length)
        (good_seeds (fieldOracle B) hm hcap)
    apply hcount.trans
    apply Nat.mul_le_mul_left
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro c hseed x hx
    obtain ⟨H, hl, hH, he⟩ := run c
    rw [he]
    apply output_contains (w c) B H hH hl _ x hx
    change seedGood (fieldOracle B) mt.length (seedOf (k := dim (nt ++ mt).length) (List.ofFn c))
    change seedGood (fieldOracle B) mt.length (seedOf (k := k) (List.ofFn c)) at hseed
    have ek : k = dim (nt ++ mt).length := by rw [List.length_append]
    exact Eq.subst (motive := fun j => seedGood (fieldOracle B) mt.length
      (seedOf (k := j) (List.ofFn c))) ek hseed

end Cslib.GoldreichLevinOracleListDecodingWanted
