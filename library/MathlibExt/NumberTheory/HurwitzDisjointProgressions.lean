/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HurwitzNormCountAsymptotic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card.Arithmetic
import MathlibExt.NumberTheory.FermatNumbersModPrime
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
import MathlibExt.NumberTheory.QuadraticForms.HurwitzDivision

/-!
# Disjoint progressions of Hurwitz quaternions

The power of two in the norm determines the block of three exponents containing an entry.
Counting the blocks reduces to the odd-norm case of `card_hurwitz_norm_le_asymptotic`.
The cutoffs form a geometric progression of ratio `1/8`, so the main terms have ratio `1/64`
and even the errors from rounding the cutoffs are summable.

The finiteness argument uses positivity of the exact norm counts as in
`MathlibExt.NumberTheory.HurwitzNormCountAsymptotic`. The specialization to modulus two
follows the example in `MathlibExtTest.NumberTheory.HurwitzNormCountAsymptotic`.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)

namespace HurwitzPacking

open Quaternion

private lemma mem_order (q : Quaternion ℚ) : q ∈ 𝐇 ↔ q ∈ hurwitzOrder := by
  rw [mem_hurwitzOrder_iff]
  simp only [Quaternion.ext_iff, Set.mem_ofPred]

private lemma entry_mem {R b : Quaternion ℚ} {m N k l : ℕ} (hR : R ∈ 𝐇) (hR2 : normSq R = 2)
    (hb : b ∈ 𝐇) (hm : Odd m) (he : normSq b = m) (hle : (m : ℚ) ≤ N / (2 : ℚ) ^ l)
    (hk : k ≤ l) : b * R ^ k ∈ 𝐒 N := by
  refine ⟨(mem_order _).mpr (hurwitzOrder.mul_mem ((mem_order _).mp hb)
    (hurwitzOrder.pow_mem ((mem_order _).mp hR) _)), normSq_ne_zero.mp ?_, ?_⟩
  · rw [map_mul, map_pow, hR2, he]
    have := hm.pos
    positivity
  · rw [map_mul, map_pow, hR2, he]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk)
      (Nat.cast_nonneg m)).trans ((le_div_iff₀ (by positivity)).mp hle)

private lemma recover_entry {R b c : Quaternion ℚ} {m p i j : ℕ} (hR2 : normSq R = 2)
    (hm : Odd m) (hb : normSq b = m) (hp : Odd p) (hc : normSq c = p)
    (h : b * R ^ i = c * R ^ j) : i = j ∧ b = c := by
  have hn := congrArg normSq h
  rw [map_mul, map_mul, map_pow, map_pow, hR2, hb, hc, mul_comm (m : ℚ), mul_comm (p : ℚ)] at hn
  have hij := ((Nat.two_pow_mul_odd_inj hm hp).mp
    (show 2 ^ i * m = 2 ^ j * p by exact_mod_cast hn)).1
  subst j
  exact ⟨rfl, mul_right_cancel₀ (pow_ne_zero i (normSq_ne_zero.mp (by rw [hR2]; norm_num))) h⟩

private lemma entry_index {R b q : Quaternion ℚ} {n : ℕ}
    (h : q ∈ ({b * R ^ (3 * n), b * R ^ (3 * n + 1), b * R ^ (3 * n + 2)} : Set _)) :
    ∃ i, 3 * n ≤ i ∧ i ≤ 3 * n + 2 ∧ q = b * R ^ i := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · exact ⟨3 * n, le_rfl, by omega, h⟩
  · exact ⟨3 * n + 1, by omega, by omega, h⟩
  · exact ⟨3 * n + 2, by omega, le_rfl, h⟩

private def bases (k : ℕ) := Set.ofPred fun b : Quaternion ℚ => b ∈ 𝐇 ∧
  ∃ m : ℕ, normSq b = m ∧ 0 < m ∧ m ≤ k ∧ m.Coprime 2

private lemma bases_finite (k : ℕ) : (bases k).Finite := by
  let fiber (m : ℕ) := Set.ofPred fun b : Quaternion ℚ => b ∈ 𝐇 ∧ normSq b = m
  have hf (m : ℕ) (hm : m ∈ Set.Ioc 0 k) : (fiber m).Finite := by
    apply Set.finite_of_ncard_pos
    rw [show (fiber m).ncard = _ from card_hurwitz_norm_eq m hm.1]
    exact Nat.mul_pos (by decide) (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨1, by simp [hm.1.ne'], Nat.one_pos⟩)
  apply ((Set.finite_Ioc 0 k).biUnion hf).subset
  rintro b ⟨hb, m, he, hp, hk, -⟩
  exact Set.mem_iUnion₂.mpr ⟨m, ⟨hp, hk⟩, hb, he⟩

private noncomputable def cutoff (N n : ℕ) : ℝ := N / (2 : ℝ) ^ (3 * n + 2)

private lemma mem_bases {b : Quaternion ℚ} {N n : ℕ} : b ∈ bases ⌊cutoff N n⌋₊ ↔
    b ∈ 𝐇 ∧ ∃ m : ℕ, Odd m ∧ normSq b = m ∧ (m : ℚ) ≤ (N : ℚ) / 2 ^ (3 * n + 2) := by
  have h (m : ℕ) : m ≤ ⌊cutoff N n⌋₊ ↔ (m : ℚ) ≤ (N : ℚ) / 2 ^ (3 * n + 2) := by
    rw [Nat.le_floor_iff (by unfold cutoff; positivity), ← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  simp only [bases, Set.mem_ofPred, h, Nat.coprime_two_right]
  exact and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨he, _, hl, ho⟩ => ⟨ho, he, hl⟩, fun ⟨ho, he, hl⟩ => ⟨he, ho.pos, hl, ho⟩⟩

private def triple (R : Quaternion ℚ) (n : ℕ) (b : Quaternion ℚ) :=
  (b * R ^ (3 * n), b * R ^ (3 * n + 1), b * R ^ (3 * n + 2))

private lemma count_series {R : Quaternion ℚ} (hR2 : normSq R = 2) (N : ℕ) :
    HasSum (fun n => ((bases ⌊cutoff N n⌋₊).ncard : ℝ))
      ((⋃ n, triple R n '' bases ⌊cutoff N n⌋₊).ncard : ℝ) := by
  let layer (n : ℕ) := triple R n '' bases ⌊cutoff N n⌋₊
  have hs (n : ℕ) (hn : n ∉ Finset.range N) : bases ⌊cutoff N n⌋₊ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨-, m, hm, -, hle⟩ := mem_bases.mp hb
    have hlarge : N < 2 ^ (3 * n + 2) := by
      rw [Finset.mem_range] at hn
      exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    have hsmall : (m : ℚ) < 1 := hle.trans_lt ((div_lt_one (by positivity)).mpr
      (by exact_mod_cast hlarge))
    exact hsmall.not_ge (by exact_mod_cast hm.pos)
  have htrunc : (⋃ n, layer n) = ⋃ n ∈ (↑(Finset.range N) : Set ℕ), layer n := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n => ?_)
      (Set.iUnion₂_subset fun n _ => Set.subset_iUnion layer n)
    by_cases hn : n ∈ Finset.range N
    · exact Set.subset_iUnion₂ (s := fun n (_ : n ∈ (↑(Finset.range N) : Set ℕ)) => layer n) n hn
    · simp [layer, hs n hn]
  have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨b, hb, rfl⟩ ⟨c, hc, he⟩
    obtain ⟨-, m, hm, hb', -⟩ := mem_bases.mp hb
    obtain ⟨-, p, hp, hc', -⟩ := mem_bases.mp hc
    have := (recover_entry hR2 hp hc' hm hb' (congrArg Prod.fst he)).1
    exact hij (by omega)
  have hcard (n : ℕ) : (layer n).ncard = (bases ⌊cutoff N n⌋₊).ncard := by
    apply Set.ncard_image_of_injective
    intro b c he
    have hR : R ≠ 0 := normSq_ne_zero.mp (by rw [hR2]; norm_num)
    exact mul_right_cancel₀ (pow_ne_zero (3 * n) hR) (congrArg Prod.fst he)
  have hf (n : ℕ) (_ : n ∈ (↑(Finset.range N) : Set ℕ)) : (layer n).Finite :=
    (bases_finite _).image _
  change HasSum _ ((⋃ n, layer n).ncard : ℝ)
  rw [htrunc, (Finset.range N).finite_toSet.ncard_biUnion hf hd, finsum_mem_coe_finset,
    Nat.cast_sum]
  simp_rw [hcard]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by simp [hs n hn]

-- The asymptotic at modulus two counts exactly the possible bases. Absorb the
-- exceptional value k = 1 into the constant so that all cutoffs are covered.
private noncomputable def densityCoeff : ℝ := Real.pi ^ 2 * (3 / 4)

private lemma bases_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ,
    |((bases k).ncard : ℝ) - densityCoeff * k ^ 2| ≤ A * (1 + Real.log k) * k := by
  obtain ⟨C, hC⟩ := card_hurwitz_norm_le_asymptotic.2 2 (by decide)
  let A := |C| + |((bases 1).ncard : ℝ) - densityCoeff|
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A, hA, fun k => ?_⟩
  by_cases hk : 2 ≤ k
  · have h : |((bases k).ncard : ℝ) - densityCoeff * k ^ 2| ≤ C * k * Real.log k := by
      have he := hC k hk
      rw [show Nat.totient (2 * 2) = 2 by decide, Nat.prime_two.primeFactors,
        Finset.prod_singleton] at he
      unfold bases densityCoeff
      convert he using 3
      push_cast
      ring
    have hlog := Real.log_nonneg (show 1 ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k))
    have hCA : C ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    refine h.trans ?_
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCA (le_add_of_nonneg_left zero_le_one)
      hlog hA) (Nat.cast_nonneg _)
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · have he : bases 0 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro b ⟨-, m, -, hm, hm', -⟩
        omega
      simp [he]
    · simp [A]

private lemma real_bases_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : ℝ, 0 ≤ x → x ≤ N →
    |((bases ⌊x⌋₊).ncard : ℝ) - densityCoeff * x ^ 2| ≤ B * (1 + Real.log N) * x := by
  obtain ⟨A, hA, ha⟩ := bases_bound
  have hd : 0 ≤ densityCoeff := by unfold densityCoeff; positivity
  refine ⟨A + 2 * densityCoeff, by positivity, fun N hN x hx hxN => ?_⟩
  let k := ⌊x⌋₊
  have hk : (k : ℝ) ≤ x := Nat.floor_le hx
  have hlog := Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))
  have hmono : Real.log k ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simpa [h] using hlog
    exact Real.log_le_log (by positivity) (hk.trans hxN)
  have hround : |densityCoeff * (k : ℝ) ^ 2 - densityCoeff * x ^ 2| ≤ 2 * densityCoeff * x := by
    rw [abs_sub_comm, ← mul_sub, sq_sub_sq, abs_of_nonneg
      (mul_nonneg hd (mul_nonneg (by positivity) (sub_nonneg.mpr hk)))]
    have hr : (x + k) * (x - k) ≤ (2 * x) * 1 := by
      apply mul_le_mul (by linarith) _ (sub_nonneg.mpr hk) (by positivity)
      linarith [show x < k + (1 : ℝ) from Nat.lt_floor_add_one x]
    linarith only [mul_le_mul_of_nonneg_left hr hd]
  refine (abs_sub_le _ (densityCoeff * (k : ℝ) ^ 2) _).trans ?_
  calc
    _ ≤ A * (1 + Real.log N) * x + 2 * densityCoeff * x := by
      refine add_le_add ((ha k).trans ?_) hround
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by gcongr) hA) hk (Nat.cast_nonneg _)
        (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ densityCoeff * Real.log N * x by positivity]

private lemma cutoff_series (N : ℕ) :
    HasSum (cutoff N) (2 * N / 7) ∧
    HasSum (fun n => densityCoeff * cutoff N n ^ 2) (Real.pi ^ 2 * (N : ℝ) ^ 2 / 21) := by
  have he (n : ℕ) : cutoff N n = N / 4 * (1 / 8 : ℝ) ^ n := by
    rw [cutoff, pow_add, pow_mul, div_pow, one_pow]
    norm_num
    ring
  constructor
  · convert (hasSum_geometric_of_lt_one (r := 1 / 8) (by norm_num) (by norm_num)).mul_left
      ((N : ℝ) / 4) using 1
    · exact funext he
    · ring
  · convert (hasSum_geometric_of_lt_one (r := 1 / 64) (by norm_num) (by norm_num)).mul_left
      (densityCoeff * ((N : ℝ) / 4) ^ 2) using 1
    · funext n
      rw [he, mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul, mul_assoc,
        show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num]
    · unfold densityCoeff
      ring

private lemma packing_bound {R : Quaternion ℚ} (hR2 : normSq R = 2) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((⋃ n, triple R n '' bases ⌊cutoff N n⌋₊).ncard : ℝ) - Real.pi ^ 2 * (N : ℝ) ^ 2 / 21| ≤
        C * N * Real.log N ^ 2 := by
  obtain ⟨B, hB, hb⟩ := real_bases_bound
  refine ⟨2 * B, fun N hN => ?_⟩
  obtain ⟨hlin, hquad⟩ := cutoff_series N
  rw [← Real.norm_eq_abs]
  refine ((count_series hR2 N).sub hquad).norm_le_of_bounded
    (hlin.mul_left (B * (1 + Real.log N))) (fun n => ?_) |>.trans ?_
  · rw [Real.norm_eq_abs]
    exact hb N hN _ (by unfold cutoff; positivity)
      (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
  · have h : 1 / 2 ≤ Real.log N := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast hN)
      linarith [Real.log_two_gt_d9]
    have h' : 1 + Real.log N ≤ 7 * Real.log N ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ B * (N : ℝ) by positivity)]

end HurwitzPacking

open HurwitzPacking

/-- **Many disjoint geometric progressions among Hurwitz quaternions.** A Hurwitz quaternion is a
quaternion whose four rational coordinates are either all integers or all halves of odd integers;
its norm is the sum of the squares of its coordinates. For a natural number $N$ let $S(N)$ be the
set of nonzero Hurwitz quaternions of norm at most $N$. Fix a Hurwitz quaternion $R$ of norm $2$,
and for a natural number $N$ let $E(N)$ be the set of triples $(bR^{3n}, bR^{3n+1}, bR^{3n+2})$,
where $n$ is a natural number and $b$ is a Hurwitz quaternion whose norm is an odd integer at
most $N / 2^{3n+2}$. Then for every $N$, every triple in $E(N)$ has the form $(a, aR, aR^2)$ with
all three entries in $S(N)$, and two distinct triples in $E(N)$ have no entry in common.
Moreover there is a real constant $C$ such that
$$\Bigl| |E(N)| - \frac{\pi^2 N^2}{21} \Bigr| \le C N (\log N)^2$$
for every natural number $N \ge 2$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Lemma 12. -/
public theorem disjoint_progressions_hurwitz_card (R : Quaternion ℚ) (hR : R ∈ 𝐇)
    (hR2 : Quaternion.normSq R = 2) :
    let E : ℕ → Set (Quaternion ℚ × Quaternion ℚ × Quaternion ℚ) := fun N =>
      Set.ofPred fun t => ∃ n : ℕ, ∃ b ∈ 𝐇, ∃ m : ℕ, Odd m ∧
        Quaternion.normSq b = (m : ℚ) ∧ (m : ℚ) ≤ (N : ℚ) / 2 ^ (3 * n + 2) ∧
        t = (b * R ^ (3 * n), b * R ^ (3 * n + 1), b * R ^ (3 * n + 2))
    (∀ N : ℕ, ∀ t ∈ E N,
      (t.1 ∈ 𝐒 N ∧ t.2.1 ∈ 𝐒 N ∧ t.2.2 ∈ 𝐒 N ∧ t.2.1 = t.1 * R ∧ t.2.2 = t.1 * R ^ 2) ∧
      ∀ t' ∈ E N, t ≠ t' →
        Disjoint ({t.1, t.2.1, t.2.2} : Set (Quaternion ℚ)) {t'.1, t'.2.1, t'.2.2}) ∧
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((E N).ncard : ℝ) - Real.pi ^ 2 * (N : ℝ) ^ 2 / 21| ≤ C * N * Real.log N ^ 2 := by
  intro E
  constructor
  · rintro N _ ⟨n, b, hb, m, hm, he, hl, rfl⟩
    constructor
    · have h := fun {k} (hk : k ≤ 3 * n + 2) => entry_mem hR hR2 hb hm he hl hk
      exact ⟨h (by omega), h (by omega), h le_rfl, by simp [pow_succ, mul_assoc],
        by simp [pow_add, mul_assoc]⟩
    · rintro _ ⟨n', c, -, p, hp, hc, -, rfl⟩ hne
      apply Set.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨i, hi, hi', hqi⟩ := entry_index hq
      obtain ⟨j, hj, hj', hqj⟩ := entry_index hq'
      obtain ⟨hij, rfl⟩ := recover_entry hR2 hm he hp hc (hqi.symm.trans hqj)
      exact hne (by rw [show n = n' by omega])
  · have hE (N : ℕ) : E N = ⋃ n, triple R n '' bases ⌊cutoff N n⌋₊ := by
      ext t
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨n, b, hb, m, hm, he, hl, rfl⟩
        exact ⟨n, b, mem_bases.mpr ⟨hb, m, hm, he, hl⟩, rfl⟩
      · rintro ⟨n, b, hb, rfl⟩
        obtain ⟨hb, m, hm, he, hl⟩ := mem_bases.mp hb
        exact ⟨n, b, hb, m, hm, he, hl, rfl⟩
    simp_rw [hE]
    exact packing_bound hR2

end MetaMathlibExt
