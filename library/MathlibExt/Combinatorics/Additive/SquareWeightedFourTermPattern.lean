/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four-term square-weighted obstruction at even prime powers

For a prime $p$, a positive even exponent $r$, and units $w_1,w_2,u$ modulo $p^r$,
assume that $(w_1,w_2)$ reduces to a pair with no nonzero-square-weighted zero-sum
subsequence modulo $p$. Then $(uw_1,uw_2,pw_1,pw_2)$ has none modulo $p^r$ either.
The source excludes a weighted zero sum using both entries of the reduced pair. That
is equivalent here: a reduced unit cannot give a singleton sum with a nonzero weight.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Lemma 25 (p. 10); its published proof uses Lemma 4.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf
* `MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound`:
  `dvd_roots_of_square_pair_sum` and `pow_dvd_roots_of_two_scaled_square_pairs` give the
  descent on square roots used here, instead of comparing the least weight valuations.
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Four-term sequences without square-weighted zero-sum subsequences.** Let $p$ be a prime and
$r$ a nonzero even natural number, and write $S(m)$ for the set of nonzero squares in
$\mathbb{Z}/m\mathbb{Z}$. Let $w_1, w_2, u$ be units of $\mathbb{Z}/p^r\mathbb{Z}$ such that the
reduction $(w_1 \bmod p, w_2 \bmod p)$ has no $S(p)$-weighted zero-sum subsequence. Then the
sequence $(u w_1, u w_2, p w_1, p w_2)$ in $\mathbb{Z}/p^r\mathbb{Z}$ has no $S(p^r)$-weighted
zero-sum subsequence.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Lemma 25. -/
public theorem no_squareWeightedSubseq_fourTerm_pattern (p r : ℕ)
    (hp : p.Prime) (hr0 : r ≠ 0) (hrEven : Even r)
    (w₁ w₂ u : ZMod (p ^ r)) (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂)
    (hu : IsUnit u)
    (hred : ¬HasWeightedZeroSumSubseq (squareSet p)
      (fun i : Fin 2 => (ZMod.cast (![w₁, w₂] i) : ZMod p))) :
    ¬HasWeightedZeroSumSubseq (squareSet (p ^ r))
      ![u * w₁, u * w₂, (p : ZMod (p ^ r)) * w₁, (p : ZMod (p ^ r)) * w₂] := by
  obtain ⟨k, rfl⟩ := hrEven
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ (k + k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨v, rfl⟩ := hu
  let d := (↑(v⁻¹) : ZMod (p ^ (k + k))).val
  have hd : ¬ p ∣ d := by
    intro h
    let f := ZMod.castHom (dvd_pow_self p hr0) (ZMod p)
    have hz : f (↑(v⁻¹) : ZMod (p ^ (k + k))) = 0 := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact ((v⁻¹).isUnit.map f).ne_zero hz
  intro h
  obtain ⟨J, hJ, a, ha, hsum⟩ := h
  -- Multiplication by the inverse unit makes the two scales `1` and `p * d`.
  let t : Fin 4 → ℕ := ![w₁.val, w₂.val, p * d * w₁.val, p * d * w₂.val]
  have ht (i : Fin 4) : (t i : ZMod (p ^ (k + k))) =
      (↑(v⁻¹) : ZMod (p ^ (k + k))) *
        ![(v : ZMod (p ^ (k + k))) * w₁, (v : ZMod (p ^ (k + k))) * w₂,
          (p : ZMod (p ^ (k + k))) * w₁, (p : ZMod (p ^ (k + k))) * w₂] i := by
    fin_cases i <;> simp [t, d, ← mul_assoc, mul_comm]
  have hsum' : ∑ i ∈ J, a i * (t i : ZMod (p ^ (k + k))) = 0 := by
    rw [← mul_zero (↑(v⁻¹) : ZMod (p ^ (k + k))), ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i]
    ring
  -- Pad the chosen square roots by zero at unselected positions.
  have hroot (i : Fin 4) : ∃ z : ℕ,
      (z : ZMod (p ^ (k + k))) ^ 2 = if i ∈ J then a i else 0 := by
    by_cases hi : i ∈ J
    · obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (ha i hi)
      exact ⟨y.val, by simp [hi, hy]⟩
    · exact ⟨0, by simp [hi]⟩
  choose z hz using hroot
  have hnat : p ^ (k + k) ∣ ∑ i, z i ^ 2 * t i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hz]
    calc
      _ = ∑ i, if i ∈ J then a i * (t i : ZMod (p ^ (k + k))) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      _ = 0 := by rwa [Finset.sum_ite_mem, Finset.univ_inter]
  have hnormalized :
      p ^ (k * 2) ∣ z 0 ^ 2 * w₁.val + z 1 ^ 2 * w₂.val +
        (p * d) * (z 2 ^ 2 * w₁.val + z 3 ^ 2 * w₂.val) := by
    rw [Nat.mul_two]
    convert hnat using 1
    simp [t, Fin.sum_univ_succ]
    ring
  have hpair : ¬ HasWeightedZeroSumSubseq (squareSet p)
      ![(w₁.val : ZMod p), (w₂.val : ZMod p)] := by
    convert hred using 2
    funext i
    fin_cases i <;> exact (ZMod.cast_eq_val _).symm
  obtain ⟨h₀, h₁, h₂, h₃⟩ := pow_dvd_roots_of_two_scaled_square_pairs hp hd
    (fun _ _ h => dvd_roots_of_square_pair_sum hpair h) k _ _ _ _ hnormalized
  obtain ⟨i, hi⟩ := hJ
  have hzi : p ^ k ∣ z i := by fin_cases i; exacts [h₀, h₁, h₂, h₃]
  have hzero : (z i : ZMod (p ^ (k + k))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← Nat.mul_two, pow_mul]
    exact pow_dvd_pow_of_dvd hzi 2
  exact (mem_squareSet_iff.mp (ha i hi)).1 ((ite_eq_left hi ▸ hz i).symm.trans hzero)

end MetaMathlibExt
