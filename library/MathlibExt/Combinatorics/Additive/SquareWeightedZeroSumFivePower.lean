/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.Ring

/-!
# Unit-square-weighted zero sums modulo powers of five

For a positive exponent $r$, every finite sequence modulo $5^r$ with at least four unit terms
has a zero sum using a unit-square weight at every position. Modulo 5, the two signs available
at each nonzero term grow the set of attainable sums by Cauchy–Davenport. To lift, correct the
square root at one unit position by a multiple of the current power of 5.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Lemma 36 (p. 14).
* M. N. Chintamani and B. K. Moriya, *Generalizations of some zero sum theorems*, Proceedings of
  the Indian Academy of Sciences (Mathematical Sciences) 122 (2012), pp. 15–21, Lemma 2,
  cited by Paul and Paul for this result.
-/

namespace MetaMathlibExt

open scoped Pointwise

private theorem attainable_square_sums_mod_five {ι : Type*} (a : ι → ZMod 5) (s : Finset ι) :
    ∃ A : Finset (ZMod 5), min 5 (1 + (s.filter fun i => a i ≠ 0).card) ≤ A.card ∧
      ∀ t ∈ A, ∃ u : ι → ℤ, (∀ i, (u i : ZMod 5) ≠ 0) ∧
        ∑ i ∈ s, (u i : ZMod 5) ^ 2 * a i = t := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0}, by simp, ?_⟩
    intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact ⟨fun _ => 1, fun _ => by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A, hA, hw⟩ := ih
    let B : Finset (ZMod 5) := {a i, -a i}
    refine ⟨B + A, ?_, ?_⟩
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hBne : B.Nonempty := ⟨a i, Finset.mem_insert_self _ _⟩
      have hCD := ZMod.cauchy_davenport (p := 5) (by decide) hBne hAne
      by_cases ha : a i = 0
      · have hB : B.card = 1 := by simp [B, ha]
        rw [Finset.filter_insert, ite_eq_right (not_not_intro ha)]
        omega
      · have hne : a i ≠ -a i := by
          intro h
          have hzero : (2 : ZMod 5) * a i = 0 := by
            rw [two_mul]
            exact eq_neg_iff_add_eq_zero.mp h
          exact ha ((mul_eq_zero.mp hzero).resolve_left (by decide))
        have hB : B.card = 2 := by
          rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
        rw [Finset.filter_insert, ite_eq_left ha, Finset.card_insert_of_notMem]
        · omega
        · exact fun h => hi (Finset.mem_filter.mp h).1
    · intro t ht
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp ht
      obtain ⟨u, hu, hsum⟩ := hw c hc
      obtain ⟨v, hv, hvb⟩ : ∃ v : ℤ, (v : ZMod 5) ≠ 0 ∧ (v : ZMod 5) ^ 2 * a i = b := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨1, by simp, by simp⟩
        rw [Finset.mem_singleton.mp hb]
        have htwo : (2 : ZMod 5) ^ 2 = -1 := by decide
        exact ⟨2, by decide, by simp [htwo]⟩
      refine ⟨Function.update u i v, ?_, ?_⟩
      · intro j
        by_cases hji : j = i
        · simpa [hji] using hv
        · simpa [Function.update_of_ne hji] using hu j
      · rw [Finset.sum_insert hi, Function.update_self, hvb, ← hsum]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

-- Lift the root at the chosen unit term, keeping the rest of the sum fixed.
private theorem lift_unit_square_sum_mod_five (a b x : ℤ) (ha : (a : ZMod 5) ≠ 0)
    (hx : (x : ZMod 5) ≠ 0) (h : (5 : ℤ) ∣ x ^ 2 * a + b) (s : ℕ) :
    ∃ y : ℤ, (y : ZMod 5) = x ∧ (5 : ℤ) ^ (s + 1) ∣ y ^ 2 * a + b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction s with
  | zero => exact ⟨x, rfl, by simpa using h⟩
  | succ s ih =>
    obtain ⟨y, hy, q, hq⟩ := ih
    let m : ℤ := 5 ^ (s + 1)
    let d : ℤ := 2 * y * a
    have hmDiv : (5 : ℤ) ∣ m := dvd_pow_self 5 (Nat.succ_ne_zero s)
    have hm : (m : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mpr hmDiv
    have hd : (d : ZMod 5) ≠ 0 := by
      push_cast [d]
      exact mul_ne_zero (mul_ne_zero (by decide) (hy.symm ▸ hx)) ha
    let t : ℤ := ZMod.cast (-(q : ZMod 5) / (d : ZMod 5))
    have hqt : (5 : ℤ) ∣ q + d * t := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [ZMod.intCast_zmod_cast, mul_comm (d : ZMod 5), div_mul_cancel₀ _ hd, add_neg_cancel]
    refine ⟨y + m * t, by simpa [hm] using hy, ?_⟩
    have heq : (y + m * t) ^ 2 * a + b = m * (q + d * t + m * t ^ 2 * a) := by
      calc
        _ = (y ^ 2 * a + b) + m * (d * t + m * t ^ 2 * a) := by dsimp only [d]; ring
        _ = _ := by rw [hq]; ring
    rw [heq, pow_succ]
    exact mul_dvd_mul_left m (dvd_add hqt (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmDiv _) _))

/-- **Four unit terms force a unit-square-weighted zero sum modulo a power of 5.** Let $r \ge 1$
and let $U(5^r)^2$ be the set of squares of units of $\mathbb{Z}/5^r\mathbb{Z}$. If a sequence
$s_1, \dots, s_k$ in $\mathbb{Z}/5^r\mathbb{Z}$ has at least four terms, at distinct positions,
that are units, then there are $a_1, \dots, a_k \in U(5^r)^2$ with
$a_1 s_1 + \dots + a_k s_k = 0$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Lemma 36. -/
public theorem unitSquareWeightedZeroSum_modFivePower_of_four_units (r k : ℕ)
    (hr : 0 < r) (S : Fin k → ZMod (5 ^ r))
    (hunits : ∃ J : Finset (Fin k), 4 ≤ J.card ∧ ∀ i ∈ J, IsUnit (S i)) :
    HasWeightedZeroSum (unitSquareSet (5 ^ r)) S := by
  classical
  obtain ⟨J, hJ, hunit⟩ := hunits
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : NeZero (5 ^ r) := ⟨by positivity⟩
  let a : Fin k → ℤ := fun i => ZMod.cast (S i)
  have ha (i : Fin k) : (a i : ZMod (5 ^ r)) = S i := ZMod.intCast_zmod_cast _
  let red := ZMod.castHom (dvd_pow_self 5 hr.ne') (ZMod 5)
  have ha₅ (i : Fin k) (hi : i ∈ J) : (a i : ZMod 5) ≠ 0 := by
    rw [← map_intCast red, ha]
    exact ((hunit i hi).map red).ne_zero
  obtain ⟨A, hA, hw⟩ := attainable_square_sums_mod_five (fun i => (a i : ZMod 5)) Finset.univ
  have hcard := Finset.card_le_card (show J ⊆ Finset.univ.filter (fun i => (a i : ZMod 5) ≠ 0)
    from fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₅ i hi⟩)
  have hfull : A = Finset.univ := Finset.eq_univ_of_card A (by
    have hle := Finset.card_le_univ A
    rw [ZMod.card] at hle ⊢
    omega)
  obtain ⟨u, hu, hz⟩ := hw 0 (by rw [hfull]; exact Finset.mem_univ _)
  have hsum : (5 : ℤ) ∣ ∑ i, u i ^ 2 * a i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hz
  let b : ℤ := ∑ i ∈ Finset.univ.erase j, u i ^ 2 * a i
  have hbase : (5 : ℤ) ∣ u j ^ 2 * a j + b := by
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact hsum
  obtain ⟨s, hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨y, hy, hdiv⟩ := lift_unit_square_sum_mod_five (a j) b (u j) (ha₅ j hj) (hu j) hbase s
  let v := Function.update u j y
  have hv (i : Fin k) : (v i : ZMod 5) ≠ 0 := by
    by_cases hi : i = j
    · subst i
      simpa [v, hy] using hu j
    · simpa [v, Function.update_of_ne hi] using hu i
  have hfinal : (5 : ℤ) ^ r ∣ ∑ i, v i ^ 2 * a i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hr']
    have hb : ∑ i ∈ Finset.univ.erase j, v i ^ 2 * a i = b := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [v, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hvj : v j = y := by simp [v]
    rw [hb, hvj, add_comm]
    exact hdiv
  refine ⟨fun i => ((v i : ℤ) : ZMod (5 ^ r)) ^ 2, ?_, ?_⟩
  · intro i
    let : IsLocalHom red := ZMod.isLocalHom_castHom_pow hr.ne'
    refine ⟨(v i : ℤ), isUnit_of_map_unit red _ ?_, rfl⟩
    rw [map_intCast]
    exact (hv i).isUnit
  · have hzfinal := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, v i ^ 2 * a i) (5 ^ r)).mpr
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hfinal)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, ha] using hzfinal

end MetaMathlibExt
