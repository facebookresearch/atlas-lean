/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.PrimePools
public import MathlibExt.NumberTheory.DisjointUnitSums.BinaryChoices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal choices for a correction modulo a prime

Fix `r ≥ 1` and `δ > 0` with `δr = 4/9` and `4δ < 1`. For sufficiently
large `T`, sums of inverses of distinct allowed factors give every residue
modulo every prime `p`, uniformly over sparse sets of reserved odd primes.
The odd part is less than `p` and at most `p^(4δ)`. The power of two is
at most `T` and is one for `p = 2`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset Filter Real
open scoped Pointwise

/-- Every member of the finite set `R` is a prime greater than two. -/
def OddPrimes (R : Finset ℕ) := ∀ q ∈ R, Nat.Prime q ∧ 2 < q

/-- No member of the finite set `R` divides `m`. -/
def Free (R : Finset ℕ) (m : ℕ) := ∀ q ∈ R, ¬ q ∣ m

variable {R : Finset ℕ} {p m n T J : ℕ} {σ : ℝ}

/-- If `R` consists of odd primes and no member divides either `m` or `n`, no member divides their
product. -/
theorem Free.mul (hm : Free R m) (hn : Free R n) (hR : OddPrimes R) : Free R (m * n) :=
  fun q hq h => ((hR q hq).1.dvd_mul.mp h).elim (hm q hq) (hn q hq)

/-- If `R` consists of odd primes, no member divides `2^j` for any natural number `j`. -/
theorem Free.two (hR : OddPrimes R) (j : ℕ) : Free R (2 ^ j) := by
  intro q hq hd
  exact (hR q hq).2.not_ge (Nat.le_of_dvd (by decide) ((hR q hq).1.dvd_of_dvd_pow hd))

/-- A factor `d = m · 2^j` with `m` positive and odd, `m < p`, `m ≤ p^σ`, and no divisor of `m` in
`R`. The power `2^j` is at most `T`, and `j = 0` if `p = 2`. -/
def Factor (R : Finset ℕ) (σ : ℝ) (T p d : ℕ) : Prop :=
  ∃ m j : ℕ, d = m * 2 ^ j ∧ 0 < m ∧ m < p ∧ (m : ℝ) ≤ (p : ℝ) ^ σ ∧
    Free R m ∧ ¬2 ∣ m ∧ 2 ^ j ≤ T ∧ (p = 2 → j = 0)

private def Part (R : Finset ℕ) (X : ℝ) (m : ℕ) :=
  0 < m ∧ ¬2 ∣ m ∧ Free R m ∧ (m : ℝ) ≤ X

private theorem part_mul {X Y : ℝ} {P Q : Finset ℕ} (hR : OddPrimes R)
    (hP : ∀ m ∈ P, Part R X m) (hQ : ∀ m ∈ Q, Part R Y m) :
    ∀ m ∈ P * Q, Part R (X * Y) m := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hm
  obtain ⟨ha₀, ha₂, ha', ha⟩ := hP a ha
  obtain ⟨hb₀, hb₂, hb', hb⟩ := hQ b hb
  exact ⟨Nat.mul_pos ha₀ hb₀, mt Nat.prime_two.dvd_mul.mp (not_or.mpr ⟨ha₂, hb₂⟩),
    ha'.mul hb' hR, by
      rw [Nat.cast_mul]
      exact mul_le_mul ha hb (by positivity) ((Nat.cast_nonneg _).trans ha)⟩

private theorem part_products {X : ℝ} (hx : 20 ≤ X) (hR : OddPrimes R) :
    ∀ m ∈ products (window X \ R), Part R (X ^ 4) m := by
  have hP (m) (hm : m ∈ window X \ R) : Part R X m := by
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hp, hl, hu⟩ := (mem_window (by linarith)).mp h
    have h2 : 2 < m := by exact_mod_cast (show (2 : ℝ) < m by linarith)
    refine ⟨hp.pos, ?_, ?_, hu⟩
    · exact fun e => h2.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp e)
    intro q hq hd
    exact hn (((Nat.prime_dvd_prime_iff_eq (hR q hq).1 hp).mp hd) ▸ hq)
  have h₂ := part_mul hR hP hP
  intro m hm
  rcases mem_union.mp hm with h | h
  · simpa only [show X * X * (X * X) = X ^ 4 by ring] using part_mul hR h₂ h₂ m h
  · obtain ⟨ha, hb, hc, hd⟩ := h₂ m h
    rw [← sq] at hd
    exact ⟨ha, hb, hc, hd.trans (pow_le_pow_right₀ (by linarith) (by decide))⟩

private theorem large_choices {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hd : 0 < δ)
    (he : δ * r = 4 / 9) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ R : Finset ℕ, OddPrimes R → Sparse R →
      ∃ M : Finset ℕ, (∀ m ∈ M, Part R ((p : ℝ) ^ (4 * δ)) m) ∧
        ∀ x : ZMod p, ∃ f : ℕ → ℕ, (∀ m, f m ≤ budget r) ∧
          ∑ m ∈ M, (f m : ZMod p) * (m : ZMod p)⁻¹ = x := by
  have ht := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (available r), ht.eventually (eventually_ge_atTop 20),
    seed_bounds hr hd he] with p hp hx h
  intro inst R hR hs
  let X := (p : ℝ) ^ δ
  let P := window X \ R
  have hP : P ⊆ ⌊X⌋₊.primesLE :=
    (sdiff_subset (s := window X) (t := R)).trans sdiff_subset
  obtain ⟨hb, hu, hl⟩ := h P hP (hp R hs)
  refine ⟨products P, ?_, coefficient_cover hb hu hl⟩
  rw [mul_comm (4 : ℝ), show (4 : ℝ) = ↑(4 : ℕ) by norm_num, rpow_mul_natCast (by positivity)]
  exact part_products hx hR

private theorem choices [Fact p.Prime] (hp : p ≠ 2) (hσ : σ < 1)
    (hJ : 2 ^ J ≤ T) {M : Finset ℕ} (hm : ∀ m ∈ M, Part R ((p : ℝ) ^ σ) m)
    (hc : ∀ x : ZMod p, ∃ f : ℕ → ℕ, (∀ n, f n ≤ 2 ^ J) ∧
      ∑ n ∈ M, (f n : ZMod p) * (n : ZMod p)⁻¹ = x) (x : ZMod p) :
    ∃ S : Finset ℕ, (∀ d ∈ S, Factor R σ T p d) ∧ ∑ d ∈ S, (d : ZMod p)⁻¹ = x := by
  have h := (Fact.out : p.Prime)
  have hp' : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    exact mt (Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp hp
  obtain ⟨S, hS, hs⟩ := binary_cover hp' M (fun m hm' => (hm m hm').2.1) hc x
  refine ⟨S, fun d hd => ?_, hs⟩
  obtain ⟨m, hM, j, hj, rfl⟩ := hS d hd
  obtain ⟨hm₀, hm₂, hf, hu⟩ := hm m hM
  have hlt := hu.trans_lt (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast h.one_lt) hσ)
  rw [rpow_one] at hlt
  exact ⟨m, j, rfl, hm₀, by exact_mod_cast hlt, hu, hf, hm₂,
    (Nat.pow_le_pow_right (by decide) hj).trans hJ, fun e => (hp e).elim⟩

/-- For every sparse set `R` of odd primes and every prime `p`, each residue modulo `p` is a sum
of inverses of a finite set of distinct natural numbers `d` satisfying `Factor R σ T p d`. -/
def Supply (σ : ℝ) (T : ℕ) : Prop :=
  ∀ R : Finset ℕ, OddPrimes R → Sparse R → ∀ p : ℕ, ∀ [Fact p.Prime], ∀ x : ZMod p,
    ∃ S : Finset ℕ, (∀ d ∈ S, Factor R σ T p d) ∧ ∑ d ∈ S, (d : ZMod p)⁻¹ = x

/-- For a natural number `r ≥ 1` and a real `δ > 0` with `δr = 4/9` and `4δ < 1`, all sufficiently
large natural cutoffs `T` satisfy `Supply (4 * δ) T` for every sparse set of odd primes and every
prime modulus. -/
theorem supply_of_exponent {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hd : 0 < δ)
    (he : δ * r = 4 / 9) (hσ : 4 * δ < 1) : ∀ᶠ T : ℕ in atTop, Supply (4 * δ) T := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (large_choices hr hd he)
  let J := max N (budget r)
  have hJ := Nat.lt_two_pow_self (n := J)
  filter_upwards [eventually_ge_atTop (2 ^ J)] with T hT
  intro R hR hs p inst x
  have hp := (Fact.out : p.Prime)
  have h1 : Part R ((p : ℝ) ^ (4 * δ)) 1 :=
    ⟨one_pos, by decide, fun q hq => (hR q hq).1.not_dvd_one, by
      rw [Nat.cast_one]
      exact one_le_rpow (by exact_mod_cast hp.one_le) (by positivity)⟩
  by_cases h2 : p = 2
  · subst p
    have hx := x.val_lt
    rcases Nat.eq_zero_or_pos x.val with hz | hz
    · refine ⟨∅, by simp, ?_⟩
      simpa [hz] using (ZMod.natCast_zmod_val x)
    · have he : x.val = 1 := by omega
      refine ⟨{1}, ?_, ?_⟩
      · intro d hd
        obtain rfl := mem_singleton.mp hd
        exact ⟨1, 0, by simp, one_pos, by decide, h1.2.2.2, h1.2.2.1, h1.2.1, by
          simp only [pow_zero]; exact (Nat.one_le_pow J 2 (by decide)).trans hT, fun _ => rfl⟩
      · simpa [he] using (ZMod.natCast_zmod_val x)
  by_cases h : N ≤ p
  · obtain ⟨M, hm, hc⟩ := hN p h R hR hs
    refine choices h2 hσ hT hm (fun a => ?_) x
    obtain ⟨f, hf, he⟩ := hc a
    exact ⟨f, fun m => (hf m).trans ((le_max_right _ _).trans hJ.le), he⟩
  refine choices h2 hσ hT (M := {1}) (by simpa) (fun a => ?_) x
  refine ⟨fun _ => a.val, fun _ => ?_, by simp⟩
  exact a.val_lt.le.trans ((le_of_not_ge h).trans ((le_max_left _ _).trans hJ.le))

end MathlibExt.NumberTheory.DisjointUnitSums
