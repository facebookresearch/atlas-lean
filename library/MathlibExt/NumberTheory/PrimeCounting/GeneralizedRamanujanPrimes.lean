/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.VPRamanujanNumber
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Generalized Ramanujan primes

## References

* N. Amersi, O. Beckwith, S. J. Miller, R. Ronan and J. Sondow, *Generalized Ramanujan
  Primes*, arXiv:1108.0475v4, §1, p. 2, and Theorem 2.2, p. 4.
-/

open Filter Finset

namespace MetaMathlibExt

private noncomputable abbrev pc (x : ℝ) : ℤ := Nat.primeCounting ⌊x⌋₊

private lemma pc_eq_within {x : ℝ} (hx : 0 ≤ x) :
    primeCountingWithin {p : ℕ | p.Prime} x = Nat.primeCounting ⌊x⌋₊ := by
  unfold primeCountingWithin
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [Nat.mem_primesLE, Nat.le_floor_iff hx, and_comm]

private lemma pc_mono : Monotone pc :=
  fun _ _ h => Int.ofNat_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))

private lemma pc_lt_of_prime {x y : ℝ} {q : ℕ} (hx : 0 ≤ x) (hq : q.Prime)
    (h₁ : x < q) (h₂ : (q : ℝ) ≤ y) : pc x < pc y := by
  unfold pc
  apply Int.ofNat_lt.mpr
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Nat.primesLE_mono (Nat.floor_mono (h₁.le.trans h₂)))).mpr
  refine ⟨q, Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (hx.trans (h₁.le.trans h₂))).mpr h₂, hq⟩, ?_⟩
  exact fun h => h₁.not_ge ((Nat.le_floor_iff hx).mp (Nat.mem_primesLE.mp h).1)

-- Split (cx,x] at d x. By induction, its left part eventually contains m primes;
-- the small-gap consequence of the prime number theorem supplies one more in the right part.
private lemma eventually_gap (m : ℕ) : ∀ c : ℝ, 0 < c → c < 1 →
    ∀ᶠ x : ℝ in atTop, (m : ℤ) ≤ pc x - pc (c * x) := by
  induction m with
  | zero =>
    intro c _ hc
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have := pc_mono (mul_le_of_le_one_left hx hc.le)
    omega
  | succ m ih =>
    intro c hc hc₁
    let d := (1 + c) / 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hcd : c < d := by dsimp [d]; linarith
    have hd₁ : d < 1 := by dsimp [d]; linarith
    have hind := (tendsto_id.const_mul_atTop hd).eventually
      (ih (c / d) (div_pos hc hd) ((div_lt_one hd).mpr hcd))
    filter_upwards [hind, Nat.eventually_exists_prime_mem_Ioc_sub (sub_pos.mpr hd₁),
      eventually_ge_atTop (0 : ℝ)] with x hbase ⟨q, hq, hl, hu⟩ hx
    change (m : ℤ) ≤ pc (d * x) - pc (c / d * (d * x)) at hbase
    rw [show c / d * (d * x) = c * x by field_simp] at hbase
    have hstep := pc_lt_of_prime (mul_nonneg hd.le hx) hq (by simpa using hl) hu
    omega

/-- **Generalized Ramanujan primes.** For $0<c<1$ and every positive integer $n$, there is a
least natural number $R$ such that $(cx,x]$ contains at least $n$ primes for all real $x\ge R$.
This $R$ is prime, and $\pi(R)-\pi(cR)=n$, where $\pi(y)$ counts primes at most $y$.

Source: Amersi, Beckwith, Miller, Ronan and Sondow, *Generalized Ramanujan Primes*, §1 and
Theorem 2.2. -/
public theorem exists_isVPRamanujanNumber_prime_eq (c : ℝ) (hc : 0 < c) (hc₁ : c < 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ R : ℕ, IsVPRamanujanNumber {p : ℕ | p.Prime} c⁻¹ n R ∧ R.Prime ∧
      Nat.primeCounting R - Nat.primeCounting ⌊c * R⌋₊ = n := by
  classical
  let Good (k : ℕ) := ∀ x : ℝ, (k : ℝ) ≤ x → (n : ℤ) ≤ pc x - pc (c * x)
  obtain ⟨t, ht⟩ := eventually_atTop.mp (eventually_gap n c hc hc₁)
  have hex : ∃ k, Good k := ⟨⌈t⌉₊, fun x hx => ht x ((Nat.le_ceil _).trans hx)⟩
  let R := Nat.find hex
  have hR : Good R := Nat.find_spec hex
  have hequiv (k : ℕ) : Good k ↔ ∀ x : ℝ, (k : ℝ) ≤ x →
      (n : ℤ) ≤ (primeCountingWithin {p : ℕ | p.Prime} x : ℤ) -
        primeCountingWithin {p : ℕ | p.Prime} (x / c⁻¹) := by
    unfold Good
    congr! 2 with x hx
    have hx₀ : 0 ≤ x := (Nat.cast_nonneg k).trans hx
    simp [div_inv_eq_mul, mul_comm x c, pc_eq_within hx₀, pc_eq_within (mul_nonneg hc.le hx₀), pc]
  refine ⟨R, ⟨Nat.infinite_setOfPred_prime, fun _ h => h, (one_lt_inv₀ hc).mpr hc₁,
    (hequiv R).mp hR, fun k hk _ => Nat.find_min' hex ((hequiv k).mpr hk)⟩, ?_⟩
  have hR₀ : R ≠ 0 := by
    intro hz
    have h := hR 0 (by simp [hz])
    simp [pc] at h
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hR₀
  have hbad : ¬ Good r := Nat.find_min hex (by omega : r < R)
  unfold Good at hbad
  push Not at hbad
  obtain ⟨x, hxr, hfail⟩ := hbad
  have hxR : x < R := lt_of_not_ge (fun h => hfail.not_ge (hR x h))
  have hfloor : ⌊x⌋₊ = r := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.floor_lt ((Nat.cast_nonneg r).trans hxr)).mpr
      simpa [hr] using hxR
    · exact (Nat.le_floor_iff ((Nat.cast_nonneg r).trans hxr)).mpr hxr
  have hmono := pc_mono (mul_le_mul_of_nonneg_left hxR.le hc.le)
  have hgood := hR R le_rfl
  change (Nat.primeCounting ⌊x⌋₊ : ℤ) - pc (c * x) < n at hfail
  rw [hfloor] at hfail
  have hstep : Nat.primeCounting R = Nat.primeCounting r + (if R.Prime then 1 else 0) := by
    rw [hr, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_succ]
    split <;> simp [Nat.notMem_primesLE]
  simp only [pc, Nat.floor_natCast] at hgood hmono hfail
  split at hstep
  · rename_i hp
    exact ⟨hp, by omega⟩
  · omega

end MetaMathlibExt
