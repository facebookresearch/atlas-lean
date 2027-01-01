/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.RandomCover
public import MathlibExt.NumberTheory.GapCover.SmoothTail
import Mathlib.Tactic

/-!
# Completing a partial cover

For `u ≤ z ≤ v ≤ x ≤ L` and `y ≤ v u`, use residue zero on primes through `v`
outside the first draw. Each remaining positive integer through `y` is either
`z`-smooth or a prime above `v`. When the exception count permits, cover each
exception with a separate prime in `(x,L]`.
-/

open Finset

namespace MathlibExt.NumberTheory.GapCover

/-- A choice of one residue at each prime up to `x` covering `[1,y]`. -/
@[expose] public def IntervalCover (x y : ℕ) : Prop :=
  ∃ r : ℕ → ℕ, ∀ n ∈ Icc 1 y, ∃ p ∈ x.primesLE, n ≡ r p [MOD p]

variable {x y z u v h L : ℕ}

private lemma fill_exceptions (hx : x ≤ L) (r : ℕ → ℕ) (E : Finset ℕ)
    (hE : E.card ≤ (gapPrimes x L).card)
    (hr : ∀ n ∈ Icc 1 y, n ∉ E → ∃ p ∈ x.primesLE, n ≡ r p [MOD p]) :
    IntervalCover L y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := E) (β := gapPrimes x L)
    (by simpa using hE)
  let g (n : E) := (f n).val
  have hg : Function.Injective g := Subtype.val_injective.comp f.injective
  let a := Function.extend g (fun n : E => n.val) r
  refine ⟨fun p => if p ≤ x then r p else a p, ?_⟩
  intro n hn
  by_cases he : n ∈ E
  · let i : E := ⟨n, he⟩
    have hp := mem_gapPrimes.mp (f i).property
    refine ⟨g i, Nat.mem_primesLE.mpr ⟨hp.2.2, hp.1⟩, ?_⟩
    simp only [ite_eq_right (show ¬g i ≤ x from hp.2.1.not_ge)]
    unfold a
    rw [hg.extend_apply]
  · obtain ⟨p, hp, hp'⟩ := hr n hn he
    exact ⟨p, Nat.primesLE_mono hx hp, by
      simp only [ite_eq_left (Nat.mem_primesLE.mp hp).1]; exact hp'⟩

private lemma leftover_prime {n : ℕ} (hn : n ∈ Icc 1 y) (huv : u ≤ v) (hy : y ≤ v * u)
    (hs : n ∉ Nat.smoothNumbersUpTo y (z + 1))
    (hd : ∀ p ∈ v.primesLE, p ∉ gapPrimes u z → ¬p ∣ n) :
    n.Prime ∧ v < n := by
  have h := mem_Icc.mp hn
  rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers'] at hs
  have h' := mt (And.intro h.2) hs
  push Not at h'
  obtain ⟨p, hp, hpn, hz⟩ := h'
  have hlarge : v < p := by
    by_contra! hv
    exact hd p (Nat.mem_primesLE.mpr ⟨hv, hp⟩)
      (fun h => (mem_gapPrimes.mp h).2.2.not_gt hz) hpn
  obtain ⟨t, ht⟩ := hpn
  have ht' : t = 1 := by
    by_contra hne
    have ht₀ : 0 < t := Nat.pos_of_ne_zero (by intro he; simp [ht, he] at h)
    have htu : t ≤ u := by
      by_contra! hu
      have hi : v * u < p * t := Nat.mul_lt_mul_of_lt_of_lt hlarge hu
      omega
    obtain ⟨l, hl, hlt⟩ := Nat.exists_prime_and_dvd hne
    have hlu := (Nat.le_of_dvd ht₀ hlt).trans htu
    have hlv := hlu.trans huv
    exact hd l (Nat.mem_primesLE.mpr ⟨hlv, hl⟩)
      (fun h => (mem_gapPrimes.mp h).2.1.not_ge hlu)
      (ht.symm ▸ dvd_mul_of_dvd_right hlt p)
  rw [ht, ht', mul_one]
  exact ⟨hp, hlarge⟩

private lemma indicator_count (U : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, f n = 0 ∨ f n = 1) :
    (#{n ∈ U | f n = 1} : ℝ) = ∑ n ∈ U, f n := by
  rw [← sum_boole]
  exact sum_congr rfl fun n _ => by rcases hf n with h | h <;> simp [h]

private lemma draw_hits {S : Finset ℕ} (a : Draw S) (r : ℕ → ℕ)
    (hr : ∀ p : S, r p.val = (a p).val) {n : ℕ} (hn : avoids a {n} ≠ 1) :
    ∃ p ∈ S, n ≡ r p [MOD p] := by
  rw [avoids_singleton] at hn
  have h : ¬∀ p : S, (a p).val ≠ n % p.val := fun h => hn (ite_eq_left h)
  push Not at h
  obtain ⟨p, hp⟩ := h
  refine ⟨p.val, p.property, ?_⟩
  change n % p.val = r p.val % p.val
  rw [hr p, Nat.mod_eq_of_lt (a p).isLt, hp]

/-- Suppose `u ≤ z ≤ v ≤ x ≤ L` and `y ≤ v u`. Use one draw on the primes
in `(u,z]` and one on those in `(v,x]`. Count the first-draw survivors
among primes in `(v,h]` and the survivors of both draws among primes in
`(h,y]`. If these counts plus the count of `z`-smooth integers up to `y`
are at most the number of primes in `(x,L]`, the primes through `L`
cover `[1,y]` by one residue each. -/
public theorem complete_cover (hu : u ≤ z) (hz : z ≤ v) (hv : v ≤ x) (hx : x ≤ L)
    (hy : y ≤ v * u) (a : Draw (gapPrimes u z)) (c : Draw (gapPrimes v x))
    (hb : ((Nat.smoothNumbersUpTo y (z + 1)).card : ℝ) +
      ((∑ n ∈ gapPrimes v h, avoids a {n}) +
        ∑ n ∈ gapPrimes h y, avoids a {n} * avoids c {n}) ≤ (gapPrimes x L).card) :
    IntervalCover L y := by
  let S := gapPrimes u z
  let P := gapPrimes v x
  let E := Nat.smoothNumbersUpTo y (z + 1)
  let A := {n ∈ gapPrimes v h | avoids a {n} = 1}
  let C := {n ∈ gapPrimes h y | avoids a {n} * avoids c {n} = 1}
  let r (p : ℕ) := if ha : p ∈ S then (a ⟨p, ha⟩).val else
    if hc : p ∈ P then (c ⟨p, hc⟩).val else 0
  have hdis (p : P) : p.val ∉ S := fun hp =>
    (mem_gapPrimes.mp p.property).2.1.not_ge ((mem_gapPrimes.mp hp).2.2.trans hz)
  have ha (p : S) : r p.val = (a p).val := by simp [r, p.property]
  have hc (p : P) : r p.val = (c p).val := by simp [r, p.property, hdis p]
  refine fill_exceptions hx r (E ∪ (A ∪ C)) ?_ ?_
  · have hA : (A.card : ℝ) = ∑ n ∈ gapPrimes v h, avoids a {n} :=
      indicator_count _ _ (fun n => by rw [avoids_singleton]; split <;> simp)
    have hC : (C.card : ℝ) = ∑ n ∈ gapPrimes h y, avoids a {n} * avoids c {n} :=
      indicator_count _ _ (fun n => by simp only [avoids_singleton]; split_ifs <;> simp)
    refine (card_union_le ..).trans ((Nat.add_le_add_left (card_union_le A C) _).trans ?_)
    rw [← hA, ← hC] at hb
    exact_mod_cast hb
  · intro n hn hne
    simp only [mem_union, not_or] at hne
    by_cases hhit : ∃ p ∈ x.primesLE, n ≡ r p [MOD p]
    · exact hhit
    exfalso
    have hd (p : ℕ) (hp : p ∈ v.primesLE) (hnp : p ∉ S) (hpn : p ∣ n) : False := by
      have hnp' : p ∉ P := fun h =>
        (mem_gapPrimes.mp h).2.1.not_ge (Nat.mem_primesLE.mp hp).1
      refine hhit ⟨p, Nat.primesLE_mono hv hp, ?_⟩
      simp [r, hnp, hnp', Nat.ModEq, Nat.mod_eq_zero_of_dvd hpn]
    obtain ⟨hp, hvn⟩ := leftover_prime hn (hu.trans hz) hy hne.1 hd
    have has : avoids a {n} = 1 := by
      by_contra h
      obtain ⟨p, hp, he⟩ := draw_hits a r ha h
      exact hhit ⟨p, Nat.primesLE_mono (hz.trans hv) (mem_sdiff.mp hp).1, he⟩
    rcases le_or_gt n h with hl | hl
    · exact hne.2.1 (mem_filter.mpr ⟨mem_gapPrimes.mpr ⟨hp, hvn, hl⟩, has⟩)
    · have hcs : avoids c {n} = 1 := by
        by_contra h
        obtain ⟨p, hp, he⟩ := draw_hits c r hc h
        exact hhit ⟨p, (mem_sdiff.mp hp).1, he⟩
      exact hne.2.2 (mem_filter.mpr ⟨mem_gapPrimes.mpr ⟨hp, hl, (mem_Icc.mp hn).2⟩,
        by rw [has, hcs, one_mul]⟩)

end MathlibExt.NumberTheory.GapCover
