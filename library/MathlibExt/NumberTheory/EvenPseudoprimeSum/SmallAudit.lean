/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Conditions

/-!
# The small primes and their orders

The least prime factor test enumerates primes below 1024. For those
passing both the residue and power checks, verify the order by testing
every smaller positive exponent. Separate calculations bound a sum
over the table and a product over the excluded primes.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

namespace Small

/-- Pairs of primes below 1024 and exponents for the odd-order test. -/
def table : List (ℕ × ℕ) :=
  [(7, 3), (23, 11), (31, 5), (47, 23), (71, 35), (73, 9), (79, 39), (89, 11), (103, 51),
    (127, 7), (151, 15), (167, 83), (191, 95), (199, 99), (223, 37), (233, 29), (239, 119),
    (263, 131), (271, 135), (311, 155), (337, 21), (359, 179), (367, 183), (383, 191),
    (431, 43), (439, 73), (463, 231), (479, 239), (487, 243), (503, 251), (599, 299),
    (601, 25), (607, 303), (631, 45), (647, 323), (719, 359), (727, 121), (743, 371),
    (751, 375), (823, 411), (839, 419), (863, 431), (881, 55), (887, 443), (911, 91),
    (919, 153), (937, 117), (967, 483), (983, 491), (991, 495)]

private def primes := (List.range 1024).filter fun p => decide (2 ≤ p ∧ p.minFac = p)

private def passes (p : ℕ) : Bool :=
  (p % 8 == 1 || p % 8 == 7) && 2 ^ ((p - 1) / Nat.gcd (p - 1) 1024) % p == 1

private def correct (q : ℕ × ℕ) : Bool :=
  let p := q.1
  let d := q.2
  decide (2 < p) && decide (Odd d) && 2 ^ d % p == 1 &&
    (List.range d).all fun k => k == 0 || 2 ^ k % p != 1

private def omitted := primes.filter fun p => !passes p

open Classical in
/-- The primes below 1024 that are not allowed. -/
def excluded : Finset ℕ :=
  (Finset.range 1024).filter fun p => p.Prime ∧ ¬Allowed p

private theorem entries : primes.filter passes = table.map Prod.fst := by decide +kernel

private theorem checked : table.all correct = true := by decide +kernel

private theorem product_check : 8 * (omitted.map fun p => p - 1).prod ≤ omitted.prod := by
  decide +kernel

private theorem sum_check :
    ((table.map Prod.fst).map fun p => (10 ^ 8 - 1) / (p - 1) + 1).sum < 43400000 := by
  decide +kernel

variable {p : ℕ}

private theorem prime_mem : p ∈ primes ↔ p < 1024 ∧ p.Prime := by
  simp [primes, Nat.prime_def_minFac]

private theorem passes_of_allowed (hp : Allowed p) (hlt : p < 1024) : passes p = true := by
  have h : 2 ^ ((p - 1) / Nat.gcd (p - 1) 1024) % p = 1 :=
    (powCriterion (B := 10) hp hlt).2.2
  simpa [passes, h] using hp.residue

/-- Each allowed prime below 1024 occurs in the table. -/
theorem mem_primes (hp : Allowed p) (hlt : p < 1024) : p ∈ table.map Prod.fst := by
  rw [← entries]
  exact List.mem_filter.mpr ⟨prime_mem.mpr ⟨hlt, hp.prime⟩, passes_of_allowed hp hlt⟩

/-- The table has no repeated prime labels. -/
theorem distinct : (table.map Prod.fst).Nodup := by
  rw [← entries]
  exact (List.nodup_range.filter _).filter _

/-- For every pair in the table, the prime is allowed and the second
entry is the order of two, by `orderOf_eq_iff`. -/
theorem entry {q : ℕ × ℕ} (hq : q ∈ table) :
    Allowed q.1 ∧ q.2 = orderOf (2 : ZMod q.1) := by
  have hm : q.1 ∈ primes.filter passes := entries.symm ▸ List.mem_map_of_mem hq
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hm
  have hp := (prime_mem.mp ha).2
  have hc := List.all_eq_true.mp checked q hq
  simp only [correct, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨⟨hlt, ho⟩, he⟩, hm⟩ := hc
  have hd : 0 < q.2 := by obtain ⟨a, h⟩ := ho; omega
  have eq : orderOf (2 : ZMod q.1) = q.2 := by
    apply (orderOf_eq_iff hd).mpr
    refine ⟨orderOf_dvd_iff_pow_eq_one.mp ((order_dvd_iff hp.one_lt).mpr he), ?_⟩
    intro k hk hpos heq
    exact ((hm k hk).resolve_left hpos.ne')
      ((order_dvd_iff hp.one_lt).mp (orderOf_dvd_iff_pow_eq_one.mpr heq))
  refine ⟨⟨hp, hlt, eq.symm ▸ ho, ?_⟩, eq.symm⟩
  simpa using (Bool.and_eq_true _ _).mp hb |>.1

/-- Every excluded label is a prime below 1024 and violates at least
one of the conditions on allowed primes. -/
theorem excluded_spec (h : p ∈ excluded) : p.Prime ∧ p < 1024 ∧ ¬Allowed p := by
  classical
  exact ⟨(Finset.mem_filter.mp h).2.1, Finset.mem_range.mp (Finset.mem_filter.mp h).1,
    (Finset.mem_filter.mp h).2.2⟩

private theorem excluded_eq : excluded = omitted.toFinset := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨hp, hlt, hn⟩ := excluded_spec h
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_mem.mpr ⟨hlt, hp⟩, ?_⟩)
    by_contra! hh
    have ht : p ∈ table.map Prod.fst := by
      rw [← entries]
      exact List.mem_filter.mpr ⟨prime_mem.mpr ⟨hlt, hp⟩, by simpa using hh⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact hn (entry hq).1
  intro h
  obtain ⟨ha, hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  obtain ⟨hlt, hp⟩ := prime_mem.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp, fun h' => by
    simp [passes_of_allowed h' hlt] at hb⟩

/-- The excluded primes give a product of `p / (p - 1)` at least eight,
in cleared form. -/
theorem excluded_product :
    8 * (∏ p ∈ excluded, (p - 1)) ≤ ∏ p ∈ excluded, p := by
  rw [excluded_eq]
  have convert (l : List ℕ) (h : l.Nodup) (he : 8 * (l.map fun p => p - 1).prod ≤ l.prod) :
      8 * (∏ p ∈ l.toFinset, (p - 1)) ≤ ∏ p ∈ l.toFinset, p := by
    rw [List.prod_toFinset _ h, List.prod_toFinset _ h, List.map_id']
    exact he
  exact convert omitted ((List.nodup_range.filter _).filter _) product_check

/-- Rounding `10^8 / (p - 1)` up for each prime in the table gives
a total below 43400000. -/
theorem rounded_sum :
    (∑ p ∈ (table.map Prod.fst).toFinset, ((10 ^ 8 - 1) / (p - 1) + 1)) < 43400000 := by
  rw [List.sum_toFinset _ distinct]
  exact sum_check

end Small

end MathlibExt.NumberTheory.EvenPseudoprimeSum
