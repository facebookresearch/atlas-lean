/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Basic

/-!
# Membership in three greedy 3-subsumfree sequences

`greedySubsumfreeBelow` gives the members of a greedy `3`-subsumfree sequence
below a bound. `mem_greedySubsumfree_iff` says that a natural number `z`
is in `S_{1,2,3}`, `S_{1,3,4}` or `S_{1,4,5}` exactly when it is one of three
exceptional members or its residue modulo 23, 33 or 43 is in a fixed set
(eventually periodic membership).

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Theorem 15 (`jis-2025-25.3.8-thm-15`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Members of a greedy $3$-subsumfree sequence below a bound.** For natural numbers $x$, $y$
and $z$ (the source takes $x < y < z$), let $S_{x,y,z}$ consist of $x$, $y$, $z$ and every natural
number $n > z$ that is not a sum $a + b + c$ of members $a < b < c$ of $S_{x,y,z}$ smaller than
$n$. This definition gives, for each natural number $m$, the finite set of members of $S_{x,y,z}$
below $m$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 6. -/
public def greedySubsumfreeBelow (x y z : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 =>
    let s := greedySubsumfreeBelow x y z m
    if m = x ∨ m = y ∨ m = z ∨
        (z < m ∧ ¬ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c ∧ a + b + c = m) then
      insert m s
    else s

private theorem mem_succ_iff (x y z m k : ℕ) :
    k ∈ greedySubsumfreeBelow x y z (m + 1) ↔
      k ∈ greedySubsumfreeBelow x y z m ∨
        (k = m ∧ (m = x ∨ m = y ∨ m = z ∨
          (z < m ∧ ¬ ∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
            ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m))) := by
  simp only [greedySubsumfreeBelow]
  split
  · simp_all only [Finset.mem_insert, and_true]
    tauto
  · simp_all only
    constructor
    · intro h; exact Or.inl h
    · intro h
      rcases h with h | ⟨rfl, hc⟩
      · exact h
      · simp_all

private theorem mem_lt (x y z m k : ℕ) (h : k ∈ greedySubsumfreeBelow x y z m) : k < m := by
  induction m generalizing k with
  | zero => simp [greedySubsumfreeBelow] at h
  | succ m ih =>
    rw [mem_succ_iff] at h
    rcases h with h | ⟨rfl, _⟩
    · have := ih _ h; omega
    · omega

private theorem mem_self_succ_iff (x y z m : ℕ) :
    m ∈ greedySubsumfreeBelow x y z (m + 1) ↔
      (m = x ∨ m = y ∨ m = z ∨
        (z < m ∧ ¬ ∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
          ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m)) := by
  rw [mem_succ_iff]
  constructor
  · intro h
    rcases h with h | ⟨_, hc⟩
    · have hlt := mem_lt x y z m m h
      omega
    · exact hc
  · intro h
    exact Or.inr ⟨rfl, h⟩

private theorem mem_below_iff_cond (x y z m k : ℕ) (hkm : k < m) :
    k ∈ greedySubsumfreeBelow x y z m ↔
      (k = x ∨ k = y ∨ k = z ∨
        (z < k ∧ ¬ ∃ a ∈ greedySubsumfreeBelow x y z k, ∃ b ∈ greedySubsumfreeBelow x y z k,
          ∃ c ∈ greedySubsumfreeBelow x y z k, a < b ∧ b < c ∧ a + b + c = k)) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hkm' : k = m
    · rw [hkm']
      exact mem_self_succ_iff x y z m
    · have hkm2 : k < m := by omega
      rw [mem_succ_iff]
      constructor
      · intro h
        rcases h with h | ⟨heq, _⟩
        · exact (ih k hkm2).mp h
        · omega
      · intro h
        exact Or.inl ((ih k hkm2).mpr h)

private theorem all_mem_of_checks (x y z : ℕ) (E R : Finset ℕ) (p B : ℕ)
    (base : Finset ℕ) (pairs : Finset (ℕ × ℕ)) (hp : 0 < p)
    (hxB : x < B) (hyB : y < B) (hzB : z < B)
    (hE_lt : ∀ s ∈ E, s < B) (hE_lt_p : ∀ s ∈ E, s < p)
    (hE_sum : ∀ s1 ∈ E, ∀ s2 ∈ E, ∀ s3 ∈ E, s1 < s2 → s2 < s3 → s1 + s2 + s3 < B)
    (h0 : ¬(0 ∈ E ∨ 0 % p ∈ R))
    (hn0 : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ r3 ∈ R, (r1 + r2 + r3) % p ∉ R)
    (hn1 : ∀ s ∈ E, ∀ r1 ∈ R, ∀ r2 ∈ R, (s + r1 + r2) % p ∉ R)
    (hn2 : ∀ s1 ∈ E, ∀ s2 ∈ E, s1 ≠ s2 → ∀ r ∈ R, (s1 + s2 + r) % p ∉ R)
    (hcover : ∀ r < p, r ∉ R → ∃ q ∈ pairs, (r + p - (q.1 + q.2)) % p ∈ R)
    (hpairs : ∀ q ∈ pairs, q.1 < q.2 ∧ 0 < q.1 ∧ (q.1 + q.2) < p ∧ (q.1 + q.2) + q.2 < B ∧
      (q.1 ∈ E ∨ q.1 % p ∈ R) ∧ (q.2 ∈ E ∨ q.2 % p ∈ R))
    (hbase : ∀ m < B, (m ∈ base ↔ m ∈ E ∨ m % p ∈ R))
    (hcomp : greedySubsumfreeBelow x y z B = base) (m : ℕ) :
    m ∈ greedySubsumfreeBelow x y z (m + 1) ↔ m ∈ E ∨ m % p ∈ R := by
  have no_triple : ∀ (m : ℕ), B ≤ m → m % p ∈ R → ∀ (a b c : ℕ),
      (a ∈ E ∨ a % p ∈ R) → (b ∈ E ∨ b % p ∈ R) → (c ∈ E ∨ c % p ∈ R) →
      a < b → b < c → a + b + c = m → False := by
    intro m hmB hmR a b c ha hb hc hlt1 hlt2 hsum
    rw [← hsum, Nat.add_mod (a + b) c, Nat.add_mod a b, Nat.mod_add_mod] at hmR
    have modE (s : ℕ) (hs : s ∈ E) : s % p = s := Nat.mod_eq_of_lt (hE_lt_p s hs)
    rcases ha, hb, hc with ⟨haE | haR, hbE | hbR, hcE | hcR⟩
    · exact (Nat.not_lt_of_ge hmB) (hsum ▸ hE_sum a haE b hbE c hcE hlt1 hlt2)
    · rw [modE a haE, modE b hbE] at hmR
      exact hn2 a haE b hbE hlt1.ne _ hcR hmR
    · rw [modE a haE, modE c hcE, Nat.add_right_comm] at hmR
      exact hn2 a haE c hcE (hlt1.trans hlt2).ne _ hbR hmR
    · rw [modE a haE] at hmR
      exact hn1 a haE _ hbR _ hcR hmR
    · rw [modE b hbE, modE c hcE, Nat.add_assoc, Nat.add_comm (a % p)] at hmR
      exact hn2 b hbE c hcE hlt2.ne _ haR hmR
    · rw [modE b hbE, Nat.add_comm (a % p)] at hmR
      exact hn1 b hbE _ haR _ hcR hmR
    · rw [modE c hcE, Nat.add_comm _ c, ← Nat.add_assoc] at hmR
      exact hn1 c hcE _ haR _ hbR hmR
    · exact hn0 _ haR _ hbR _ hcR hmR
  have exists_triple : ∀ (m : ℕ), B ≤ m → m % p ∉ R →
      ∃ a b c, (a ∈ E ∨ a % p ∈ R) ∧ (b ∈ E ∨ b % p ∈ R) ∧ (c ∈ E ∨ c % p ∈ R) ∧
        a < b ∧ b < c ∧ a + b + c = m := by
    intro m hmB hmR
    obtain ⟨q, hq_mem, hq_cover⟩ := hcover (m % p) (Nat.mod_lt _ hp) hmR
    obtain ⟨hlt_ab, _, hs_lt, hsb_lt, hPa, hPb⟩ := hpairs q hq_mem
    have hle : q.1 + q.2 ≤ m := by omega
    rw [Nat.add_sub_assoc hs_lt.le, Nat.mod_add_mod, ← Nat.add_sub_assoc hs_lt.le,
      Nat.sub_add_comm hle, Nat.add_mod_right] at hq_cover
    exact ⟨q.1, q.2, m - (q.1 + q.2), hPa, hPb, Or.inr hq_cover, hlt_ab,
      Nat.lt_sub_iff_add_lt'.mpr (hsb_lt.trans_le hmB), Nat.add_sub_of_le hle⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmB : m < B
    · rw [mem_self_succ_iff, ← mem_below_iff_cond x y z B m hmB, hcomp, hbase m hmB]
    have hmB_ge := Nat.le_of_not_lt hmB
    have mem_iff (k : ℕ) (hk : k < m) :
        k ∈ greedySubsumfreeBelow x y z m ↔ k ∈ E ∨ k % p ∈ R := by
      rw [mem_below_iff_cond x y z m k hk, ← mem_self_succ_iff]
      exact ih k hk
    have hmE : m ∉ E := fun h => hmB (hE_lt m h)
    have hzm := hzB.trans_le hmB_ge
    simp only [mem_self_succ_iff, (hxB.trans_le hmB_ge).ne', (hyB.trans_le hmB_ge).ne',
      hzm.ne', hzm, hmE, false_or, true_and]
    constructor
    · intro hno
      by_contra hmR
      obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hsum⟩ := exists_triple m hmB_ge hmR
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)
      have hcm : c < m := hsum ▸ Nat.lt_add_of_pos_left (Nat.add_pos_left ha_pos b)
      have hbm := hbc.trans hcm
      exact hno ⟨a, (mem_iff a (hab.trans hbm)).mpr ha, b, (mem_iff b hbm).mpr hb,
        c, (mem_iff c hcm).mpr hc, hab, hbc, hsum⟩
    · rintro hmR ⟨a, ha, b, hb, c, hc, hab, hbc, hsum⟩
      have of_mem {k : ℕ} (hk : k ∈ greedySubsumfreeBelow x y z m) :=
        (mem_iff k (mem_lt x y z m k hk)).mp hk
      exact no_triple m hmB_ge hmR a b c (of_mem ha) (of_mem hb) (of_mem hc) hab hbc hsum

/-- **Membership in three greedy 3-subsumfree sequences.** For $x < y < z$, the greedy
$3$-subsumfree sequence $S_{x,y,z}$ consists of $x$, $y$, $z$ and every $m > z$ that is not the
sum of three different members of $S_{x,y,z}$ smaller than $m$. For every positive integer $n$:
$n \in S_{1,2,3}$ if and only if $n \in \{1, 5, 13\}$ or $n \bmod 23 \in \{2, 3, 4, 14, 15\}$;
$n \in S_{1,3,4}$ if and only if $n \in \{1, 7, 19\}$ or
$n \bmod 33 \in \{3, 4, 5, 6, 20, 21, 22\}$; and $n \in S_{1,4,5}$ if and only if
$n \in \{1, 9, 25\}$ or $n \bmod 43 \in \{4, 5, 6, 7, 8, 26, 27, 28, 29\}$.

Bosma et al. state Theorem 15 for positive integers; the extension to all natural numbers
(including `z = 0`, where both sides are false) is derived here.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Theorem 15 (`jis-2025-25.3.8-thm-15`). -/
public theorem mem_greedySubsumfree_iff {z : ℕ} :
    (z ∈ greedySubsumfreeBelow 1 2 3 (z + 1) ↔
      z ∈ ({1, 5, 13} : Finset ℕ) ∨ z % 23 ∈ ({2, 3, 4, 14, 15} : Finset ℕ)) ∧
    (z ∈ greedySubsumfreeBelow 1 3 4 (z + 1) ↔
      z ∈ ({1, 7, 19} : Finset ℕ) ∨ z % 33 ∈ ({3, 4, 5, 6, 20, 21, 22} : Finset ℕ)) ∧
    (z ∈ greedySubsumfreeBelow 1 4 5 (z + 1) ↔
      z ∈ ({1, 9, 25} : Finset ℕ) ∨ z % 43 ∈ ({4, 5, 6, 7, 8, 26, 27, 28, 29} : Finset ℕ)) := by
  have h123 := all_mem_of_checks 1 2 3 ({1, 5, 13} : Finset ℕ) ({2, 3, 4, 14, 15} : Finset ℕ)
    23 28 ({1, 2, 3, 4, 5, 13, 14, 15, 25, 26, 27} : Finset ℕ)
    ({(1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (1, 13)} : Finset (ℕ × ℕ))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) z
  have h134 := all_mem_of_checks 1 3 4 ({1, 7, 19} : Finset ℕ)
    ({3, 4, 5, 6, 20, 21, 22} : Finset ℕ) 33 40
    ({1, 3, 4, 5, 6, 7, 19, 20, 21, 22, 36, 37, 38, 39} : Finset ℕ)
    ({(5, 6), (5, 7), (6, 7), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (4, 5), (4, 6),
      (1, 19)} : Finset (ℕ × ℕ))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) z
  have h145 := all_mem_of_checks 1 4 5 ({1, 9, 25} : Finset ℕ)
    ({4, 5, 6, 7, 8, 26, 27, 28, 29} : Finset ℕ) 43 52
    ({1, 4, 5, 6, 7, 8, 9, 25, 26, 27, 28, 29, 47, 48, 49, 50, 51} : Finset ℕ)
    ({(6, 8), (7, 8), (7, 9), (8, 9), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6), (5, 6),
      (5, 7), (6, 7), (1, 25)} : Finset (ℕ × ℕ))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) z
  exact ⟨h123, h134, h145⟩

end

end MetaMathlibExt
