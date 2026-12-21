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

private theorem add_add_mod (a b c p : ℕ) : (a + b + c) % p = (a % p + b % p + c % p) % p := by
  rw [Nat.add_mod (a + b) c p, Nat.add_mod a b p, Nat.mod_add_mod]

private theorem sub_mod_eq (m s p : ℕ) (hp : 0 < p) (hs : s < p) (hle : s ≤ m) :
    (m - s) % p = (m % p + p - s) % p := by
  have hm : m - s + s = m := Nat.sub_add_cancel hle
  have hs_mod : s % p = s := Nat.mod_eq_of_lt hs
  have ht_lt : (m - s) % p < p := Nat.mod_lt _ hp
  have hmod : ((m - s) % p + s) % p = m % p := by
    have h1 : (m - s + s) % p = m % p := by rw [hm]
    have h2 : (m - s + s) % p = ((m - s) % p + s % p) % p := Nat.add_mod (m - s) s p
    rw [hs_mod] at h2
    rw [h1] at h2
    exact h2.symm
  by_cases hle2 : (m - s) % p + s < p
  · have h3 : ((m - s) % p + s) % p = (m - s) % p + s := Nat.mod_eq_of_lt hle2
    rw [h3] at hmod
    have h4 : m % p + p - s = (m - s) % p + p := by omega
    rw [h4]
    have h7 : (m - s) % p + p = (m - s) % p + p * 1 := by omega
    rw [h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_lt]
  · have hge : p ≤ (m - s) % p + s := by omega
    have hsub_lt : (m - s) % p + s - p < p := by omega
    have h11 : ((m - s) % p + s) % p = (((m - s) % p + s - p) + p) % p := by
      congr 1
      omega
    have hmod2 : ((m - s) % p + s) % p = (m - s) % p + s - p := by
      rw [h11]
      have h12 : (m - s) % p + s - p + p = ((m - s) % p + s - p) + p * 1 := by omega
      rw [h12, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod2] at hmod
    have h9 : m % p + p - s = (m - s) % p := by omega
    rw [h9, Nat.mod_eq_of_lt ht_lt]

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
    have hmod : (a + b + c) % p = (a % p + b % p + c % p) % p := add_add_mod a b c p
    have hsum_mod : (a % p + b % p + c % p) % p = m % p := by
      rw [← hmod, hsum]
    rcases ha with haE | haR
    · rcases hb with hbE | hbR
      · rcases hc with hcE | hcR
        · have hsum_lt := hE_sum a haE b hbE c hcE hlt1 hlt2
          omega
        · have hab : a ≠ b := ne_of_lt hlt1
          have ha_lt : a < p := hE_lt_p a haE
          have hb_lt : b < p := hE_lt_p b hbE
          have ha_mod : a % p = a := Nat.mod_eq_of_lt ha_lt
          have hb_mod : b % p = b := Nat.mod_eq_of_lt hb_lt
          rw [ha_mod, hb_mod] at hsum_mod
          have hmem : (a + b + c % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn2 a haE b hbE hab _ hcR) hmem
      · rcases hc with hcE | hcR
        · have hac : a ≠ c := by omega
          have ha_lt : a < p := hE_lt_p a haE
          have hc_lt : c < p := hE_lt_p c hcE
          have ha_mod : a % p = a := Nat.mod_eq_of_lt ha_lt
          have hc_mod : c % p = c := Nat.mod_eq_of_lt hc_lt
          rw [ha_mod, hc_mod] at hsum_mod
          have hcomm : a + b % p + c = a + c + b % p := by omega
          rw [hcomm] at hsum_mod
          have hmem : (a + c + b % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn2 a haE c hcE hac _ hbR) hmem
        · have ha_lt : a < p := hE_lt_p a haE
          have ha_mod : a % p = a := Nat.mod_eq_of_lt ha_lt
          rw [ha_mod] at hsum_mod
          have hmem : (a + b % p + c % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn1 a haE _ hbR _ hcR) hmem
    · rcases hb with hbE | hbR
      · rcases hc with hcE | hcR
        · have hbc : b ≠ c := ne_of_lt hlt2
          have hb_lt : b < p := hE_lt_p b hbE
          have hc_lt : c < p := hE_lt_p c hcE
          have hb_mod : b % p = b := Nat.mod_eq_of_lt hb_lt
          have hc_mod : c % p = c := Nat.mod_eq_of_lt hc_lt
          rw [hb_mod, hc_mod] at hsum_mod
          have hcomm : a % p + b + c = b + c + a % p := by omega
          rw [hcomm] at hsum_mod
          have hmem : (b + c + a % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn2 b hbE c hcE hbc _ haR) hmem
        · have hb_lt : b < p := hE_lt_p b hbE
          have hb_mod : b % p = b := Nat.mod_eq_of_lt hb_lt
          rw [hb_mod] at hsum_mod
          have hcomm : a % p + b + c % p = b + a % p + c % p := by omega
          rw [hcomm] at hsum_mod
          have hmem : (b + a % p + c % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn1 b hbE _ haR _ hcR) hmem
      · rcases hc with hcE | hcR
        · have hc_lt : c < p := hE_lt_p c hcE
          have hc_mod : c % p = c := Nat.mod_eq_of_lt hc_lt
          rw [hc_mod] at hsum_mod
          have hcomm : a % p + b % p + c = c + a % p + b % p := by omega
          rw [hcomm] at hsum_mod
          have hmem : (c + a % p + b % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn1 c hcE _ haR _ hbR) hmem
        · have hmem : (a % p + b % p + c % p) % p ∈ R := by
            rw [hsum_mod]; exact hmR
          exact (hn0 _ haR _ hbR _ hcR) hmem
  have exists_triple : ∀ (m : ℕ), B ≤ m → m % p ∉ R →
      ∃ a b c, (a ∈ E ∨ a % p ∈ R) ∧ (b ∈ E ∨ b % p ∈ R) ∧ (c ∈ E ∨ c % p ∈ R) ∧
        a < b ∧ b < c ∧ a + b + c = m := by
    intro m hmB hmR
    have hmod_lt : m % p < p := Nat.mod_lt _ hp
    obtain ⟨q, hq_mem, hq_cover⟩ := hcover (m % p) hmod_lt hmR
    obtain ⟨hlt_ab, _, hs_lt, hsb_lt, hPa, hPb⟩ := hpairs q hq_mem
    have hle : q.1 + q.2 ≤ m := by omega
    have hsub_mod : (m - (q.1 + q.2)) % p = (m % p + p - (q.1 + q.2)) % p :=
      sub_mod_eq m (q.1 + q.2) p hp hs_lt hle
    have hPc_mod : (m - (q.1 + q.2)) % p ∈ R := by
      rw [hsub_mod]; exact hq_cover
    have hPc : (m - (q.1 + q.2)) ∈ E ∨ (m - (q.1 + q.2)) % p ∈ R := Or.inr hPc_mod
    have hlt_bc : q.2 < m - (q.1 + q.2) := by omega
    have hsum : q.1 + q.2 + (m - (q.1 + q.2)) = m := by omega
    exact ⟨q.1, q.2, m - (q.1 + q.2), hPa, hPb, hPc, hlt_ab, hlt_bc, hsum⟩
  have pos : ∀ (k : ℕ), (k ∈ E ∨ k % p ∈ R) → 0 < k := by
    intro k hk
    by_contra hneg
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    exact h0 hk
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmB : m < B
    · have h_self := mem_self_succ_iff x y z m
      have h_below := mem_below_iff_cond x y z B m hmB
      have h_eq : m ∈ greedySubsumfreeBelow x y z (m + 1) ↔
          m ∈ greedySubsumfreeBelow x y z B := h_self.trans h_below.symm
      have h_comp : m ∈ greedySubsumfreeBelow x y z B ↔ m ∈ base := by
        rw [hcomp]
      have h_base := hbase m hmB
      exact h_eq.trans (h_comp.trans h_base)
    · have hmB_ge : B ≤ m := by omega
      have h_periodic : (m ∈ E ∨ m % p ∈ R) ↔
          ¬ ∃ a b c, (a ∈ E ∨ a % p ∈ R) ∧ (b ∈ E ∨ b % p ∈ R) ∧
            (c ∈ E ∨ c % p ∈ R) ∧ a < b ∧ b < c ∧ a + b + c = m := by
        constructor
        · intro hP hTriple
          have hmR : m % p ∈ R := by
            rcases hP with hE | hR
            · have hlt := hE_lt m hE
              have hfalse : False := by omega
              exact hfalse.elim
            · exact hR
          obtain ⟨a, b, c, ha, hb, hc, hlt1, hlt2, hsum⟩ := hTriple
          exact no_triple m hmB_ge hmR a b c ha hb hc hlt1 hlt2 hsum
        · intro hno
          by_contra hneg
          have hnotR : m % p ∉ R := (not_or.mp hneg).2
          have hTriple := exists_triple m hmB_ge hnotR
          exact hno hTriple
      have h_triple : (∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
            ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m) ↔
          (∃ a b c, (a ∈ E ∨ a % p ∈ R) ∧ (b ∈ E ∨ b % p ∈ R) ∧
            (c ∈ E ∨ c % p ∈ R) ∧ a < b ∧ b < c ∧ a + b + c = m) := by
        constructor
        · intro hG
          obtain ⟨a, ha_mem, b, hb_mem, c, hc_mem, hlt1, hlt2, hsum⟩ := hG
          have ham : a < m := mem_lt x y z m a ha_mem
          have hbm : b < m := mem_lt x y z m b hb_mem
          have hcm : c < m := mem_lt x y z m c hc_mem
          have ha_self : a ∈ greedySubsumfreeBelow x y z (a + 1) := by
            have h1 := (mem_below_iff_cond x y z m a ham).mp ha_mem
            exact (mem_below_iff_cond x y z (a + 1) a (Nat.lt_succ_self a)).mpr h1
          have hb_self : b ∈ greedySubsumfreeBelow x y z (b + 1) := by
            have h1 := (mem_below_iff_cond x y z m b hbm).mp hb_mem
            exact (mem_below_iff_cond x y z (b + 1) b (Nat.lt_succ_self b)).mpr h1
          have hc_self : c ∈ greedySubsumfreeBelow x y z (c + 1) := by
            have h1 := (mem_below_iff_cond x y z m c hcm).mp hc_mem
            exact (mem_below_iff_cond x y z (c + 1) c (Nat.lt_succ_self c)).mpr h1
          have haP := (ih a ham).mp ha_self
          have hbP := (ih b hbm).mp hb_self
          have hcP := (ih c hcm).mp hc_self
          exact ⟨a, b, c, haP, hbP, hcP, hlt1, hlt2, hsum⟩
        · intro hP
          obtain ⟨a, b, c, haP, hbP, hcP, hlt1, hlt2, hsum⟩ := hP
          have ha_pos := pos a haP
          have hb_pos := pos b hbP
          have hc_pos := pos c hcP
          have ham : a < m := by omega
          have hbm : b < m := by omega
          have hcm : c < m := by omega
          have ha_self : a ∈ greedySubsumfreeBelow x y z (a + 1) := (ih a ham).mpr haP
          have hb_self : b ∈ greedySubsumfreeBelow x y z (b + 1) := (ih b hbm).mpr hbP
          have hc_self : c ∈ greedySubsumfreeBelow x y z (c + 1) := (ih c hcm).mpr hcP
          have ha_mem : a ∈ greedySubsumfreeBelow x y z m := by
            have h1 := (mem_below_iff_cond x y z (a + 1) a (Nat.lt_succ_self a)).mp ha_self
            exact (mem_below_iff_cond x y z m a ham).mpr h1
          have hb_mem : b ∈ greedySubsumfreeBelow x y z m := by
            have h1 := (mem_below_iff_cond x y z (b + 1) b (Nat.lt_succ_self b)).mp hb_self
            exact (mem_below_iff_cond x y z m b hbm).mpr h1
          have hc_mem : c ∈ greedySubsumfreeBelow x y z m := by
            have h1 := (mem_below_iff_cond x y z (c + 1) c (Nat.lt_succ_self c)).mp hc_self
            exact (mem_below_iff_cond x y z m c hcm).mpr h1
          exact ⟨a, ha_mem, b, hb_mem, c, hc_mem, hlt1, hlt2, hsum⟩
      have h_self := mem_self_succ_iff x y z m
      have hm1 : m ≠ x := by omega
      have hm2 : m ≠ y := by omega
      have hm3' : m ≠ z := by omega
      have hm3 : z < m := by omega
      have h_cond : (m = x ∨ m = y ∨ m = z ∨
          (z < m ∧ ¬ ∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
            ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m)) ↔
          ¬ ∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
            ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m := by
        simp [hm1, hm2, hm3', hm3]
      have h1 : m ∈ greedySubsumfreeBelow x y z (m + 1) ↔
          ¬ ∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
            ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m :=
        h_self.trans h_cond
      have h2 : (¬ ∃ a ∈ greedySubsumfreeBelow x y z m, ∃ b ∈ greedySubsumfreeBelow x y z m,
            ∃ c ∈ greedySubsumfreeBelow x y z m, a < b ∧ b < c ∧ a + b + c = m) ↔
          ¬ ∃ a b c, (a ∈ E ∨ a % p ∈ R) ∧ (b ∈ E ∨ b % p ∈ R) ∧
            (c ∈ E ∨ c % p ∈ R) ∧ a < b ∧ b < c ∧ a + b + c = m :=
        not_congr h_triple
      exact h1.trans (h2.trans h_periodic.symm)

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
