/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelNonIntegrality
import MathlibExt.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd

/-!
# Zigzag chains of even Göbel residue walks

For a prime `p` with `p % 4 = 1` and an even natural number `l` with `l + 2 ≤ p - 1`, the
residue walk `gobelResidueWalk p l` is zigzag-below `gobelResidueWalk p (l + 2)` up to `p`.
These links form the chain
$\tilde g_0 \preceq \tilde g_2 \preceq \cdots \preceq \tilde g_{p-1}$.

## References

* Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*,
  Journal of Integer Sequences **29** (2026), Article 26.3.8, Proposition 11.
-/

namespace MetaMathlibExt

@[expose] public section

-- Each step of the walk moves by at most one.
private theorem gobelResidueWalk_next_le (p s n : ℕ) (hn : 1 ≤ n) (hsp : s < p) :
    gobelResidueWalk p s (n + 1) ≤ gobelResidueWalk p s n + 1 ∧
      gobelResidueWalk p s n ≤ gobelResidueWalk p s (n + 1) + 1 := by
  by_cases h : 0 < gobelResidueWalk p s n ∧ gobelResidueWalk p s n < p
  · rw [gobelResidueWalk_succ_of_between p s n hn h]
    have ht1 := jacobiSym.trichotomy (n : ℤ) p
    have ht2 := jacobiSym.trichotomy (gobelResidueWalk p s n : ℤ) p
    rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
      rw [h1, h2] <;> omega
  · by_cases h0 : gobelResidueWalk p s n = 0
    · rw [gobelResidueWalk_succ_of_eq_zero p s n hn h0]
      omega
    · have hpos : 0 < gobelResidueWalk p s n := Nat.pos_of_ne_zero h0
      have hnp : ¬ gobelResidueWalk p s n < p := fun hlt => h ⟨hpos, hlt⟩
      have hle := gobelResidueWalk_le p s hsp n
      have hp'' : gobelResidueWalk p s n = p := by omega
      rw [gobelResidueWalk_succ_of_eq_prime p s n hn hp'']
      omega

-- An interior value can only follow an interior value, since both endpoints absorb.
private theorem gobelResidueWalk_interior_of_next_interior (p s n : ℕ) (hn : 1 ≤ n)
    (hsp : s < p) (h0 : 0 < gobelResidueWalk p s (n + 1))
    (hlt : gobelResidueWalk p s (n + 1) < p) :
    0 < gobelResidueWalk p s n ∧ gobelResidueWalk p s n < p := by
  have hne0 : gobelResidueWalk p s n ≠ 0 := by
    intro hz
    rw [gobelResidueWalk_succ_of_eq_zero p s n hn hz] at h0
    omega
  have hle := gobelResidueWalk_le p s hsp n
  have hnep : gobelResidueWalk p s n ≠ p := by
    intro hp'
    rw [gobelResidueWalk_succ_of_eq_prime p s n hn hp'] at hlt
    omega
  exact ⟨Nat.pos_of_ne_zero hne0, by omega⟩

-- Two walks that agree at an index agree at the next index.
private theorem gobelResidueWalk_next_eq_of_eq (p l n : ℕ) (hn : 1 ≤ n) (hlp : l < p)
    (hlp2 : l + 2 < p)
    (heq : gobelResidueWalk p l n = gobelResidueWalk p (l + 2) n) :
    gobelResidueWalk p l (n + 1) = gobelResidueWalk p (l + 2) (n + 1) := by
  by_cases h : 0 < gobelResidueWalk p l n ∧ gobelResidueWalk p l n < p
  · have hB : 0 < gobelResidueWalk p (l + 2) n ∧ gobelResidueWalk p (l + 2) n < p := by
      omega
    rw [gobelResidueWalk_succ_of_between p l n hn h,
      gobelResidueWalk_succ_of_between p (l + 2) n hn hB, heq]
  · by_cases h0 : gobelResidueWalk p l n = 0
    · have hzB : gobelResidueWalk p (l + 2) n = 0 := by omega
      rw [gobelResidueWalk_succ_of_eq_zero p l n hn h0,
        gobelResidueWalk_succ_of_eq_zero p (l + 2) n hn hzB]
    · have hpos : 0 < gobelResidueWalk p l n := Nat.pos_of_ne_zero h0
      have hnp : ¬ gobelResidueWalk p l n < p := fun hlt => h ⟨hpos, hlt⟩
      have hleA := gobelResidueWalk_le p l hlp n
      have hleB := gobelResidueWalk_le p (l + 2) hlp2 n
      have hpA : gobelResidueWalk p l n = p := by omega
      have hpB : gobelResidueWalk p (l + 2) n = p := by omega
      rw [gobelResidueWalk_succ_of_eq_prime p l n hn hpA,
        gobelResidueWalk_succ_of_eq_prime p (l + 2) n hn hpB]

-- While both walks stay interior, their values keep the same parity.
private theorem gobelResidueWalk_parity_of_between (p l : ℕ) (hp : p.Prime)
    (hlt : l + 2 ≤ p - 1) (n : ℕ) (hn1 : 1 ≤ n) :
    0 < gobelResidueWalk p l n → gobelResidueWalk p l n < p →
      0 < gobelResidueWalk p (l + 2) n → gobelResidueWalk p (l + 2) n < p →
      gobelResidueWalk p l n % 2 = gobelResidueWalk p (l + 2) n % 2 := by
  have hp2 := hp.two_le
  have hlp : l < p := by omega
  have hlp2 : l + 2 < p := by omega
  induction n, hn1 using Nat.le_induction with
  | base =>
    intro hA0 hAp hB0 hBp
    simp only [gobelResidueWalk_one]
    omega
  | succ n hn1 ih =>
    intro hA0 hAp hB0 hBp
    obtain ⟨hAn0, hAnp⟩ :=
      gobelResidueWalk_interior_of_next_interior p l n hn1 hlp hA0 hAp
    obtain ⟨hBn0, hBnp⟩ :=
      gobelResidueWalk_interior_of_next_interior p (l + 2) n hn1 hlp2 hB0 hBp
    have hpar := ih hAn0 hAnp hBn0 hBnp
    have hcopA : (gobelResidueWalk p l n : ℤ).gcd p = 1 :=
      (Nat.coprime_of_lt_prime (by omega : gobelResidueWalk p l n ≠ 0) hAnp hp).symm
    have hcopB : (gobelResidueWalk p (l + 2) n : ℤ).gcd p = 1 :=
      (Nat.coprime_of_lt_prime (by omega : gobelResidueWalk p (l + 2) n ≠ 0) hBnp hp).symm
    have hstepA := gobelResidueWalk_succ_of_between p l n hn1 ⟨hAn0, hAnp⟩
    have hstepB := gobelResidueWalk_succ_of_between p (l + 2) n hn1 ⟨hBn0, hBnp⟩
    have hjA := jacobiSym.eq_one_or_neg_one hcopA
    have hjB := jacobiSym.eq_one_or_neg_one hcopB
    have hjn := jacobiSym.trichotomy (n : ℤ) p
    rw [hstepA, hstepB]
    rcases hjn with hjn | hjn | hjn <;> rcases hjA with hjA | hjA <;>
      rcases hjB with hjB | hjB <;> rw [hjn, hjA, hjB] <;> omega

-- The walk started at `l` never exceeds the walk started at `l + 2`.
private theorem gobelResidueWalk_le_of_succ_even_start (p l : ℕ) (hp : p.Prime)
    (hlt : l + 2 ≤ p - 1) (n : ℕ) (hn1 : 1 ≤ n) :
    gobelResidueWalk p l n ≤ gobelResidueWalk p (l + 2) n := by
  have hp2 := hp.two_le
  have hlp : l < p := by omega
  have hlp2 : l + 2 < p := by omega
  induction n, hn1 using Nat.le_induction with
  | base =>
    simp only [gobelResidueWalk_one]
    omega
  | succ n hn1 ih =>
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le ih
    by_cases hg0 : g = 0
    · have heq : gobelResidueWalk p l n = gobelResidueWalk p (l + 2) n := by omega
      have hnext := gobelResidueWalk_next_eq_of_eq p l n hn1 hlp hlp2 heq
      omega
    · by_cases hg1 : g = 1
      · by_cases hA0 : gobelResidueWalk p l n = 0
        · rw [gobelResidueWalk_succ_of_eq_zero p l n hn1 hA0]
          exact Nat.zero_le _
        · by_cases hBp : gobelResidueWalk p (l + 2) n = p
          · have ha := (gobelResidueWalk_next_le p l n hn1 hlp).1
            have hBnext :=
              gobelResidueWalk_succ_of_eq_prime p (l + 2) n hn1 hBp
            omega
          · have hBle := gobelResidueWalk_le p (l + 2) hlp2 n
            have hBnp : gobelResidueWalk p (l + 2) n < p := by omega
            have hAnp : gobelResidueWalk p l n < p := by omega
            have hAn0 : 0 < gobelResidueWalk p l n := by omega
            have hBn0 : 0 < gobelResidueWalk p (l + 2) n := by omega
            have hpar :=
              gobelResidueWalk_parity_of_between p l hp hlt n hn1 hAn0 hAnp hBn0 hBnp
            omega
      · have ha := (gobelResidueWalk_next_le p l n hn1 hlp).1
        have hb := (gobelResidueWalk_next_le p (l + 2) n hn1 hlp2).2
        have hg2 : 2 ≤ g := by omega
        omega

-- Once the two walks agree, they agree at every later index.
private theorem gobelResidueWalk_eq_of_eq (p l t : ℕ) (ht1 : 1 ≤ t) (hlp : l < p)
    (hlp2 : l + 2 < p)
    (hteq : gobelResidueWalk p l t = gobelResidueWalk p (l + 2) t) :
    ∀ j, t ≤ j → gobelResidueWalk p l j = gobelResidueWalk p (l + 2) j := by
  intro j htj
  induction j, htj using Nat.le_induction with
  | base => exact hteq
  | succ j htj ih =>
    have hj1 : 1 ≤ j := ht1.trans htj
    exact gobelResidueWalk_next_eq_of_eq p l j hj1 hlp hlp2 ih

-- The congruence and parity hypotheses are part of the source statement.
set_option linter.unusedVariables false in
/-- **Consecutive even residue walks form a zigzag chain when $p \equiv 1 \pmod 4$.** Let $p$
be a prime with $p \equiv 1 \pmod 4$, and for a natural number $l$ write $\tilde g_l$ for the
residue walk of $p$ starting at $l$. Then for every even natural number $l$ with
$l + 2 \le p - 1$, the walk $\tilde g_l$ is zigzag-below $\tilde g_{l+2}$ up to $p$: there is
an $m \le p$ such that $\tilde g_l(n) < \tilde g_{l+2}(n)$ for $1 \le n \le m$ and
$\tilde g_l(n) = \tilde g_{l+2}(n)$ for $m < n \le p$. Writing $A \preceq B$ when $A$ is
zigzag-below $B$ up to $p$, these links form the chain
$\tilde g_0 \preceq \tilde g_2 \preceq \cdots \preceq \tilde g_{p-1}$.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-
Göbel Sequences*, Journal of Integer Sequences 29 (2026), Article 26.3.8, Proposition 11. -/
public theorem gobelResidueWalk_even_chain_of_one_mod_four
    (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) :
    ∀ l, Even l → l + 2 ≤ p - 1 →
      IsZigzagBelow p (fun n => gobelResidueWalk p l n)
        (fun n => gobelResidueWalk p (l + 2) n)
    := by
  intro l hleven hlt
  have hp2 := hp.two_le
  have hlp : l < p := by omega
  have hlp2 : l + 2 < p := by omega
  have hmono : ∀ n, 1 ≤ n → gobelResidueWalk p l n ≤ gobelResidueWalk p (l + 2) n :=
    fun n hn => gobelResidueWalk_le_of_succ_even_start p l hp hlt n hn
  by_cases hex : ∃ n, 1 ≤ n ∧ n ≤ p ∧
      gobelResidueWalk p l n = gobelResidueWalk p (l + 2) n
  · have ht1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
    have htp : Nat.find hex ≤ p := (Nat.find_spec hex).2.1
    have hteq : gobelResidueWalk p l (Nat.find hex) =
        gobelResidueWalk p (l + 2) (Nat.find hex) := (Nat.find_spec hex).2.2
    have htail := gobelResidueWalk_eq_of_eq p l (Nat.find hex) ht1 hlp hlp2 hteq
    refine ⟨Nat.find hex - 1, by omega, ⟨?_, ?_⟩⟩
    · intro n hn1 hnm
      have hnt : n < Nat.find hex := by omega
      have hne : gobelResidueWalk p l n ≠ gobelResidueWalk p (l + 2) n := by
        intro heq
        have hle := Nat.find_min' hex ⟨hn1, by omega, heq⟩
        omega
      have hlt' : gobelResidueWalk p l n < gobelResidueWalk p (l + 2) n := by
        have hle := hmono n hn1
        omega
      dsimp only
      exact_mod_cast hlt'
    · intro n hmn hnp
      have htn : Nat.find hex ≤ n := by omega
      have heq := htail n htn
      dsimp only
      exact_mod_cast heq
  · refine ⟨p, le_rfl, ⟨?_, ?_⟩⟩
    · intro n hn1 hnm
      have hne : gobelResidueWalk p l n ≠ gobelResidueWalk p (l + 2) n :=
        fun he => hex ⟨n, hn1, by omega, he⟩
      have hlt' : gobelResidueWalk p l n < gobelResidueWalk p (l + 2) n := by
        have hle := hmono n hn1
        omega
      dsimp only
      exact_mod_cast hlt'
    · intro n hmn hnp
      omega

end

end MetaMathlibExt
