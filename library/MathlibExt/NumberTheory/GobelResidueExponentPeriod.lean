/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PowModTotient

/-!
# Periodicity of Göbel residues in the exponent

For prime `p`, seeds congruent modulo `p ^ r` give equal residues at positive indices when
exponents are equal or are both at least `r` and congruent modulo `Nat.totient (p ^ r)`.

## References

* Hibiki Gima, Toshiki Matsusaka, Taichi Miyazaki, and Shunta Yara, *On Integrality and Asymptotic
  Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1,
  Lemma 5 (3)–(4), pp. 5–6, and Appendix A, Definition 21, p. 14.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Matsusaka/matsusaka4.pdf
* Yuh Kobayashi and Shin-ichiro Seki, *On the Length over Which k-Göbel Sequences Remain Integers*,
  INTEGERS 26 (2026), Article A23, Section 2, Lemma 3 and the seed-two residue recurrence.
* Rinnosuke Matsuhira, Toshiki Matsusaka and Koki Tsuchida, *How long can k-Göbel sequences
  remain integers?*, Amer. Math. Monthly 131 (2024), 784–793, Definition 9 and Proposition 12,
  the source of the residue recursion and exponent periodicity credited by both papers above.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Residue sequence for a general Göbel seed.** Fix natural numbers `k`, `l`, `p` and `r`,
and write $\nu_p(m)$ for `padicValNat p m`. Index `0` is the unused value `none`, and index `1`
is `some (l % p ^ r)`.

For $n \ge 2$, if the value at $n-1$ is `none`, the value at $n$ is also `none`. Otherwise,
write `some a` for the value at $n-1$ and let $N$ be the least nonnegative residue of
$(n-1)a+a^k$ modulo $p^{r-\nu_p((n-1)!)}$. If $p^{\nu_p(n)}$ does not divide $N$, the value at
$n$ is `none`. Otherwise it is `some` of the least nonnegative residue of $(N/p^{\nu_p(n)})c$
modulo $p^{r-\nu_p(n!)}$, where $c$ is the modular inverse of $n/p^{\nu_p(n)}$ in that modulus.
The intended range is prime `p` and $n \ge 1$ with $\nu_p(n!) \le r$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic Behavior of the
(k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1, Appendix A,
Definition 21 (after Matsuhira, Matsusaka, and Tsuchida, Definition 9). -/
public def gobelResidueWithSeed (k l p r : ℕ) : ℕ → Option ℕ
  | 0 => none
  | 1 => some (l % p ^ r)
  | n + 2 =>
    match gobelResidueWithSeed k l p r (n + 1) with
    | none => none
    | some a =>
      let N := (((n + 1 : ℕ) : ZMod (p ^ (r - padicValNat p (n + 1).factorial))) * a +
        (a : ZMod (p ^ (r - padicValNat p (n + 1).factorial))) ^ k).val
      if N % p ^ padicValNat p (n + 2) ≠ 0 then none
      else
        some ((N / p ^ padicValNat p (n + 2) *
          (((n + 2) / p ^ padicValNat p (n + 2) :
            ZMod (p ^ (r - padicValNat p (n + 2).factorial)))⁻¹).val) %
            p ^ (r - padicValNat p (n + 2).factorial))

/-- **Residue sequence of the $k$-Göbel sequence.** Fix natural numbers $k$, $p$, $r$ and write
$\nu_p$ for the $p$-adic valuation. The residue sequence $g_{k,p,r}(n)$, meant for $n \ge 1$ with
$\nu_p(n!) \le r$, takes values in $\mathbb{Z}/p^{r - \nu_p(n!)}\mathbb{Z} \cup \{F\}$, where $F$
is a failure value; a residue class is represented by its least nonnegative representative. It
is defined by $g_{k,p,r}(0) = F$, $g_{k,p,r}(1) = 2 \bmod p^r$ and, for $n \ge 2$, as follows.
If $g_{k,p,r}(n-1) = F$ then $g_{k,p,r}(n) = F$. Otherwise let $g_{k,p,r}(n-1) = a$ and let $N$
be the least nonnegative residue of $(n-1)a + a^k$ modulo $p^{r - \nu_p((n-1)!)}$, with $a^k$
computed by modular exponentiation. If $N \not\equiv 0 \pmod{p^{\nu_p(n)}}$ then
$g_{k,p,r}(n) = F$; otherwise $g_{k,p,r}(n) = (N/p^{\nu_p(n)}) \cdot c \bmod p^{r - \nu_p(n!)}$,
where $c$ is the inverse of the quotient $n/p^{\nu_p(n)}$ modulo $p^{r - \nu_p(n!)}$ (it exists
when $p$ is prime; when no inverse exists, $c$ is the junk value that Mathlib's inverse in
$\mathbb{Z}/p^{r - \nu_p(n!)}\mathbb{Z}$ returns, which need not be $0$).

For a prime $p$ with $\nu_p(n!) \le r$ we have $\nu_p(n) + (r - \nu_p(n!)) = r - \nu_p((n-1)!)$,
so the reduction keeps exactly the information both the divisibility test and the next residue
need, and the recursion agrees with the source's, which tests and divides $(n-1)a + a^k$ itself.
Values with $\nu_p(n!) > r$ and at $n = 0$ are junk and never used.

Source: Yuh Kobayashi and Shin-ichiro Seki, *On the Length over Which k-Göbel Sequences Remain
Integers*, INTEGERS 26 (2026), Article A23, Section 2 (definition of `g_{k,p,r}`, after
Matsuhira, Matsusaka, and Tsuchida, Definition 9). -/
public abbrev gobelResidue (k p r : ℕ) : ℕ → Option ℕ := gobelResidueWithSeed k 2 p r

-- The original residue sequence is the specialization at seed two.
public theorem gobelResidue_eq_seed_two (k p r n : ℕ) :
    gobelResidue k p r n = gobelResidueWithSeed k 2 p r n := rfl

-- The initial residue is the seed reduced modulo the starting precision.
public theorem gobelResidueWithSeed_one (k l p r : ℕ) :
    gobelResidueWithSeed k l p r 1 = some (l % p ^ r) := rfl

-- Unfold one recursive residue update without exposing the definition to clients.
public theorem gobelResidueWithSeed_succ (k l p r n : ℕ) :
    gobelResidueWithSeed k l p r (n + 2) =
      match gobelResidueWithSeed k l p r (n + 1) with
      | none => none
      | some a =>
        let N := (((n + 1 : ℕ) : ZMod (p ^ (r - padicValNat p (n + 1).factorial))) * a +
          (a : ZMod (p ^ (r - padicValNat p (n + 1).factorial))) ^ k).val
        if N % p ^ padicValNat p (n + 2) ≠ 0 then none
        else
          some ((N / p ^ padicValNat p (n + 2) *
            (((n + 2) / p ^ padicValNat p (n + 2) :
              ZMod (p ^ (r - padicValNat p (n + 2).factorial)))⁻¹).val) %
              p ^ (r - padicValNat p (n + 2).factorial)) := rfl

-- At precision zero the ring is trivial; otherwise a base is either a unit or a
-- multiple of `p`, whose large enough powers vanish.
private theorem natCast_pow_eq_of_modEq_totient {p r s k l : ℕ} (hp : p.Prime)
    (hs : s ≤ r) (hk : r ≤ k) (hl : r ≤ l) (hmod : k ≡ l [MOD (p ^ r).totient])
    (a : ℕ) : (a : ZMod (p ^ s)) ^ k = (a : ZMod (p ^ s)) ^ l := by
  rcases s with _ | s
  · rw [pow_zero]
    exact Subsingleton.elim _ _
  by_cases ha : p ∣ a
  · have hzero (e : ℕ) (he : s + 1 ≤ e) : (a : ZMod (p ^ (s + 1))) ^ e = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact (pow_dvd_pow p he).trans (pow_dvd_pow_of_dvd ha e)
    rw [hzero k (by omega), hzero l (by omega)]
  · have hcop : a.Coprime (p ^ (s + 1)) := (hp.coprime_iff_not_dvd.mpr ha).symm.pow_right _
    have hmod' := hmod.of_dvd (Nat.totient_dvd_of_dvd (pow_dvd_pow p hs))
    have hlarge : 1 < p ^ (s + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero s)
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    change a ^ k % p ^ (s + 1) = a ^ l % p ^ (s + 1)
    rw [Nat.pow_totient_mod hlarge hcop (k := k), Nat.pow_totient_mod hlarge hcop (k := l)]
    exact congrArg (fun e => a ^ e % p ^ (s + 1)) hmod'

/-- **Periodicity in Göbel exponents and seeds.** For prime `p`, if the exponents are
equal or both at least `r` and congruent modulo `φ(p^r)`, and the seeds are congruent modulo `p^r`,
then the computed Göbel residues agree at every positive index. In the intended range
`padicValNat p n.factorial ≤ r` this also preserves the failure value.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic Behavior of the
(k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1,
Lemma 5 (3)–(4). -/
public theorem gobelResidueWithSeed_eq_of_modEq {k₁ k₂ l₁ l₂ p r n : ℕ} (hp : p.Prime)
    (hk : k₁ = k₂ ∨ r ≤ k₁ ∧ r ≤ k₂ ∧ k₁ ≡ k₂ [MOD (p ^ r).totient])
    (hl : l₁ ≡ l₂ [MOD p ^ r]) (hn : 1 ≤ n) :
    gobelResidueWithSeed k₁ l₁ p r n = gobelResidueWithSeed k₂ l₂ p r n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelResidueWithSeed_one, gobelResidueWithSeed_one, show l₁ % p ^ r = l₂ % p ^ r from hl]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [gobelResidueWithSeed_succ, gobelResidueWithSeed_succ, ih]
    cases gobelResidueWithSeed k₂ l₂ p r (m + 1) with
    | none => rfl
    | some a =>
      dsimp only
      rcases hk with h | ⟨hk₁, hk₂, hmod⟩
      · rw [h]
      · rw [natCast_pow_eq_of_modEq_totient hp (Nat.sub_le _ _) hk₁ hk₂ hmod a]

/-- **Periodicity of the Göbel residue sequence in the exponent.** Let $p$ be a prime, $r \ge 1$,
and $k$, $l$ integers with $r + 1 \le k \le l$ and $k \equiv l \pmod{\varphi(p^r)}$, where
$\varphi$ is Euler's totient function. Write $\nu_p$ for the $p$-adic valuation. Then every
integer $n \ge 1$ with $\nu_p(n!) \le r$ satisfies $g_{k,p,r}(n) = g_{l,p,r}(n)$, where both
sides are values of the residue sequence (so either both are the failure value $F$ or both are
the same residue class).

This is Proposition 12 of Matsuhira, Matsusaka, and Tsuchida.

Source: Yuh Kobayashi and Shin-ichiro Seki, *On the Length over Which k-Göbel Sequences Remain
Integers*, INTEGERS 26 (2026), Article A23, Lemma 3 (`integers-2026-A23-lem-3`). -/
public theorem gobelResidue_eq_of_modEq_totient (p r k l n : ℕ) (hp : p.Prime)
    (hr : 1 ≤ r) (hk : r + 1 ≤ k) (hkl : k ≤ l) (hmod : k ≡ l [MOD (p ^ r).totient])
    (hn : 1 ≤ n) (hnr : padicValNat p n.factorial ≤ r) :
    gobelResidue k p r n = gobelResidue l p r n := by
  -- The generalized equality also holds outside the intended precision range.
  have _ := hr
  have _ := hnr
  have hk' : r ≤ k := by omega
  exact gobelResidueWithSeed_eq_of_modEq hp (Or.inr ⟨hk', hk'.trans hkl, hmod⟩)
    (Nat.ModEq.refl 2) hn

end

end MetaMathlibExt
