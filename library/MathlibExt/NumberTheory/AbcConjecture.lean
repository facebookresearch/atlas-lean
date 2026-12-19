/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/Wikipedia/ABC.lean` (google-deepmind/formal-conjectures, commit
052e41081fc7cd924311c33dbde51b56b2d6dd40), for the finite-exception form `abc`:
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Equivalent forms of the abc conjecture

The abc conjecture of Masser and Oesterlé is open. This file states three of its usual forms
as propositions, so that conditional results can assume the conjecture as a hypothesis, and
proves that the three are equivalent:

* `MetaMathlibExt.AbcConjecture`, for coprime integers of any sign with a constant
  $C_\varepsilon$; its statement is that of the target `MetaMathlibExt.abc_conjecture` in
  `WantedExt`;
* `MetaMathlibExt.AbcConjectureNat`, the same for coprime positive integers;
* `MetaMathlibExt.AbcConjectureFinite`, for coprime positive integers with finitely many
  exceptions.

`MetaMathlibExt.AbcConjecture.finite_le` also gives the hypothesis with non-strict exceptions
that `MetaMathlibExt.goormaghtigh_primes_finite_of_abc` assumes. Nothing here proves the
conjecture.

## References

* Tsz Ho Chan, *Arithmetic Progressions Among Powerful Numbers*, Journal of Integer
  Sequences 26 (2023), Article 23.1.1, Conjecture `abc` at source lines 111–117,
  <https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.tex>.
* A. Granville and T. J. Tucker, *It's as easy as abc*, Notices of the AMS 49 (2002),
  1224–1231, the statement of Oesterlé and Masser's abc-conjecture on p. 1227,
  <https://dms.umontreal.ca/~andrew/PDF/abc.pdf>.
-/

@[expose] public section

namespace MetaMathlibExt

open UniqueFactorizationMonoid

/-- **The abc conjecture, as a proposition.** For every real $\varepsilon > 0$ there is a real
$C > 0$ such that for all integers $a$, $b$, $c$ with $a + b = c$ and $\gcd(a, b) = 1$,
$$\max(|a|, |b|, |c|) \le C \operatorname{rad}(abc)^{1 + \varepsilon},$$
where $\operatorname{rad}(m)$ is the product of the distinct primes dividing $|m|$, with
$\operatorname{rad}(0) = 1$.

This is the statement of the target `MetaMathlibExt.abc_conjecture` in `WantedExt`, defined
here so that results can assume it; it is not proved.

Source: Tsz Ho Chan, *Arithmetic Progressions Among Powerful Numbers*, Journal of Integer
Sequences 26 (2023), Article 23.1.1 (Conjecture `abc`, source lines 111–117),
<https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.tex>. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, a + b = c → Int.gcd a b = 1 →
    ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) ≤
      C * ((∏ p ∈ (a * b * c).natAbs.primeFactors, (p : ℝ)) ^ (1 + ε))

/-- **The abc conjecture for positive integers, as a proposition.** For every real
$\varepsilon > 0$ there is a real $C > 0$ such that
$c \le C \operatorname{rad}(abc)^{1 + \varepsilon}$ for all positive integers $a$, $b$, $c$
with $a + b = c$ and $\gcd(a, b) = 1$, where
$\operatorname{rad}(n)$ is the product of the distinct primes dividing $n$. It is equivalent to
`MetaMathlibExt.AbcConjecture` (`MetaMathlibExt.abcConjecture_iff_nat`, derived here).

Source: A. Granville and T. J. Tucker, *It's as easy as abc*, Notices of the AMS 49 (2002)
(Oesterlé and Masser's abc-conjecture, p. 1227), <https://dms.umontreal.ca/~andrew/PDF/abc.pdf>.
-/
def AbcConjectureNat : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- **The abc conjecture with finitely many exceptions, as a proposition.** For every real
$\varepsilon > 0$ there are only finitely many triples $(a, b, c)$ of positive integers with
$a + b = c$, $\gcd(a, b) = 1$ and $\operatorname{rad}(abc)^{1 + \varepsilon} < c$, where
$\operatorname{rad}(n)$ is the product of the distinct primes dividing $n$. It is equivalent to
`MetaMathlibExt.AbcConjecture` (`MetaMathlibExt.abcConjecture_iff_finite`, derived here).

Formal Conjectures states this form with $a$, $b$, $c$ pairwise coprime, which for
$a + b = c$ is the same as $\gcd(a, b) = 1$.

Source: Formal Conjectures, `FormalConjectures/Wikipedia/ABC.lean`, theorem `ABC.abc`
(commit `052e41081fc7cd924311c33dbde51b56b2d6dd40`),
<https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/Wikipedia/ABC.lean>.
-/
def AbcConjectureFinite : Prop :=
  ∀ ε : ℝ, 0 < ε → {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
    t.1.Coprime t.2.1 ∧ ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε) < t.2.2}.Finite

private lemma prod_primeFactors_eq_radical (n : ℕ) :
    ∏ p ∈ n.primeFactors, (p : ℝ) = ((radical n : ℕ) : ℝ) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod]

private lemma one_le_radical (n : ℕ) : (1 : ℝ) ≤ ((radical n : ℕ) : ℝ) := by
  exact_mod_cast (Nat.radical_pos n : 0 < radical n)

private lemma one_le_radical_rpow (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 : ℝ) ≤ ((radical n : ℕ) : ℝ) ^ (1 + ε) :=
  Real.one_le_rpow (one_le_radical n) (by linarith)

/-- From the positive form at $\varepsilon / 2$, triples with
$\operatorname{rad}(abc)^{1 + \varepsilon} \le c$ have bounded $c$. -/
private lemma exists_bound {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε / 2)) :
    ∃ N : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤ c → c ≤ N := by
  refine ⟨⌈C * (C ^ (2 / ε)) ^ (1 + ε / 2)⌉₊, fun a b c ha hb hab hc hle => ?_⟩
  set r : ℝ := ((radical (a * b * c) : ℕ) : ℝ)
  have hr : 1 ≤ r := one_le_radical _
  have hr0 : 0 < r := by linarith
  have hup := hK a b c ha hb hab hc
  -- `r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2)`, so `r ^ (ε / 2) ≤ C`.
  have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hpos : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hx : r ^ (ε / 2) ≤ C := by
    have : r ^ (1 + ε / 2) * r ^ (ε / 2) ≤ r ^ (1 + ε / 2) * C := by
      rw [← hsplit, mul_comm]; exact hle.trans hup
    exact le_of_mul_le_mul_left this hpos
  have hrC : r ≤ C ^ (2 / ε) := by
    calc r = (r ^ (ε / 2)) ^ (2 / ε) := by
          rw [← Real.rpow_mul hr0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one]
      _ ≤ C ^ (2 / ε) := Real.rpow_le_rpow (by positivity) hx (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  calc (c : ℝ) ≤ C * r ^ (1 + ε / 2) := hup
    _ ≤ C * (C ^ (2 / ε)) ^ (1 + ε / 2) := by gcongr
    _ ≤ _ := Nat.le_ceil _

/-- The positive constant form of the abc conjecture is equivalent to its finite-exception
form (derived here). -/
theorem abcConjectureNat_iff_finite : AbcConjectureNat ↔ AbcConjectureFinite := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hK⟩ := h (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_bound hε hC hK
    refine (Set.finite_Iic (N, N, N)).subset ?_
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hab, hlt⟩
    dsimp only at ha hb hc hab hlt
    have := hN a b c ha hb hab hc hlt.le
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    omega
  · intro h ε hε
    obtain ⟨M, hM⟩ := ((h ε hε).image fun t : ℕ × ℕ × ℕ => t.2.2).bddAbove
    refine ⟨M + 1, by positivity, fun a b c ha hb hab hc => ?_⟩
    have hR := one_le_radical_rpow (a * b * c) hε.le
    by_cases hlt : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c
    · have hcM : c ≤ M := hM ⟨(a, b, c), ⟨ha, hb, hc, hab, hlt⟩, rfl⟩
      calc (c : ℝ) ≤ M + 1 := by exact_mod_cast hcM.trans (Nat.le_succ M)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
    · calc (c : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := not_lt.mp hlt
        _ ≤ _ := le_mul_of_one_le_left (by linarith)
          (by have := (Nat.cast_nonneg M : (0 : ℝ) ≤ M); linarith)

/-- If $x, y > 0$ with $x + y = z$ and $\gcd(x, y) = 1$ is a reordering of
$|a|, |b|, |c|$ in which $z$ is the largest, the positive form bounds $z$. -/
private lemma natAbs_bound {ε C : ℝ}
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε))
    {x y z A B D : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x.Coprime y) (hz : x + y = z)
    (hprod : x * y * z = A * B * D) (hmax : max (max A B) D = z) :
    ((max (max A B) D : ℕ) : ℝ) ≤ C * ((radical (A * B * D) : ℕ) : ℝ) ^ (1 + ε) := by
  rw [hmax, ← hprod]
  exact hK x y z hx hy hxy hz

/-- The signed-integer form of the abc conjecture is equivalent to its form for positive
integers (derived here). -/
theorem abcConjecture_iff_nat : AbcConjecture ↔ AbcConjectureNat := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hK⟩ := h ε hε
    refine ⟨C, hC, fun a b c ha hb hab hc => ?_⟩
    have := hK a b c (by exact_mod_cast hc) (by rwa [Int.gcd_natCast_natCast])
    have hmax : max (max (a : ℤ).natAbs (b : ℤ).natAbs) (c : ℤ).natAbs = c := by
      simp only [Int.natAbs_natCast]; omega
    rwa [hmax, show (a : ℤ) * b * c = ((a * b * c : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast, prod_primeFactors_eq_radical] at this
  · intro h ε hε
    obtain ⟨C, hC, hK⟩ := h ε hε
    refine ⟨max C 1, by positivity, fun a b c hc hab => ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_mul, prod_primeFactors_eq_radical]
    set A := a.natAbs
    set B := b.natAbs
    set D := c.natAbs
    have hcop : A.Coprime B := by rwa [Int.gcd_eq_natAbs] at hab
    have hR := one_le_radical_rpow (A * B * D) hε.le
    have hrel : A + B = D ∨ A + D = B ∨ B + D = A := by
      rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb <;>
        rcases Int.natAbs_eq c with hc' | hc' <;> omega
    have hle : (C : ℝ) * ((radical (A * B * D) : ℕ) : ℝ) ^ (1 + ε) ≤
        max C 1 * ((radical (A * B * D) : ℕ) : ℝ) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    by_cases h0 : A = 0 ∨ B = 0 ∨ D = 0
    · -- A zero entry forces the other two entries to be at most `1`.
      have hmax : max (max A B) D ≤ 1 := by
        rcases h0 with h0 | h0 | h0
        · rw [h0, Nat.coprime_zero_left] at hcop; omega
        · rw [h0, Nat.coprime_zero_right] at hcop; omega
        · have hAB : A = B := by omega
          rw [hAB, Nat.coprime_self] at hcop; omega
      calc ((max (max A B) D : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmax
        _ ≤ max C 1 * 1 := by simp
        _ ≤ _ := by gcongr
    obtain ⟨hA, hB, hD⟩ : A ≠ 0 ∧ B ≠ 0 ∧ D ≠ 0 := by omega
    refine le_trans ?_ hle
    rcases hrel with hr | hr | hr
    · exact natAbs_bound hK (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB) hcop hr rfl
        (by omega)
    · refine natAbs_bound hK (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hD) ?_ hr
        (by ring) (by omega)
      rwa [← Nat.coprime_add_self_right, add_comm D, hr]
    · refine natAbs_bound hK (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hD) ?_ hr
        (by ring) (by omega)
      rwa [← Nat.coprime_add_self_right, add_comm D, hr, Nat.coprime_comm]

/-- The signed-integer form of the abc conjecture is equivalent to its finite-exception form
for positive integers (derived here). -/
theorem abcConjecture_iff_finite : AbcConjecture ↔ AbcConjectureFinite :=
  abcConjecture_iff_nat.trans abcConjectureNat_iff_finite

alias ⟨AbcConjecture.nat, AbcConjectureNat.abcConjecture⟩ := abcConjecture_iff_nat
alias ⟨AbcConjecture.finite, AbcConjectureFinite.abcConjecture⟩ := abcConjecture_iff_finite

/-- **The abc conjecture with non-strict exceptions.** If the abc conjecture holds, then for
every real $\varepsilon > 0$ there are only finitely many triples $(a, b, c)$ of positive
integers with $a + b = c$, $\gcd(a, b) = 1$ and $\operatorname{rad}(abc)^{1 + \varepsilon} \le c$
(derived here). This is the hypothesis of `MetaMathlibExt.goormaghtigh_primes_finite_of_abc`. -/
theorem AbcConjecture.finite_le (h : AbcConjecture) : ∀ ε : ℝ, 0 < ε →
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      ((∏ q ∈ (t.1 * t.2.1 * t.2.2).primeFactors, (q : ℝ)) ^ (1 + ε) ≤ (t.2.2 : ℝ))}.Finite := by
  intro ε hε
  obtain ⟨C, hC, hK⟩ := h.nat (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_bound hε hC hK
  refine (Set.finite_Iic (N, N, N)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hab, hle⟩
  dsimp only at ha hb hc hab hle
  rw [prod_primeFactors_eq_radical] at hle
  have := hN a b c ha hb hab hc hle
  simp only [Set.mem_Iic, Prod.mk_le_mk]
  omega

end MetaMathlibExt
