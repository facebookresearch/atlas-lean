/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.ElGamal
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# DDH fails when the group order has a small prime factor

Let $G$ be a cyclic group of order $q$ with generator $g$, and let $\ell$ be a prime divisor of
$q$. An element $g^x$ satisfies $(g^x)^{q/\ell} = 1$ exactly when $\ell \mid x$, and
$\ell \mid xy$ exactly when $\ell \mid x$ or $\ell \mid y$. So the order test, which accepts
$(X, Y, W)$ when $[W^{q/\ell} = 1]$ equals $[X^{q/\ell} = 1 \text{ or } Y^{q/\ell} = 1]$,
accepts every Diffie–Hellman triple, and a random triple only with probability
$1 - (1 - 1/\ell)(3/\ell - 2/\ell^2)$.

## Main definitions

* `orderTest q ℓ`: the order test, a DDH distinguisher with no coins.

## Main statements

* `ddhAdvantage_orderTest`: its DDH advantage is $(1 - 1/\ell)(3/\ell - 2/\ell^2)$, at least
  $1/\ell - 1/\ell^2$, which is at least $1/(2\ell)$.
* `ddhAdvantage_orderTest_units_zmod`: in $\mathbb{Z}_p^*$ for an odd prime $p$, an element
  $g^x$ is a quadratic residue exactly when $x$ is even, exactly when $(g^x)^{(p-1)/2} = 1$, and
  the order test with $\ell = 2$ has DDH advantage $1/2$.

## Implementation notes

Both statements are about one group: running times are not modeled, and the asymptotic
conclusion over a family of groups is not stated.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§16.1.3, pp. 686–687;
  Exercises 10.24, p. 431, and 16.2, p. 707)][boneh2023graduate]
* [D. Boneh, *The Decision Diffie–Hellman Problem* (§1.1, p. 2)][boneh1998decision]
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Cslib.Crypto.PublicKey.DDHCompositeOrder

open ElGamal

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- **The order test.** Let $G$ be a commutative group with decidable equality and let $q$ and
$\ell$ be natural numbers. The order test is the DDH distinguisher that uses no coins and accepts
$(X, Y, W) \in G^3$ exactly when $[W^{q/\ell} = 1]$ equals
$[X^{q/\ell} = 1 \text{ or } Y^{q/\ell} = 1]$, where $q/\ell$ is the quotient of natural numbers,
rounded down, with $q/0 = 0$.

Source: introduced here; for $\ell = 2$ it is the test of [D. Boneh and V. Shoup, *A Graduate
Course in Applied Cryptography* (§16.1.3, pp. 686–687)][boneh2023graduate], and their
Exercise 16.2 (a) (p. 707) asks to extend that test to $\ell$ the least prime divisor of
$q$. -/
def orderTest (q ℓ : ℕ) : G → G → G → Unit → Bool := fun X Y W _ =>
  decide (W ^ (q / ℓ) = 1) == (decide (X ^ (q / ℓ) = 1) || decide (Y ^ (q / ℓ) = 1))

omit [DecidableEq G] in
-- With `g` of order `q` and `ℓ ∣ q`, `(g ^ x) ^ (q / ℓ) = 1` exactly when `ℓ ∣ x`.
private theorem pow_pow_div_eq_one_iff {g : G} {q ℓ : ℕ} (hq : orderOf g = q) (hq0 : q ≠ 0)
    (hℓ : 0 < ℓ) (hdvd : ℓ ∣ q) (x : ℕ) : (g ^ x) ^ (q / ℓ) = 1 ↔ ℓ ∣ x := by
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hq]
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => hq0 (by rw [h, mul_zero])
  rw [Nat.mul_div_cancel_left k hℓ]
  exact Nat.mul_dvd_mul_iff_right hk

-- For a prime `ℓ ∣ q`, `ℓ` divides the representative of a product exactly when it divides one
-- of the factors' representatives.
private theorem dvd_val_mul_iff {q ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ q)
    (a b : ZMod q) : ℓ ∣ (a * b).val ↔ ℓ ∣ a.val ∨ ℓ ∣ b.val := by
  rw [ZMod.val_mul, Nat.dvd_mod_iff hdvd, hℓ.dvd_mul]

-- There are exactly `q / ℓ` residues mod `q` whose representative `ℓ` divides.
private theorem card_filter_dvd_val {q ℓ : ℕ} [NeZero q] (hℓ : 0 < ℓ) (hdvd : ℓ ∣ q) :
    (univ.filter fun a : ZMod q => ℓ ∣ a.val).card = q / ℓ := by
  have h1 : (univ.filter fun a : ZMod q => ℓ ∣ a.val).card =
      ((range q).filter (ℓ ∣ ·)).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      simp only [mem_filter, mem_range]
      exact ⟨ZMod.val_lt a, ha⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      simp only [mem_filter, mem_range] at hn
      refine ⟨(n : ZMod q), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]
        exact hn.2
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]
  obtain ⟨m, rfl⟩ := hdvd
  have h2 : (range (ℓ * m)).filter (ℓ ∣ ·) = (range m).image (ℓ * ·) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hn, k, rfl⟩
      exact ⟨k, (Nat.mul_lt_mul_left hℓ).1 hn, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hℓ).2 hk, dvd_mul_right ℓ k⟩
  rw [h1, h2, card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hℓ h, card_range,
    Nat.mul_div_cancel_left m hℓ]

-- A sum over a finite type of a value chosen by a boolean.
private theorem sum_ite_bool {α : Type*} [Fintype α] (φ : α → Bool) (A B : ℕ) :
    ∑ x, (if φ x = true then A else B) =
      (univ.filter fun x => φ x = true).card * A + (univ.filter fun x => φ x = false).card * B := by
  rw [Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  simp only [Bool.not_eq_true]

-- The number of triples `(a, b, c)` with `φ c = (φ a || φ b)`, in terms of the numbers `m` and
-- `n` of elements where `φ` is true and false.
private theorem card_filter_accept {α : Type*} [Fintype α] (φ : α → Bool) :
    (univ.filter fun ω : α × α × α × Unit => (φ ω.2.2.1 == (φ ω.1 || φ ω.2.1)) = true).card =
      (univ.filter fun x => φ x = true).card ^ 3 +
        2 * (univ.filter fun x => φ x = true).card ^ 2 *
          (univ.filter fun x => φ x = false).card +
        (univ.filter fun x => φ x = false).card ^ 3 := by
  set m := (univ.filter fun x => φ x = true).card
  set n := (univ.filter fun x => φ x = false).card
  have hcard : Fintype.card α = m + n := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (fun x => φ x = true)]
    simp [m, n]
  have hinner : ∀ t : Bool, ∑ c, (if (φ c == t) = true then 1 else 0) = if t then m else n := by
    intro t
    cases t
    · rw [← card_filter]
      simp only [beq_false, Bool.not_eq_true', Bool.false_eq_true, ite_false]
      rfl
    · rw [← card_filter]
      simp only [beq_true, ite_true]
      rfl
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.univ_unique, sum_singleton]
  simp only [hinner]
  have hb : ∀ a, ∑ b, (if (φ a || φ b) = true then m else n) =
      if φ a = true then (m + n) * m else m * m + n * n := by
    intro a
    cases ha : φ a
    · simp only [Bool.false_or, Bool.false_eq_true, ite_false]
      exact sum_ite_bool φ m n
    · simp only [Bool.true_or, ite_true, sum_const, card_univ, hcard, smul_eq_mul]
  simp only [hb, sum_ite_bool φ]
  ring

-- The order test in the real experiment: always accepts.
private theorem ddhReal_orderTest {q ℓ : ℕ} [NeZero q] {g : G} (hq : orderOf g = q)
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ q) : ddhReal q g (orderTest q ℓ) true = 1 := by
  have hconst : (fun ω : ZMod q × ZMod q × Unit =>
      orderTest q ℓ (gpow g ω.1) (gpow g ω.2.1) (gpow g (ω.1 * ω.2.1)) ω.2.2) =
        Function.const _ true := by
    funext ω
    simp only [orderTest, gpow, Function.const_apply,
      pow_pow_div_eq_one_iff hq (NeZero.ne q) hℓ.pos hdvd, dvd_val_mul_iff hℓ hdvd]
    simp
  rw [ddhReal, hconst, PMF.map_const, PMF.pure_apply, ite_eq_left rfl]

-- The order test in the random experiment: it accepts with probability
-- `(m ^ 3 + 2 m ^ 2 n + n ^ 3) / q ^ 3`.
private theorem ddhRand_orderTest_toReal {q ℓ : ℕ} [NeZero q] {g : G} (hq : orderOf g = q)
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ q) :
    (ddhRand q g (orderTest q ℓ) true).toReal =
      1 - (1 - 1 / (ℓ : ℝ)) * (3 / ℓ - 2 / (ℓ : ℝ) ^ 2) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod q → Bool, ∀ a, φ a = decide (ℓ ∣ a.val) := ⟨_, fun _ => rfl⟩
  have hfun : (fun ω : ZMod q × ZMod q × ZMod q × Unit =>
      orderTest q ℓ (gpow g ω.1) (gpow g ω.2.1) (gpow g ω.2.2.1) ω.2.2.2) =
        fun ω => φ ω.2.2.1 == (φ ω.1 || φ ω.2.1) := by
    funext ω
    simp only [orderTest, gpow, pow_pow_div_eq_one_iff hq (NeZero.ne q) hℓ.pos hdvd, hφ]
  have hm : (univ.filter fun x => φ x = true).card = q / ℓ := by
    simpa [hφ] using card_filter_dvd_val (q := q) hℓ.pos hdvd
  have hmn : (univ.filter fun x => φ x = true).card + (univ.filter fun x => φ x = false).card =
      q := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      (fun x => φ x = true)
    rw [card_univ, ZMod.card] at h
    simpa using h
  rw [ddhRand, hfun, PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (univ.filter fun ω : ZMod q × ZMod q × ZMod q × Unit =>
      true = (φ ω.2.2.1 == (φ ω.1 || φ ω.2.1))) =
        univ.filter fun ω => (φ ω.2.2.1 == (φ ω.1 || φ ω.2.1)) = true := by
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    exact eq_comm
  rw [hfilter, card_filter_accept φ]
  set m := (univ.filter fun x => φ x = true).card
  set n := (univ.filter fun x => φ x = false).card
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_unit, mul_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hmr : (m : ℝ) = q / ℓ := by
    rw [hm, Nat.cast_div hdvd hℓ0]
  have hnr : (n : ℝ) = q - q / ℓ := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hmn
    simp only [Nat.cast_add] at h
    rw [← hmr]
    linarith
  push_cast
  rw [hmr, hnr]
  field_simp
  ring

/-- **The order test against DDH in a group with a prime factor of the order.** Let $G$ be a
finite commutative group with decidable equality, of order $q \ge 1$ and generated by $g$, let
$\ell$ be a prime divisor of $q$, and let $D$ be the order test, which accepts
$(X, Y, W) \in G^3$ exactly when
$[W^{q/\ell} = 1]$ equals $[X^{q/\ell} = 1 \text{ or } Y^{q/\ell} = 1]$. Then $D$ accepts in the
real DDH experiment with probability $1$, in the random DDH experiment with probability
$1 - (1 - 1/\ell)(3/\ell - 2/\ell^2)$, and its DDH advantage satisfies

$$\mathrm{Adv}(D) = \left(1 - \frac1\ell\right)\left(\frac3\ell - \frac2{\ell^2}\right)
\ge \frac1\ell - \frac1{\ell^2} \ge \frac1{2\ell}.$$

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 16.2 (a),
p. 707)][boneh2023graduate], which asks for a test whose advantage is roughly $1/\ell$, for
$\ell$ the least prime divisor of $q$; [D. Boneh, *The Decision Diffie–Hellman Problem* (§1.1,
p. 2)][boneh1998decision], which remarks that the attack fails when every prime factor of the
group order is large. The exact acceptance probabilities and the two bounds, for every prime
factor, are derived here. -/
theorem ddhAdvantage_orderTest [Fintype G] {q ℓ : ℕ} [NeZero q] {g : G}
    (hgen : ∀ x : G, x ∈ Subgroup.zpowers g) (hcard : Fintype.card G = q) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ q) :
    (ddhReal q g (orderTest q ℓ) true).toReal = 1 ∧
      (ddhRand q g (orderTest q ℓ) true).toReal =
        1 - (1 - 1 / (ℓ : ℝ)) * (3 / ℓ - 2 / (ℓ : ℝ) ^ 2) ∧
      ddhAdvantage q g (orderTest q ℓ) = (1 - 1 / (ℓ : ℝ)) * (3 / ℓ - 2 / (ℓ : ℝ) ^ 2) ∧
      1 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2 ≤ ddhAdvantage q g (orderTest q ℓ) ∧
      1 / (2 * (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2 := by
  have hq : orderOf g = q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, hcard]
  have hreal : (ddhReal q g (orderTest q ℓ) true).toReal = 1 := by
    rw [ddhReal_orderTest hq hℓ hdvd, ENNReal.toReal_one]
  have hrand := ddhRand_orderTest_toReal hq hℓ hdvd
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hadv : ddhAdvantage q g (orderTest q ℓ) = (1 - 1 / (ℓ : ℝ)) * (3 / ℓ - 2 / (ℓ : ℝ) ^ 2) := by
    rw [ddhAdvantage, hreal, hrand, sub_sub_cancel, abs_of_nonneg]
    have h1 : 0 ≤ 1 - 1 / (ℓ : ℝ) := by
      rw [sub_nonneg, div_le_one hℓ0]
      linarith
    have h2 : 0 ≤ 3 / (ℓ : ℝ) - 2 / (ℓ : ℝ) ^ 2 := by
      have : 3 / (ℓ : ℝ) - 2 / (ℓ : ℝ) ^ 2 = (3 * ℓ - 2) / (ℓ : ℝ) ^ 2 := by
        field_simp
      rw [this]
      apply div_nonneg <;> nlinarith
    exact mul_nonneg h1 h2
  refine ⟨hreal, hrand, hadv, ?_, ?_⟩
  · rw [hadv, ← sub_nonneg]
    have : (1 - 1 / (ℓ : ℝ)) * (3 / ℓ - 2 / (ℓ : ℝ) ^ 2) - (1 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) =
        2 * ((ℓ : ℝ) - 1) ^ 2 / (ℓ : ℝ) ^ 3 := by
      field_simp
      ring
    rw [this]
    positivity
  · rw [← sub_nonneg]
    have : 1 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2 - 1 / (2 * (ℓ : ℝ)) =
        ((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) ^ 2) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg <;> nlinarith

/-- **DDH does not hold in the even-order group $\mathbb{Z}_p^*$.** Let $p$ be an odd prime, let
$q = p - 1$ be the order of the unit group $\mathbb{Z}_p^*$, and let $g$ generate
$\mathbb{Z}_p^*$. Then, for every natural number $x$, the element $g^x$ is a quadratic residue
(the square of a unit) exactly when $x$ is even, exactly when $(g^x)^{(p-1)/2} = 1$. The order
test with $\ell = 2$, which accepts $(g^a, g^b, w)$ exactly when $[w^{(p-1)/2} = 1]$ equals
$[(g^a)^{(p-1)/2} = 1 \text{ or } (g^b)^{(p-1)/2} = 1]$, accepts in the real DDH experiment with
probability $1$ and in the random DDH experiment with probability $\frac12$, so its DDH advantage
is $\frac12$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 10.24,
p. 431, and §16.1.3, pp. 686–687)][boneh2023graduate], which give advantage $\frac12$ whenever
the group is cyclic with an even number of elements, as $\mathbb{Z}_p^*$ is, with Lemma 16.1
(p. 687) for the clause that $x$ is even exactly when $(g^x)^{(p-1)/2} = 1$; [D. Boneh, *The
Decision Diffie–Hellman Problem* (§1.1, p. 2)][boneh1998decision], which reads off the quadratic
character of $g^{ab}$ from $g^a$ and $g^b$. The quadratic-residue clause, through Euler's
criterion, is derived here. -/
theorem ddhAdvantage_orderTest_units_zmod {p q : ℕ} [Fact p.Prime] [NeZero q] (hp : p ≠ 2)
    (hq : q = p - 1) {g : (ZMod p)ˣ} (hgen : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (∀ x : ℕ, IsSquare (g ^ x) ↔ Even x) ∧
      (∀ x : ℕ, IsSquare (g ^ x) ↔ (g ^ x) ^ ((p - 1) / 2) = 1) ∧
      (ddhReal q g (orderTest q 2) true).toReal = 1 ∧
      (ddhRand q g (orderTest q 2) true).toReal = 1 / 2 ∧
      ddhAdvantage q g (orderTest q 2) = 1 / 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hcard : Fintype.card (ZMod p)ˣ = q := by rw [ZMod.card_units p, hq]
  have hdvd : 2 ∣ q := by
    rw [hq]
    omega
  have hord : orderOf g = q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, hcard]
  have hhalf : p / 2 = (p - 1) / 2 := by omega
  have hres : ∀ x : ℕ, IsSquare (g ^ x) ↔ (g ^ x) ^ ((p - 1) / 2) = 1 := by
    intro x
    rw [← hhalf, ← ZMod.euler_criterion_units, isSquare_iff_exists_sq]
    exact exists_congr fun y => eq_comm
  have hev : ∀ x : ℕ, IsSquare (g ^ x) ↔ Even x := by
    intro x
    rw [hres, ← hq, pow_pow_div_eq_one_iff hord (NeZero.ne q) two_pos hdvd, even_iff_two_dvd]
  obtain ⟨hreal, hrand, hadv, -, -⟩ := ddhAdvantage_orderTest hgen hcard Nat.prime_two hdvd
  refine ⟨hev, hres, hreal, ?_, ?_⟩
  · rw [hrand]
    norm_num
  · rw [hadv]
    norm_num

end Cslib.Crypto.PublicKey.DDHCompositeOrder
