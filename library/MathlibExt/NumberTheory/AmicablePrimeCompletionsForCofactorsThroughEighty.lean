/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Amicable pair completions for cofactors through eighty -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def sig (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

private def largest (n : ℕ) : ℕ :=
  n.primeFactorsList.foldr max 1

private def T : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 11, 71), (20, 68, 131, 43), (20, 52, 251, 107)]

private theorem leMax (l : List ℕ) (p : ℕ) (hp : p ∈ l) : p ≤ l.foldr max 1 := by
  induction l with
  | nil => simp at hp
  | cons x l ih =>
    rcases List.mem_cons.mp hp with e | e
    · subst x; exact le_max_left _ _
    · exact (ih e).trans (le_max_right _ _)

private theorem mult {a p : ℕ} (ha : 0 < a) (pp : p.Prime) (h : largest a < p) :
    sig (a * p) = sig a * (p + 1) := by
  have cop : p.Coprime a :=
    pp.coprime_iff_not_dvd.mpr
      (fun d ↦ (not_le_of_gt h) (leMax _ _ ((Nat.mem_primeFactorsList ha.ne').mpr ⟨pp, d⟩)))
  have val : sig p = p + 1 := by
    unfold sig; rw [pp.divisors]
    simp [Ne.symm pp.ne_one, add_comm]
  change (∑ d ∈ (a * p).divisors, d) = _;
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop.symm,
    ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply];
  change sig a * sig p = _; rw [val]

private def det (a b : ℕ) : ℤ :=
  (a : ℤ) * b - ((sig a : ℤ) - a) * ((sig b : ℤ) - b)

private def num (a b : ℕ) : ℤ :=
  (b : ℤ) * sig b + ((sig b : ℤ) - b) * sig a

private def recover (a b : ℕ) : ℕ :=
  ((num a b) / (det a b)).toNat

private def test (a b : ℕ) : Bool :=
  let p := recover a b;
  let q := recover b a;
  decide
    ((0 < a ∧
        0 < b ∧
          0 < det a b ∧
            det a b * p = num a b ∧
              det a b * q = num b a ∧
                p.Prime ∧ q.Prime ∧ largest a < p ∧ largest b < q ∧ a * p < b * q) →
      (a, b, p, q) ∈ T)

private theorem scanned : ∀ a b : Fin 81, test a b = true := by decide +kernel

private theorem census :
    ∀ a b : Fin 81,
      let p := recover a b;
      let q := recover b a;
      0 < a.val →
        0 < b.val →
          0 < det a b →
            det a b * p = num a b →
              det a b * q = num b a →
                p.Prime →
                  q.Prime →
                    largest a < p →
                      largest b < q → a.val * p < b.val * q → (a.val, b.val, p, q) ∈ T := by
  intro a b p q A B C D E F G H I K
  exact of_decide_eq_true (scanned a b) ⟨A, B, C, D, E, F, G, H, I, K⟩

private theorem ids (a b p q : ℕ) (a0 : 1 ≤ a) (a1 : a ≤ 80) (b0 : 1 ≤ b) (b1 : b ≤ 80)
    (pp : p.Prime) (qp : q.Prime) (pa : largest a < p) (qb : largest b < q)
    (lt : a * p < b * q) (h : sig (a * p) - a * p = b * q ∧ sig (b * q) - b * q = a * p) :
    (a, b, p, q) ∈ T := by
  have sa : a ≤ sig a := (by decide +kernel : ∀ n : Fin 81, n.val ≤ sig n) ⟨a, by omega⟩
  have sb : b ≤ sig b := (by decide +kernel : ∀ n : Fin 81, n.val ≤ sig n) ⟨b, by omega⟩
  rw [mult a0 pp pa, mult b0 qp qb] at h; obtain ⟨v, w⟩ := h;
  have bp : 0 < b * q := Nat.mul_pos b0 qp.pos; have ap : 0 < a * p := Nat.mul_pos a0 pp.pos
  have h1 : (sig a : ℤ) * (p + 1) = (a : ℤ) * p + b * q := by
    exact_mod_cast (by omega : sig a * (p + 1) = a * p + b * q)
  have h2 : (sig b : ℤ) * (q + 1) = (b : ℤ) * q + a * p := by
    exact_mod_cast (by omega : sig b * (q + 1) = b * q + a * p)
  have left : det a b * p = num a b := by
    unfold det num
    linear_combination -((sig b : ℤ) - b) * h1 - (b : ℤ) * h2
  have right : det a b * q = num b a := by
    unfold det num
    linear_combination -(a : ℤ) * h1 - ((sig a : ℤ) - a) * h2
  have nb : 0 < num a b := by
    unfold num; have j : (b : ℤ) ≤ sig b := by exact_mod_cast sb
    have l : (0 : ℤ) < b := by exact_mod_cast b0
    have g : 0 < (sig b : ℤ) := l.trans_le j
    exact
      add_pos_of_pos_of_nonneg (mul_pos l g)
        (mul_nonneg (sub_nonneg.mpr j) (Int.natCast_nonneg _))
  have dp : 0 < det a b := by
    by_contra! bad
    have nt := mul_nonpos_of_nonpos_of_nonneg bad (Int.natCast_nonneg p); omega
  have pd : recover a b = p := by
    unfold recover
    rw [← left, Int.mul_ediv_cancel_left _ dp.ne']; simp
  have sw : det b a = det a b := by unfold det; ring
  have qd : recover b a = q := by
    unfold recover
    rw [sw, ← right, Int.mul_ediv_cancel_left _ dp.ne']; simp
  have e := census ⟨a, by omega⟩ ⟨b, by omega⟩;
  change 0 < a → 0 < b → 0 < det a b → det a b * (recover a b : ℕ) = _ → _ at e;
  rw [pd, qd] at e; exact e a0 b0 dp left right pp qp pa qb lt

private theorem family :
    ∀ a b p q : ℕ,
      1 ≤ a →
        a ≤ 80 →
          1 ≤ b →
            b ≤ 80 →
              p.Prime →
                q.Prime →
                  largest a < p →
                    largest b < q →
                      a * p < b * q →
                        (sig (a * p) - a * p = b * q ∧ sig (b * q) - b * q = a * p ↔
                          (a, b, p, q) ∈ T) := by
  intro a b p q a0 a1 b0 b1 pp qp pa qb lt; constructor
  · exact ids a b p q a0 a1 b0 b1 pp qp pa qb lt
  · intro e;
    exact
      (by decide +kernel :
          ∀ z ∈ T,
            let (i, j, k, l) := z;
            sig (i * k) - i * k = j * l ∧ sig (j * l) - j * l = i * k)
        (a, b, p, q) e

/-- **Amicable pair completions for cofactors through eighty**

Write $s(n)=\sigma(n)-n$ and let $P(a)$ be the largest prime factor, with $P(1)=1$.
For $1\le a,b\le80$ take primes $p>P(a)$ and $q>P(b)$ with $ap<bq$.
There are three amicable pair completions: $(220,284),(2620,2924),(5020,5564)$.
Their $(a,b,p,q)$ are $(20,4,11,71),(20,68,131,43),(20,52,251,107)$.
Indeed $D=ab-s(a)s(b)$ is positive and $Dp=b\sigma(b)+s(b)\sigma(a)$,
$Dq=a\sigma(a)+s(a)\sigma(b)$. These identities determine both primes without an
assumed upper bound. Amicability here means $s(ap)=bq$ and $s(bq)=ap$.

Source: Carl Pomerance, [On amicable numbers](https://math.dartmouth.edu/~carlp/amicablesv3.pdf#page=4),
§1, p. 1, and §3, step (v), equations (2)–(4), p. 4. The classification is derived here. -/
public theorem amicable_prime_completions_for_cofactors_through_eighty :
    let sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d
    let largest (n : ℕ) : ℕ := n.primeFactorsList.foldr max 1
    let T : List (ℕ × ℕ × ℕ × ℕ) := [(20, 4, 11, 71), (20, 68, 131, 43), (20, 52, 251, 107)]
    (∀ a b p q : ℕ,
        1 ≤ a →
          a ≤ 80 →
            1 ≤ b →
              b ≤ 80 →
                p.Prime →
                  q.Prime →
                    largest a < p →
                      largest b < q →
                        a * p < b * q →
                          (sig (a * p) - a * p = b * q ∧ sig (b * q) - b * q = a * p ↔
                            (a, b, p, q) ∈ T)) ∧
      T.map (fun (a, b, p, q) ↦ (a * p, b * q)) = [(220, 284), (2620, 2924), (5020, 5564)] := by
  intro sig largest T
  exact ⟨family, by decide⟩

end MetaMathlibExt
