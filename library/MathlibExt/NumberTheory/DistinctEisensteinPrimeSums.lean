/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Card
import MathlibExt.NumberTheory.DistinctEisensteinPrimes
import MathlibExt.NumberTheory.DistinctEisensteinPrimesExistsPrimeModEqFiveBetween

/-!
# Sums of distinct Eisenstein primes

Every Eisenstein integer with nonnegative coordinates outside the exceptional set $B$ is a sum of
pairwise distinct Eisenstein primes with nonnegative coordinates. The origin uses the empty sum.
Breusch's theorem gives an increasing chain of axis primes starting at $11$. In a fixed row, the
covered block and its translate by the next chain prime $q_n$ are adjacent and together cover
through $a+2q_n$, so the initial blocks extend to infinite rows. The same argument in the other
direction and coordinate symmetry cover the interior outside the small corner. On the axes we
combine finite certificates with Makowski's theorem.

## References

* Elchin Hasanalizade, *Sums of Distinct Eisenstein Primes*, INTEGERS **24** (2024), Article A57,
  pp. 1–4, Theorem 1 and Section 3, using Lemma 1, Corollary 1 (p. 2) and Lemmas 2–3.
  https://math.colgate.edu/~integers/y57/y57.pdf
* T. Kløve, *Sums of distinct Gaussian primes*, Nord. Mat. Tidskr. **23** (1975), pp. 20–22.
  Hasanalizade's Lemma 1 adapts Kløve's interval argument to Eisenstein integers.
* R. Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates, dass zwischen x und 2x stets
  Primzahlen liegen*, Math. Z. **34** (1932), pp. 505–526 (Hasanalizade's Lemma 2).
* A. Makowski, *Partitions into unequal primes*, Bull. Acad. Pol. Sci. Sér. Sci. Math. Astron.
  Phys. **8** (1960), pp. 125–126 (Hasanalizade's Lemma 3).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted

open Finset

/-- The paper's three types of primes of `E`, writing
`a + bω` as `(a, b)`: type I, `b = 0` and `a` a
rational prime `≡ 2 (mod 3)`; type II, `a = 0` and `b` a
rational prime `≡ 2 (mod 3)`; type III, `a, b > 0` and
the norm `a² - ab + b²` prime. These types do not cover
every Eisenstein prime lying in `E`: `2 + 2ω`, an
associate of the prime `2` (norm `4`), is of none of
them (not proved here).

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Section 2. -/
def IsEisensteinPrimeInE (z : ℕ × ℕ) : Prop :=
  (z.2 = 0 ∧ z.1.Prime ∧ z.1 % 3 = 2) ∨ (z.1 = 0 ∧ z.2.Prime ∧ z.2 % 3 = 2) ∨
    (0 < z.1 ∧ 0 < z.2 ∧ (z.1 ^ 2 + z.2 ^ 2 - z.1 * z.2).Prime)

/-- Membership in the paper's classification of primes of `E` is decidable.

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Section 2. -/
instance : DecidablePred IsEisensteinPrimeInE := fun _ => by
  unfold IsEisensteinPrimeInE; infer_instance

/-- The paper's exceptional set
`B = A ∪ A^* ∪ {1 + ω, 2 + 2ω, 2 + 4ω, 4 + 2ω}` with
`A = {1, 3, 4, 6, 8, 9, 10, 12, 14, 15, 20, 21, 26, 27,
32, 37, 38, 44, 50, 67, 79}` and `A^* = {aω : a ∈ A}`.

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Section 1. -/
def eisensteinExceptionalSet : Finset (ℕ × ℕ) :=
  let A : Finset ℕ := {1, 3, 4, 6, 8, 9, 10, 12, 14, 15, 20, 21, 26, 27, 32, 37, 38,
    44, 50, 67, 79}
  A.image (fun a => (a, 0)) ∪ A.image (fun a => (0, a)) ∪ {(1, 1), (2, 2), (2, 4), (4, 2)}

/-- **Axis and norm criteria for `IsEisensteinPrimeInE`.** On either nonnegative coordinate
axis, the selected-prime predicate `IsEisensteinPrimeInE` holds exactly at rational primes with
residue $2$ modulo $3$; at a point with both coordinates positive, it holds exactly when the norm
$a^2-ab+b^2$ is a rational prime. It describes the selected primes used in the proof, not every
Eisenstein prime in the sector: $2+2\omega$ is an associate of the prime $2$ but has norm $4$. -/
theorem isEisensteinPrimeInE_iff {a b : ℕ} :
    IsEisensteinPrimeInE (a, b) ↔
      if b = 0 then a.Prime ∧ a % 3 = 2
      else if a = 0 then b.Prime ∧ b % 3 = 2
      else (a ^ 2 + b ^ 2 - a * b).Prime := by
  by_cases hb : b = 0
  · subst b
    simp [IsEisensteinPrimeInE]
  · by_cases ha : a = 0
    · subst a
      simp [IsEisensteinPrimeInE, hb]
    · simp [IsEisensteinPrimeInE, ha, hb, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb]

private def SumFrom {M : Type*} [AddCommMonoid M] (P : M → Prop) (z : M) : Prop :=
  ∃ S : Finset M, (∀ w ∈ S, P w) ∧ ∑ w ∈ S, w = z

private lemma exists_prime_chain :
    ∃ q : ℕ → ℕ, q 0 = 11 ∧ StrictMono q ∧ (∀ n, q (n + 1) ≤ 2 * q n) ∧
      ∀ n, (q n).Prime ∧ q n % 3 = 2 := by
  classical
  have step (p : {n : ℕ // 7 ≤ n}) :
      ∃ r : {n : ℕ // 7 ≤ n}, p.val < r.val ∧ r.val < 2 * p.val ∧
        r.val.Prime ∧ r.val % 3 = 2 := by
    obtain ⟨r, hp, hlt, hh, hm⟩ := exists_prime_modEq_five_between p.val p.property
    exact ⟨⟨r, p.property.trans hlt.le⟩, hlt, hh, hp, by change r % 3 = 2; omega⟩
  choose next hnext using step
  let p (n : ℕ) := next^[n] (⟨11, by decide⟩ : {n : ℕ // 7 ≤ n})
  have hs (n : ℕ) : p (n + 1) = next (p n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n => (p n).val, rfl, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro n
    change (p n).val < (p (n + 1)).val
    rw [hs]
    exact (hnext (p n)).1
  · intro n
    change (p (n + 1)).val ≤ 2 * (p n).val
    rw [hs]
    exact (hnext (p n)).2.1.le
  · intro n
    cases n with
    | zero => exact (by decide : Nat.Prime 11 ∧ 11 % 3 = 2)
    | succ n =>
      change (p (n + 1)).val.Prime ∧ (p (n + 1)).val % 3 = 2
      rw [hs]
      exact (hnext (p n)).2.2

-- At stage n only q 0, ..., q (n - 1) may be used from the chain. The old interval
-- reaches a + q n, and inserting q n covers through a + 2 * q n without a gap.
private lemma extend_interval {M : Type*} [AddCommMonoid M]
    (P : M → Prop) (e : ℕ →+ M) (he : Function.Injective e) (q : ℕ → ℕ)
    (hq : Function.Injective q) (hqpos : ∀ n, 0 < q n) (hd : ∀ n, q (n + 1) ≤ 2 * q n)
    (hp : ∀ n, P (e (q n))) (a : ℕ) (v : M)
    (hbase : ∀ m, a < m → m ≤ a + q 0 →
      SumFrom (fun w => P w ∧ ∀ i, w ≠ e (q i)) (e m + v))
    (m : ℕ) (hm : a < m) : SumFrom P (e m + v) := by
  classical
  have cover (n k : ℕ) (hk : a < k) (hle : k ≤ a + q n) :
      SumFrom (fun w => P w ∧ ∀ i, n ≤ i → w ≠ e (q i)) (e k + v) := by
    induction n generalizing k with
    | zero =>
      obtain ⟨S, hS, hsum⟩ := hbase k hk hle
      exact ⟨S, fun w hw => ⟨(hS w hw).1, fun i _ => (hS w hw).2 i⟩, hsum⟩
    | succ n ih =>
      by_cases hold : k ≤ a + q n
      · obtain ⟨S, hS, hsum⟩ := ih k hk hold
        exact ⟨S, fun w hw => ⟨(hS w hw).1, fun i hi => (hS w hw).2 i (by omega)⟩, hsum⟩
      · have hdouble := hd n
        obtain ⟨S, hS, hsum⟩ := ih (k - q n) (by omega) (by omega)
        have hfresh : e (q n) ∉ S := fun hw => (hS _ hw).2 n le_rfl rfl
        refine ⟨insert (e (q n)) S, ?_, ?_⟩
        · intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact ⟨hp n, fun i hi h => (show n ≠ i by omega) (hq (he h))⟩
          · exact ⟨(hS w hw).1, fun i hi => (hS w hw).2 i (by omega)⟩
        · rw [sum_insert hfresh, hsum, ← add_assoc, ← map_add,
            show q n + (k - q n) = k by omega]
  -- An injective sequence of positive naturals cannot stay below `m`.
  obtain ⟨n, hn⟩ : ∃ n, m ≤ q n := by
    by_contra! hb
    let f (i : Fin m) : Fin (m - 1) := ⟨q i - 1, by
      have hlo := hqpos i
      have hhi := hb i
      omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      apply hq
      have hsub : q i - 1 = q j - 1 := congrArg Fin.val hij
      have hi := hqpos i
      have hj := hqpos j
      omega
    have hc := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨S, hS, hsum⟩ := cover n m hm (by omega)
  exact ⟨S, fun w hw => (hS w hw).1, hsum⟩

/-- **Lemma 1** (analogue of Kløve's lemma): let `H ⊆ E`
contain the distinct natural numbers `x₁, x₂, …` with
`x_{n+1} ≤ 2 x_n`; they are positive, since a zero term would force the next term to be zero
too (the source assumes positive integers; this is derived here). If, for fixed `b`, every
`m + bω` with `a < m ≤ a + x₁` is a sum of distinct elements of
`H \ X`, then every `m + bω` with `m > a` is a sum of
distinct elements of `H`. The sequence is indexed from
`0` (`x 0 = x₁`).

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Lemma 1. -/
theorem sum_distinct_of_doubling_seq_real
    (H : Set (ℕ × ℕ)) (x : ℕ → ℕ) (hinj : Function.Injective x)
    (hdouble : ∀ n, x (n + 1) ≤ 2 * x n)
    (hxH : ∀ n, (x n, 0) ∈ H) (a b : ℕ)
    (hbase : ∀ m, a < m → m ≤ a + x 0 →
      ∃ S : Finset (ℕ × ℕ), (↑S ⊆ H \ Set.range (fun n => (x n, 0))) ∧
        ∑ z ∈ S, z = (m, b)) :
    ∀ m, a < m → ∃ S : Finset (ℕ × ℕ), ↑S ⊆ H ∧ ∑ z ∈ S, z = (m, b) := by
  -- Positivity: a zero term would force the next term to be zero too, against injectivity.
  have hpos : ∀ n, 0 < x n := fun n => Nat.pos_of_ne_zero fun h0 => by
    have h1 : x (n + 1) = 0 := by have := hdouble n; omega
    exact Nat.succ_ne_self n (hinj (h1.trans h0.symm))
  have hseeds (k : ℕ) (hk : a < k) (hle : k ≤ a + x 0) :
      SumFrom (fun z => z ∈ H ∧ ∀ i, z ≠ (x i, 0)) (k, b) := by
    obtain ⟨S, hS, hsum⟩ := hbase k hk hle
    refine ⟨S, ?_, hsum⟩
    intro z hz
    have hmem := hS hz
    exact ⟨hmem.1, fun i hi => hmem.2 ⟨i, hi.symm⟩⟩
  intro m hm
  obtain ⟨S, hS, hsum⟩ := extend_interval (· ∈ H) (AddMonoidHom.inl ℕ ℕ)
    (fun _ _ h => congrArg Prod.fst h) x hinj hpos hdouble hxH a (0, b)
    (fun k hk hle => by simpa using hseeds k hk hle) m hm
  exact ⟨S, hS, by simpa using hsum⟩

/-- **Corollary 1**: the same with the roles of the
coordinates exchanged: let `H ⊆ E` contain `y₁ω, y₂ω, …`
(the pairs `(0, y_n)`) for distinct natural numbers
`y_n` with `y_{n+1} ≤ 2 y_n` (positive as in the source, since a zero term would force the
next term to be zero too; this is derived here), and let `Y` be the set of
these `y_nω`. If, for fixed `a`, every `a + mω` with
`b < m ≤ b + y₁` is a sum of distinct elements of
`H \ Y`, then every `a + mω` with `m > b` is a sum of
distinct elements of `H`. The sequence is indexed from
`0` (`y 0 = y₁`).

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Corollary 1. -/
theorem sum_distinct_of_doubling_seq_omega
    (H : Set (ℕ × ℕ)) (y : ℕ → ℕ) (hinj : Function.Injective y)
    (hdouble : ∀ n, y (n + 1) ≤ 2 * y n)
    (hyH : ∀ n, (0, y n) ∈ H) (a b : ℕ)
    (hbase : ∀ m, b < m → m ≤ b + y 0 →
      ∃ S : Finset (ℕ × ℕ), (↑S ⊆ H \ Set.range (fun n => (0, y n))) ∧
        ∑ z ∈ S, z = (a, m)) :
    ∀ m, b < m → ∃ S : Finset (ℕ × ℕ), ↑S ⊆ H ∧ ∑ z ∈ S, z = (a, m) := by
  -- Positivity: a zero term would force the next term to be zero too, against injectivity.
  have hpos : ∀ n, 0 < y n := fun n => Nat.pos_of_ne_zero fun h0 => by
    have h1 : y (n + 1) = 0 := by have := hdouble n; omega
    exact Nat.succ_ne_self n (hinj (h1.trans h0.symm))
  have hseeds (k : ℕ) (hk : b < k) (hle : k ≤ b + y 0) :
      SumFrom (fun z => z ∈ H ∧ ∀ i, z ≠ (0, y i)) (a, k) := by
    obtain ⟨S, hS, hsum⟩ := hbase k hk hle
    refine ⟨S, ?_, hsum⟩
    intro z hz
    have hmem := hS hz
    exact ⟨hmem.1, fun i hi => hmem.2 ⟨i, hi.symm⟩⟩
  intro m hm
  obtain ⟨S, hS, hsum⟩ := extend_interval (· ∈ H) (AddMonoidHom.inr ℕ ℕ)
    (fun _ _ h => congrArg Prod.snd h) y hinj hpos hdouble hyH b (a, 0)
    (fun k hk hle => by simpa using hseeds k hk hle) m hm
  exact ⟨S, hS, by simpa using hsum⟩

private def rowCutoff (j : Fin 4) : ℕ := #[1, 4, 0, 2][j.val]!

-- Row j + 1 has eleven consecutive seeds starting just above rowCutoff j.
private def rowCertificate (j : Fin 4) (k : Fin 11) : Finset (ℕ × ℕ) :=
  (#[
    #[{(2, 1)}, {(3, 1)}, {(4, 1)}, {(2, 0), (3, 1)}, {(6, 1)}, {(7, 1)},
      {(2, 0), (6, 1)}, {(9, 1)}, {(2, 0), (5, 0), (3, 1)}, {(2, 0), (9, 1)}, {(5, 0), (7, 1)}],
    #[{(5, 2)}, {(5, 0), (1, 2)}, {(2, 0), (5, 2)}, {(5, 0), (3, 2)}, {(9, 2)}, {(5, 0), (5, 2)},
      {(11, 2)}, {(3, 1), (9, 1)}, {(2, 0), (11, 2)}, {(5, 0), (9, 2)}, {(6, 1), (9, 1)}],
    #[{(1, 3)}, {(2, 3)}, {(2, 0), (1, 3)}, {(4, 3)}, {(5, 3)}, {(2, 0), (4, 3)},
      {(7, 3)}, {(3, 1), (5, 2)}, {(2, 0), (7, 3)}, {(10, 3)}, {(11, 3)}],
    #[{(3, 4)}, {(2, 1), (2, 3)}, {(2, 0), (3, 4)}, {(5, 0), (1, 4)}, {(7, 4)},
      {(5, 0), (3, 4)}, {(9, 4)}, {(3, 1), (7, 3)}, {(2, 0), (9, 4)}, {(5, 0), (7, 4)},
      {(2, 1), (11, 3)}]][j.val]!)[k.val]!

private lemma rowCertificate_spec : ∀ (j : Fin 4) (k : Fin 11),
    (∀ w ∈ rowCertificate j k, IsEisensteinPrimeInE w ∧ 0 < w.1 ∧ (w.2 = 0 → w.1 < 11)) ∧
    ∑ w ∈ rowCertificate j k, w = (rowCutoff j + (k.val + 1), j.val + 1) := by decide

private lemma row {q : ℕ → ℕ} (h0 : q 0 = 11) (hq : StrictMono q)
    (hd : ∀ n, q (n + 1) ≤ 2 * q n) (hp : ∀ n, (q n).Prime ∧ q n % 3 = 2)
    (j : Fin 4) (a : ℕ) (ha : 4 < a) :
    SumFrom (fun w : ℕ × ℕ => IsEisensteinPrimeInE w ∧ 0 < w.1) (a, j.val + 1) := by
  have hcut : rowCutoff j ≤ 4 := (by decide : ∀ i : Fin 4, rowCutoff i ≤ 4) j
  simpa using extend_interval (fun w : ℕ × ℕ => IsEisensteinPrimeInE w ∧ 0 < w.1)
    (AddMonoidHom.inl ℕ ℕ) (fun _ _ h => congrArg Prod.fst h) q hq.injective
    (fun n => (hp n).1.pos) hd (fun n => ⟨Or.inl ⟨rfl, hp n⟩, (hp n).1.pos⟩)
    (rowCutoff j) (0, j.val + 1)
    (fun m hlo hhi => by
      rw [h0] at hhi
      let k : Fin 11 := ⟨m - rowCutoff j - 1, by omega⟩
      obtain ⟨hS, hsum⟩ := rowCertificate_spec j k
      refine ⟨rowCertificate j k, ?_, ?_⟩
      · intro w hw
        obtain ⟨hwprime, hwpos, hwsmall⟩ := hS w hw
        refine ⟨⟨hwprime, hwpos⟩, fun i he => ?_⟩
        have h2 : w.2 = 0 := congrArg Prod.snd he
        have h1 : w.1 = q i := congrArg Prod.fst he
        have hi : 11 ≤ q i := h0 ▸ hq.monotone (Nat.zero_le i)
        exact (not_lt_of_ge (h1 ▸ hi)) (hwsmall h2)
      · rw [hsum, show rowCutoff j + (k.val + 1) = m by dsimp [k]; omega]
        simp) a (by omega)

-- For each of the first eleven rows, take a row numbered 1 to 4 and optionally add
-- the vertical primes (0, 2) and (0, 5). These are not used by the horizontal sums.
private def verticalCertificate (k : Fin 11) : Fin 4 × Finset (ℕ × ℕ) :=
  #[(0, ∅), (1, ∅), (2, ∅), (3, ∅), (2, {(0, 2)}), (0, {(0, 5)}), (1, {(0, 5)}),
    (2, {(0, 5)}), (3, {(0, 5)}), (2, {(0, 2), (0, 5)}), (3, {(0, 2), (0, 5)})][k.val]!

private lemma verticalCertificate_spec : ∀ k : Fin 11,
    (∀ w ∈ (verticalCertificate k).2, IsEisensteinPrimeInE w ∧ w.1 = 0 ∧ w.2 < 11) ∧
    (0, (verticalCertificate k).1.val + 1) + ∑ w ∈ (verticalCertificate k).2, w =
      ((0, k.val + 1) : ℕ × ℕ) := by decide

private lemma interior_right (a b : ℕ) (ha : 4 < a) (hb : 0 < b) :
    SumFrom IsEisensteinPrimeInE (a, b) := by
  obtain ⟨q, h0, hq, hd, hp⟩ := exists_prime_chain
  have hseeds (m : ℕ) (hm : 0 < m) (hle : m ≤ q 0) :
      SumFrom (fun w => IsEisensteinPrimeInE w ∧ ∀ i, w ≠ (0, q i)) (a, m) := by
    rw [h0] at hle
    let k : Fin 11 := ⟨m - 1, by omega⟩
    let T := (verticalCertificate k).2
    obtain ⟨hT, hsumT⟩ := verticalCertificate_spec k
    obtain ⟨S, hS, hsumS⟩ := row h0 hq hd hp (verticalCertificate k).1 a ha
    have hdis : Disjoint S T := disjoint_left.mpr (fun w hwS hwT =>
      (Nat.ne_of_gt (hS w hwS).2) ((hT w hwT).2.1))
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact ⟨(hS w hw).1, fun i h => (Nat.ne_of_gt (hS w hw).2) (congrArg Prod.fst h)⟩
      · refine ⟨(hT w hw).1, fun i h => ?_⟩
        have h' : w.2 = q i := congrArg Prod.snd h
        have hi : 11 ≤ q i := h0 ▸ hq.monotone (Nat.zero_le i)
        exact (not_lt_of_ge (h' ▸ hi)) (hT w hw).2.2
    · rw [sum_union hdis, hsumS]
      have h := congrArg (fun z : ℕ × ℕ => (a, 0) + z) hsumT
      simpa [← add_assoc, Prod.mk_add_mk, show k.val + 1 = m by dsimp [k]; omega] using h
  simpa using extend_interval IsEisensteinPrimeInE (AddMonoidHom.inr ℕ ℕ)
    (fun _ _ h => congrArg Prod.snd h) q hq.injective (fun n => (hp n).1.pos) hd
    (fun n => Or.inr (Or.inl ⟨rfl, hp n⟩))
    0 (a, 0) (fun m hm hle => by simpa using hseeds m hm (by simpa using hle)) b hb

private lemma prime_swap (z : ℕ × ℕ) : IsEisensteinPrimeInE z.swap ↔ IsEisensteinPrimeInE z := by
  rcases z with ⟨a, b⟩
  simp only [Prod.swap, IsEisensteinPrimeInE]
  rw [add_comm (b ^ 2), mul_comm b a, and_left_comm (a := 0 < b), or_left_comm]

private lemma vertical_exception_of_axis {a : ℕ} (ha : a ≠ 0)
    (h : (a, 0) ∈ eisensteinExceptionalSet) : (0, a) ∈ eisensteinExceptionalSet := by
  simp only [eisensteinExceptionalSet, mem_union] at h ⊢
  rcases h with (h | h) | h
  · obtain ⟨p, hp, hpair⟩ := mem_image.mp h
    exact Or.inl (Or.inr (mem_image.mpr ⟨p, hp, congrArg Prod.swap hpair⟩))
  · obtain ⟨p, _, hpair⟩ := mem_image.mp h
    exact (ha (congrArg Prod.fst hpair).symm).elim
  · simp at h

private lemma sum_swap {z : ℕ × ℕ} (h : SumFrom IsEisensteinPrimeInE z) :
    SumFrom IsEisensteinPrimeInE z.swap := by
  obtain ⟨S, hS, hsum⟩ := h
  let τ : ℕ × ℕ ≃+ ℕ × ℕ := AddEquiv.prodComm
  refine ⟨S.map τ.toEquiv.toEmbedding, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hw
    exact (prime_swap u).2 (hS u hu)
  · rw [sum_map]
    exact (map_sum τ id S).symm.trans (congrArg τ hsum)

private def cornerCertificate (j k : Fin 4) : Finset (ℕ × ℕ) :=
  (#[#[∅, {(1, 2)}, {(1, 3)}, {(1, 4)}],
    #[{(2, 1)}, ∅, {(2, 3)}, ∅],
    #[{(3, 1)}, {(3, 2)}, {(2, 0), (1, 3)}, {(3, 4)}],
    #[{(4, 1)}, ∅, {(4, 3)}, {(2, 1), (2, 3)}]][j.val]!)[k.val]!

private lemma cornerCertificate_spec : ∀ j k : Fin 4,
    (j.val + 1, k.val + 1) ∉ eisensteinExceptionalSet →
    (∀ w ∈ cornerCertificate j k, IsEisensteinPrimeInE w) ∧
      ∑ w ∈ cornerCertificate j k, w = (j.val + 1, k.val + 1) := by decide

-- Bit i of entry n selects axisPrimes[i] for the sum n. Entries for exceptions are zero.
private def axisMasks : Array ℕ := #[
  0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 4, 0, 5, 0,
  0, 6, 8, 7, 9, 0, 0, 10, 16, 11, 17, 0, 0, 12, 32,
  13, 33, 0, 14, 20, 15, 21, 0, 0, 22, 24, 64, 25, 65, 0,
  26, 40, 128, 41, 129, 0, 28, 48, 256, 49, 257, 30, 44, 72, 512,
  73, 513, 46, 52, 80, 53, 81, 0, 54, 56, 96, 1024, 97, 1025, 58,
  84, 160, 85, 161, 0, 60, 88, 288, 2048, 289, 2049, 90, 104, 192, 4096,
  193, 4097, 92, 112, 320, 113, 321, 94, 108, 176, 384, 177, 385, 110, 116,
  200, 640, 201, 641, 118, 120, 208, 768, 209, 769, 122, 184, 224, 1152, 225,
  1153, 124, 212, 352, 1280, 353, 1281, 188, 216, 416, 1536, 417, 1537, 218, 232,
  672, 2304, 673, 2305, 220, 240, 448, 2560, 449, 2561, 236, 368, 704, 4608, 705,
  4609, 244, 432, 832, 3072, 833, 3073, 248, 456, 896, 5120, 897]

private def axisCertificate (n : ℕ) : Finset ℕ :=
  let axisPrimes : Array ℕ := #[2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89]
  ((range axisPrimes.size).filter fun i => axisMasks[n]!.testBit i).image (fun i => axisPrimes[i]!)

set_option maxRecDepth 8192 in
private lemma axisCertificate_spec : ∀ n : Fin 162, (n.val, 0) ∉ eisensteinExceptionalSet →
    (∀ p ∈ axisCertificate n.val, p.Prime ∧ p % 3 = 2) ∧
      ∑ p ∈ axisCertificate n.val, p = n.val := by decide

private lemma axis (a : ℕ) (ha : (a, 0) ∉ eisensteinExceptionalSet) :
    SumFrom IsEisensteinPrimeInE (a, 0) := by
  have h : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 3 = 2) ∧ ∑ p ∈ S, p = a := by
    by_cases hsmall : a < 162
    · exact ⟨axisCertificate a, axisCertificate_spec ⟨a, hsmall⟩ ha⟩
    · obtain ⟨S, hS, hsum⟩ := eq_sum_distinct_primes_modEq_five a (by omega)
      exact ⟨S, fun p hp => ⟨(hS p hp).1, by have := (hS p hp).2; omega⟩, hsum⟩
  obtain ⟨S, hS, hsum⟩ := h
  let e : ℕ ↪ ℕ × ℕ := ⟨fun p => (p, 0), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨S.map e, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hw
    exact Or.inl ⟨rfl, hS p hp⟩
  · rw [sum_map]
    exact (map_sum (AddMonoidHom.inl ℕ ℕ) id S).symm.trans
      (congrArg (AddMonoidHom.inl ℕ ℕ) hsum)

/-- **Theorem 1**: every element of `E \ B` is a sum
(empty sum allowed) of distinct primes of `E`.

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Theorem 1. -/
theorem exists_sum_distinct_eisensteinPrimes (z : ℕ × ℕ)
    (hz : z ∉ eisensteinExceptionalSet) :
    ∃ S : Finset (ℕ × ℕ), (∀ w ∈ S, IsEisensteinPrimeInE w) ∧ ∑ w ∈ S, w = z := by
  obtain ⟨a, b⟩ := z
  by_cases hb : b = 0
  · subst b
    exact axis a hz
  by_cases ha : a = 0
  · subst a
    exact sum_swap (axis b (fun h => hz (vertical_exception_of_axis hb h)))
  by_cases hbig : 4 < a
  · exact interior_right a b hbig (Nat.pos_of_ne_zero hb)
  by_cases hbig' : 4 < b
  · exact sum_swap (interior_right b a hbig' (Nat.pos_of_ne_zero ha))
  let j : Fin 4 := ⟨a - 1, by omega⟩
  let k : Fin 4 := ⟨b - 1, by omega⟩
  have hj : j.val + 1 = a := by dsimp [j]; omega
  have hk : k.val + 1 = b := by dsimp [k]; omega
  have hz' : (j.val + 1, k.val + 1) ∉ eisensteinExceptionalSet := by simpa only [hj, hk] using hz
  refine ⟨cornerCertificate j k, ?_⟩
  simpa only [hj, hk] using (cornerCertificate_spec j k hz')

end MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted
