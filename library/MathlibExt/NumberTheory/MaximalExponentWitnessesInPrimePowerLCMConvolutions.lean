/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib

/-! # Weighted least common multiples of prime powers -/
namespace MetaMathlibExt
namespace PrimePowerWitnesses
noncomputable section
open Finset Polynomial
private abbrev P (n : ℕ) :=
  ↥n.primeFactors

private abbrev Exp (n : ℕ) (p : P n) :=
  Fin (n.factorization p.val)

private def pp {n : ℕ} (p : P n) (e : Exp n p) :=
  p.val ^ (e.val + 1)

private abbrev topE {n : ℕ} (p : P n) (e : Exp n p) : Prop :=
  e.val + 1 = n.factorization p.val

private abbrev Fib {I J : Type*} (f : I → J) (p : J) :=
  { i : I // f i = p }

private variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def groupE (f : I → J) (E : J → Type*) :
    ((i : I) → E (f i)) ≃ ((p : J) → Fib f p → E p)
    where
  toFun v p z := z.prop ▸ v z.val
  invFun w i := w (f i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv w := by funext p z; obtain ⟨i, rfl⟩ := z; rfl

open scoped Classical in
private lemma regroup {R : Type*} [CommRing R] (f : I → J) (E : J → Type*)
    [∀ j, Fintype (E j)] (test : (p : J) → E p → Prop) (w : (i : I) → E (f i) → R) :
    (∑ v : (i : I) → E (f i),
        if ∀ p : J, ∃ i : Fib f p, test (f i.val) (v i.val) then ∏ i, w i (v i) else 0) =
      ∏ p : J,
        ((∏ i : Fib f p, ∑ j : E p, w i.val (i.prop.symm ▸ j)) -
          ∏ i : Fib f p, ∑ j : E p, if ¬test p j then w i.val (i.prop.symm ▸ j) else 0) := by
  classical
  let ww (p : J) (i : Fib f p) (j : E p) := w i.val (i.prop.symm ▸ j)
  let block (p : J) (v : Fib f p → E p) := if ∃ i, test p (v i) then ∏ i, ww p i (v i) else 0
  have B (p : J) :
    (∑ v : Fib f p → E p, block p v) =
      (∏ i : Fib f p, ∑ j : E p, ww p i j) -
        (∏ i : Fib f p, ∑ j : E p, if ¬test p j then ww p i j else 0) := by
    rw [Fintype.prod_sum, Fintype.prod_sum, ← sum_sub_distrib]; apply sum_congr rfl;
    intro v _; rw [Fintype.prod_ite_zero]; by_cases H : ∃ i, test p (v i)
    · have N : ¬∀ i, ¬test p (v i) := by simpa using H
      simp only [block, ite_eq_left H, ite_eq_right N, sub_zero]
    · have N : ∀ i, ¬test p (v i) := not_exists.mp H
      simp only [block, ite_eq_right H, ite_eq_left N, sub_self]
  change _ = ∏ p, ((∏ i, ∑ j, ww p i j) - (∏ i, ∑ j, if ¬test p j then ww p i j else 0));
  simp_rw [← B]; rw [Fintype.prod_sum]; apply Fintype.sum_equiv (groupE f E); intro v
  have H (p : J) (i : Fib f p) : test p (groupE f E v p i) ↔ test (f i.val) (v i.val) := by
    rcases i with ⟨i, rfl⟩; rfl
  have W (p : J) (i : Fib f p) : ww p i (groupE f E v p i) = w i.val (v i.val) := by
    rcases i with ⟨i, rfl⟩; rfl
  simp only [block, Fintype.prod_ite_zero, H, W];
  rw [Fintype.prod_fiberwise f (fun i ↦ w i (v i))]

private lemma allTop {n k : ℕ} (N : n ≠ 0) (f : Fin k → P n) (v : (i : Fin k) → Exp n (f i)) :
    univ.lcm (fun i ↦ pp (f i) (v i)) = n ↔
      ∀ p : P n, ∃ i : Fib f p, topE (f i.val) (v i.val) := by
  let L := univ.lcm (fun i ↦ pp (f i) (v i));
  have D (i) : pp (f i) (v i) ∣ n := (pow_dvd_pow _ (v i).isLt).trans (Nat.ordProj_dvd n _)
  have Ld : L ∣ n := Finset.lcm_dvd_iff.mpr (fun i _ ↦ D i);
  have L0 : L ≠ 0 := ne_zero_of_dvd_ne_zero N Ld; constructor
  · intro Eq p; by_contra! H; let a := p.val;
    have Pr : a.Prime := Nat.prime_of_mem_primeFactors p.prop;
    have An : a ∣ n := Nat.dvd_of_mem_primeFactors p.prop; let q := n / a;
    have Q0 : q ≠ 0 :=
      Nat.ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero N) An) Pr.pos);
    have Q : q * a = n := Nat.div_mul_cancel An
    have LQ : L ∣ q := by
      apply Finset.lcm_dvd_iff.mpr; intro i _; by_cases b : f i = p
      · let j : ℕ := (v i).val + 1; have V : j ≤ n.factorization (f i).val := (v i).isLt
        have T : j ≠ n.factorization (f i).val := H ⟨i, b⟩;
        have G : (f i).val = a := congrArg Subtype.val b
        have K := congrArg (fun d : ℕ ↦ d.factorization a) Q;
        rw [Nat.factorization_mul Q0 Pr.ne_zero, Finsupp.add_apply,
          Pr.factorization_self] at K;
        change (f i).val ^ j ∣ q; rw [G] at V T ⊢;
        exact (Pr.pow_dvd_iff_le_factorization Q0).mpr (by omega)
      · have C :=
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (f i).prop) Pr).mpr
                (fun T ↦ b (Subtype.ext T))).pow_left
            ((v i).val + 1);
        apply C.dvd_of_dvd_mul_right; rw [Q]; exact D i
    change L = n at Eq; rw [Eq] at LQ;
    exact
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero Q0)
          (Nat.div_lt_self (Nat.pos_of_ne_zero N) Pr.one_lt))
        LQ
  · intro H; apply Nat.dvd_antisymm Ld; apply Nat.ordProj_dvd_ordProj_iff_dvd N L0 |>.mp;
    intro p; by_cases P : p ∈ n.primeFactors
    · obtain ⟨⟨i, Fi⟩, T⟩ := H ⟨p, P⟩;
      have B := dvd_lcm (f := fun i ↦ pp (f i) (v i)) (mem_univ i);
      change (f i).val ^ ((v i).val + 1) ∣ L at B; unfold topE at T; rw [T] at B;
      have eq : (f i).val = p := congrArg Subtype.val Fi; rw [eq] at B;
      exact (Nat.prime_of_mem_primeFactors P).pow_dvd_iff_dvd_ordProj L0 |>.mp B
    · have F : n.factorization p = 0 := Finsupp.notMem_support_iff.mp P; simp [F]

private lemma inversion {R : Type*} [CommRing R] {A : Type*} [Fintype A] (L : A → ℕ)
    (w : A → R) (n : ℕ) (N : 0 < n) :
    (∑ a : A, if L a = n then w a else 0) =
      ∑ d ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius d.1 : R) * ∑ a : A, if L a ∣ d.2 then w a else 0 := by
  classical symm;
  apply
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun d ↦
          ∑ a : A, if L a = d then w a else 0) (g := fun d ↦
          ∑ a : A, if L a ∣ d then w a else 0)).mp
      _ n N;
  intro m M; rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_ite_eq]; simp [M.ne']

private abbrev Assignment (n k : ℕ) :=
  Σ f : Fin k → P n, (i : Fin k) → Exp n (f i)

private def l {n k : ℕ} (a : Assignment n k) : ℕ :=
  univ.lcm (fun i ↦ pp (a.1 i) (a.2 i))

private def num {n k : ℕ} (a : Assignment n k) : ℕ :=
  (univ.filter (fun i ↦ (a.2 i).val + 1 = n.factorization (a.1 i).val)).card

private def wt {n k : ℕ} {R : Type*} [CommRing R] (w : Fin k → ℕ → ℕ → R)
    (a : Assignment n k) : R :=
  ∏ i, w i (a.1 i).val ((a.2 i).val + 1)

private def count {R : Type*} [CommRing R] (n k : ℕ) (w : Fin k → ℕ → ℕ → R) (x : R) : R :=
  ∑ a : Assignment n k, if l a = n then wt w a * x ^ num a else 0

private lemma groupProduct {n k : ℕ} {R : Type*} [CommRing R] (f : Fin k → P n)
    (w : Fin k → ℕ → ℕ → R) (x : R) (v : (i : Fin k) → Exp n (f i)) :
    wt w ⟨f, v⟩ * x ^ (num ⟨f, v⟩) =
      ∏ i, (w i (f i).val ((v i).val + 1) * (if topE (f i) (v i) then x else 1)) :=
  by rw [prod_mul_distrib]; dsimp [wt, num]; rw [prod_ite]; simp [topE]

private def low {R : Type*} [CommRing R] {n k : ℕ} (w : Fin k → ℕ → ℕ → R) (i : Fin k)
    (p : P n) : R :=
  ∑ j : Exp n p, if j.val + 1 = n.factorization p.val then 0 else w i p.val (j.val + 1)

private lemma formula {R : Type*} [CommRing R] (n k : ℕ) (N : n ≠ 0) (w : Fin k → ℕ → ℕ → R)
    (x : R) :
    count n k w x =
      ∑ f : Fin k → P n,
        ∏ p : P n,
          ((∏ i : Fib f p, (low w i.val p + x * w i.val p.val (n.factorization p.val))) -
            ∏ i : Fib f p, low w i.val p) := by
  classical
  unfold count; rw [Fintype.sum_sigma]; apply sum_congr rfl; intro f _;
  let h (i : Fin k) (j : Exp n (f i)) :=
    w i (f i).val (j.val + 1) * (if topE (f i) j then x else 1)
  simp only [l, allTop N, groupProduct];
  refine Eq.trans ?_ ((regroup f (Exp n) (fun p j ↦ topE p j) h).trans ?_)
  · apply sum_congr rfl; intro v _; split_ifs;
    · apply prod_congr rfl; intro i _; unfold h; split_ifs <;> rfl
    rfl
  apply prod_congr rfl; intro p _; congr 1
  · apply prod_congr rfl; intro i _; rcases i with ⟨i, rfl⟩;
    let a := n.factorization (f i).val;
    have A : 0 < a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (f i).prop);
    let last : Fin a := ⟨a - 1, by omega⟩;
    have eq (j : Fin a) : topE (f i) j ↔ j = last := by
      change j.val + 1 = a ↔ _;
      rw [Fin.ext_iff]; dsimp [last]; omega
    have W (j : Exp n (f i)) :
      h i j =
        (if topE (f i) j then 0 else w i (f i).val (j.val + 1)) +
          (if j = last then x * w i (f i).val a else 0) := by
      dsimp [h]; by_cases z : j = last
      · subst j; simp only [ite_eq_left ((eq _).mpr rfl), zero_add];
         rw [show last.val + 1 = a by dsimp [last]; omega, mul_comm];
        simp
      · simp only [ite_eq_right (mt (eq _).mp z), ite_eq_right z, mul_one, add_zero]
    simp_rw [W]; rw [sum_add_distrib]; simp only [sum_ite_eq', mem_univ, ite_true]; rfl
  · apply prod_congr rfl; intro i _; rcases i with ⟨i, rfl⟩; unfold low; apply sum_congr rfl;
    intro j _; by_cases T : topE (f i) j <;> simp [h, T, topE] at *

private lemma mobFormula {R : Type*} [CommRing R] (n k : ℕ) (N : 0 < n)
    (w : Fin k → ℕ → ℕ → R) :
    count n k w 1 =
      ∑ d ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius d.1 : R) *
          ∏ i, ∑ p : P n, ∑ j : Exp n p, if pp p j ∣ d.2 then w i p.val (j.val + 1) else 0 := by
  classical simp only [count, one_pow, mul_one]; rw [inversion _ _ n N]; apply sum_congr rfl;
  intro d _; congr 1; rw [Fintype.sum_sigma]; simp_rw [Fintype.prod_sum]; apply sum_congr rfl;
  intro f _; apply sum_congr rfl; intro v _; rw [Fintype.prod_ite_zero];
  simp only [l, wt, Finset.lcm_dvd_iff, mem_univ, true_implies]; split_ifs <;> rfl

end
end PrimePowerWitnesses
open PrimePowerWitnesses Finset Polynomial

/-- **Maximal-exponent witnesses in weighted prime-power lcm convolutions.**

Fix $n>1$ and $k\ge0$ (at $k=0$ there are no positions, so the LCM is $1\ne n$ and both sides
are $0$). Each position chooses a positive prime power dividing $n$ and
receives a weight depending on the position, prime and exponent. Keep the ordered choices whose
least common multiple is $n$. Their generating polynomial counts the positions attaining the full
exponent of their respective prime using a variable $X$. For any assignment of primes to positions,
its contribution is a product over the primes. At each prime subtract the product of the sums over
lower exponents from the product of the sums over all exponents, weighting the full exponent by $X$.
An unused prime makes this difference zero. At $X=1$ Möbius inversion gives a divisor-sum formula.

Source: Paul Pollack, [Not Always Buried Deep](https://www.pollack-math.net/NABDofficial.pdf#page=235),
Chapter 7, equations (7.17)–(7.18), pp. 222–223, treats pairs of prime powers.
The formula for arbitrary arity, signed weights and counts of maximal exponents is derived here. -/
public theorem maximal_exponent_witnesses_in_prime_power_lcm_convolutions (R : Type*)
    [CommRing R] (n k : ℕ) (N : 1 < n) (w : Fin k → ℕ → ℕ → R) :
    let S := ↥n.primeFactors;
    let e (p : S) := n.factorization p.val;
    let A := Σ f : Fin k → S, (i : Fin k) → Fin (e (f i));
    let L (a : A) := univ.lcm (fun i ↦ (a.1 i).val ^ ((a.2 i).val + 1));
    let W (a : A) := ∏ i, w i (a.1 i).val ((a.2 i).val + 1);
    let hits (a : A) := (univ.filter (fun i ↦ (a.2 i).val + 1 = e (a.1 i))).card
    let lo (i : Fin k) (p : S) :=
      ∑ j : Fin (e p), if j.val + 1 = e p then 0 else w i p.val (j.val + 1)
    (∑ a : A, if L a = n then Polynomial.C (W a) * X ^ hits a else 0) =
        ∑ f : Fin k → S,
          ∏ p : S,
            ((∏ i : { i // f i = p },
                (Polynomial.C (lo i.val p) + X * Polynomial.C (w i.val p.val (e p)))) -
              (∏ i : { i // f i = p }, Polynomial.C (lo i.val p))) ∧
      (∑ a : A, if L a = n then W a else 0) =
        ∑ d ∈ n.divisorsAntidiagonal,
          (ArithmeticFunction.moebius d.1 : R) *
            ∏ i,
              ∑ p : S,
                ∑ j : Fin (e p),
                  if p.val ^ (j.val + 1) ∣ d.2 then w i p.val (j.val + 1) else 0 := by
  intro S e A L W hits lo; constructor
  · have H := formula n k (by omega) (fun i p j ↦ Polynomial.C (w i p j)) X
    refine Eq.trans ?_ (H.trans ?_)
    · unfold count; apply sum_congr rfl; intro a _;
      change (if l a = n then _ else 0) = (if l a = n then _ else 0); split_ifs;
      · simp only [W, wt, map_prod]; rfl
      rfl
    · apply sum_congr rfl; intro f _; apply prod_congr rfl; intro p _;
      have E (i) : Polynomial.C (lo i p) = low (fun i p j ↦ Polynomial.C (w i p j)) i p := by
        simp only [lo, low, map_sum, apply_ite, map_zero, e]
      simp only [E]; rfl
  · have H := mobFormula n k (by omega) w; dsimp only [count] at H;
    simp only [one_pow, mul_one] at H; convert H using 1
    all_goals rfl

end MetaMathlibExt
