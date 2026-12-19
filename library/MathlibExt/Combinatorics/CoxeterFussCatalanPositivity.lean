/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial

/-!
# Positivity of Coxeter q-Fuss–Catalan numbers

Source: AIM workshop Braid groups, clusters and free probability (January 2005), outline by D.
Armstrong, Problem 2.1 (C. Athanasiadis), https://aimath.org/WWN/braidgroups/braidgroups.pdf.
UnsolvedMath record UM-20002706 (`AIM-PROBABILITY-0148`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A finite Coxeter group is a product of irreducible ones, and `h` is the Coxeter number of an
irreducible group, so the statement is made for the irreducible types `A_n` (`n ≥ 1`), `B_n` (`n ≥
2`), `D_n` (`n ≥ 4`), `E₆`, `E₇`, `E₈`, `F₄`, `H₃`, `H₄`, `I₂(m)` (`m ≥ 3`), through their degrees
`dᵢ = eᵢ + 1` (Mathlib has no invariant degrees; standard table, e.g. Humphreys, Reflection groups
and Coxeter groups, §3.7) and `h = max dᵢ`. The table was checked against the group orders `∏ dᵢ`,
the reflection counts `∑ (dᵢ - 1)` and the Catalan numbers `∏ (h + dᵢ)/dᵢ`. With `[a]_q = 1 + ⋯ +
q^{a-1}` the quotient is the list's (its `q + ⋯ + q^a` differ by `q`, which cancels). Nonnegative
integer coefficients: the product is `P` mapped from `ℕ[q]`.

The proof constructs nonnegative polynomials in the fraction field of `ℤ[X]` and then clears
nonzero denominators. Type A uses a q-Vandermonde induction, types B and D use Gaussian
binomials at `q²`, and the dihedral case splits by parity. The exceptional degree lists admit
finite geometric-sum cancellation certificates covering every positive parameter.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.CoxeterFussCatalanPositivityAIMProbabilityProblem148Wanted

open Polynomial

/-- **q-integers.** For a natural number $a$, the $q$-integer is the integer polynomial
$[a]_q = 1 + q + \dots + q^{a-1} = \sum_{i=0}^{a-1} q^i$; in particular $[0]_q = 0$. -/
noncomputable def qInt (a : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range a, X ^ i

/-- **Types of irreducible finite Coxeter groups.** The labels $A_n$, $B_n$, $D_n$ and $I_2(m)$
for natural numbers $n$ and $m$, together with $E_6$, $E_7$, $E_8$, $F_4$, $H_3$ and $H_4$. Every
natural number parameter is allowed here; the classification of irreducible finite Coxeter groups
uses $A_n$ ($n \ge 1$), $B_n$ ($n \ge 2$), $D_n$ ($n \ge 4$), the six exceptional labels and the
dihedral types $I_2(m)$ ($m \ge 3$). -/
inductive CoxeterType
  | A (n : ℕ)
  | B (n : ℕ)
  | D (n : ℕ)
  | E6
  | E7
  | E8
  | F4
  | H3
  | H4
  | I2 (m : ℕ)

namespace CoxeterType

/-- **Valid Coxeter types.** A Coxeter type is valid when it lies in the parameter range of the
classification of irreducible finite Coxeter groups: $A_n$ is valid when $n \ge 1$, $B_n$ when
$n \ge 2$, $D_n$ when $n \ge 4$ and $I_2(m)$ when $m \ge 3$, while $E_6$, $E_7$, $E_8$, $F_4$,
$H_3$ and $H_4$ are always valid. -/
def IsValid : CoxeterType → Prop
  | A n => 1 ≤ n
  | B n => 2 ≤ n
  | D n => 4 ≤ n
  | I2 m => 3 ≤ m
  | _ => True

/-- **Degrees of the irreducible finite Coxeter groups.** The list of degrees $d_1, \dots, d_r$ of
the basic invariants of a Coxeter type (so $d_i = e_i + 1$ for the exponents $e_i$) is:
$2, 3, \dots, n + 1$ for $A_n$; $2, 4, \dots, 2n$ for $B_n$; $n, 2, 4, \dots, 2n - 2$ for $D_n$;
$2, 5, 6, 8, 9, 12$ for $E_6$; $2, 6, 8, 10, 12, 14, 18$ for $E_7$;
$2, 8, 12, 14, 18, 20, 24, 30$ for $E_8$; $2, 6, 8, 12$ for $F_4$; $2, 6, 10$ for $H_3$;
$2, 12, 20, 30$ for $H_4$; and $2, m$ for $I_2(m)$. -/
def degrees : CoxeterType → List ℕ
  | A n => (List.range n).map (· + 2)
  | B n => (List.range n).map fun i => 2 * (i + 1)
  | D n => n :: (List.range (n - 1)).map fun i => 2 * (i + 1)
  | E6 => [2, 5, 6, 8, 9, 12]
  | E7 => [2, 6, 8, 10, 12, 14, 18]
  | E8 => [2, 8, 12, 14, 18, 20, 24, 30]
  | F4 => [2, 6, 8, 12]
  | H3 => [2, 6, 10]
  | H4 => [2, 12, 20, 30]
  | I2 m => [2, m]

/-- **Coxeter number.** The Coxeter number $h$ of a Coxeter type is the largest of its degrees,
and $0$ if its list of degrees is empty. -/
def coxeterNumber (T : CoxeterType) : ℕ :=
  T.degrees.foldr max 0

end CoxeterType

/-- **AIM Problem 2.1: positivity of q-Fuss-Catalan numbers.** The claim that for every type $T$
among $A_n$ ($n \ge 1$), $B_n$ ($n \ge 2$), $D_n$ ($n \ge 4$), $E_6$, $E_7$, $E_8$, $F_4$, $H_3$,
$H_4$ and $I_2(m)$ ($m \ge 3$) of irreducible finite Coxeter groups, with degrees
$d_1, \dots, d_r$ and Coxeter number $h$ (the largest degree), and every integer $k \ge 1$, there
is a polynomial $P(q)$ with nonnegative integer coefficients such that
$P(q) \prod_i [d_i]_q = \prod_i [kh + d_i]_q$, where $[a]_q = 1 + q + \dots + q^{a-1}$ is the
$q$-integer. Equivalently, $\prod_i [kh + d_i]_q / [d_i]_q$ is a polynomial in $q$ with
nonnegative integer coefficients. -/
def coxeterFussCatalanPositive : Prop :=
  ∀ T : CoxeterType, T.IsValid → ∀ k : ℕ, 1 ≤ k →
    ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * (T.degrees.map qInt).prod =
      (T.degrees.map fun d => qInt (k * T.coxeterNumber + d)).prod


private abbrev K := FractionRing ℤ[X]
private noncomputable abbrev emb := algebraMap ℤ[X] K
private noncomputable abbrev q : K := emb X
private noncomputable def liftP : ℕ[X] →+* K := emb.comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))
private def Good (z : K) : Prop := ∃ p : ℕ[X], liftP p = z

private lemma good_one : Good 1 := ⟨1, map_one _⟩
private lemma good_zero : Good 0 := ⟨0, map_zero _⟩
private lemma good_q : Good q := ⟨X, by simp [liftP]⟩
private lemma Good.add {x y : K} (hx : Good x) (hy : Good y) : Good (x + y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨p + s, map_add _ _ _⟩
private lemma Good.mul {x y : K} (hx : Good x) (hy : Good y) : Good (x * y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨p * s, map_mul _ _ _⟩
private lemma Good.pow {x : K} (hx : Good x) (n : ℕ) : Good (x ^ n) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨p ^ n, map_pow _ _ _⟩
private lemma good_sum {α : Type*} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, Good (f i)) :
    Good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

private noncomputable abbrev U (n : ℕ) : K := 1 - q ^ n
private lemma q_ne_zero : q ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ[X] K)).2 Polynomial.X_ne_zero
private lemma u_ne {n : ℕ} (hn : 0 < n) : U n ≠ 0 := by
  intro h
  have he : emb (1 : ℤ[X]) = emb (X ^ n) := by simpa using (sub_eq_zero.mp h)
  have eq := (IsFractionRing.injective ℤ[X] K) he
  have := congrArg (Polynomial.eval (0 : ℤ)) eq
  simp [zero_pow (by omega : n ≠ 0)] at this
private lemma u_add (a b : ℕ) : U (a + b) = U a + q ^ a * U b := by
  simp only [U, pow_add]; ring
private lemma good_ratio {d n : ℕ} (hd : 0 < d) (h : d ∣ n) : Good (U n / U d) := by
  obtain ⟨m, rfl⟩ := h
  induction m with
  | zero => simpa [U] using good_zero
  | succ m ih =>
    rw [Nat.mul_succ, u_add, add_div, mul_div_cancel_right₀ _ (u_ne hd)]
    exact ih.add (good_q.pow _)

private noncomputable abbrev G (t n j : ℕ) : K := MathlibExt.gaussBinom (q ^ t) n j
private noncomputable abbrev F (t n : ℕ) : K := MathlibExt.qPochFin (q ^ t) n
private lemma f_succ (t n : ℕ) : F t (n + 1) = F t n * U (t * (n + 1)) := by
  simp only [F, MathlibExt.qPochFin_succ, U, pow_mul]
private lemma f_ne {t : ℕ} (ht : 0 < t) (n : ℕ) : F t n ≠ 0 := by
  induction n with
  | zero => simp [F]
  | succ n ih => rw [f_succ]; exact mul_ne_zero ih (u_ne (by positivity))
private lemma g_fac {n j t : ℕ} (ht : 0 < t) (hj : j ≤ n) :
    G t n j = F t n / (F t j * F t (n - j)) := by
  apply (eq_div_iff (mul_ne_zero (f_ne ht _) (f_ne ht _))).2
  simpa only [← mul_assoc] using MathlibExt.gaussBinom_mul_qPochFin_mul_qPochFin (q ^ t) n j hj
private lemma g_good (t n j : ℕ) : Good (G t n j) := by
  induction n generalizing j with
  | zero => cases j <;> simp [G, good_one, good_zero]
  | succ n ih =>
    cases j with
    | zero => simpa [G] using good_one
    | succ j =>
      rw [show G t (n + 1) (j + 1) = _ from MathlibExt.gaussBinom_succ_succ _ _ _]
      exact (ih j).add (((good_q.pow t).pow _).mul (ih _))

-- The coefficient of a finite product of linear factors gives the q-Vandermonde convolution.
private def tri : ℕ → ℕ | 0 => 0 | n + 1 => tri n + n
private lemma tri_add (i j : ℕ) : tri (i + j) = tri i + tri j + i * j := by
  induction j with
  | zero => simp [tri]
  | succ j ih => rw [Nat.add_succ, tri, ih, tri, Nat.mul_succ]; omega
private noncomputable def row (a : ℕ) : ℕ → K[X]
  | 0 => 1
  | n + 1 => (1 + C (q ^ a) * X) * row (a + 1) n
private lemma row_add (a n m : ℕ) : row a (n + m) = row a n * row (a + n) m := by
  induction n generalizing a with
  | zero => simp [row]
  | succ n ih =>
    rw [Nat.succ_add, row, row, ih]
    rw [mul_assoc, show a + 1 + n = a + (n + 1) by omega]
private lemma row_coeff (a n j : ℕ) :
    (row a n).coeff j = q ^ (a * j + tri j) * G 1 n j := by
  induction n generalizing a j with
  | zero => cases j <;> simp [row, tri, G, Polynomial.coeff_one]
  | succ n ih =>
    cases j with
    | zero => simp [row, add_mul, mul_assoc, ih, G, tri]
    | succ j =>
      change ((1 + C (q ^ a) * X) * row (a + 1) n).coeff (j + 1) = _
      rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih, ih]
      change _ = q ^ (a * (j + 1) + (tri j + j)) * G 1 (n + 1) (j + 1)
      rw [show G 1 (n + 1) (j + 1) = G 1 n j + q ^ (j + 1) * G 1 n (j + 1) by
        simp only [G, pow_one, MathlibExt.gaussBinom_succ_succ]]
      have h₁ : (a + 1) * (j + 1) + tri (j + 1) = (a * (j + 1) + (tri j + j)) + (j + 1) := by
        rw [tri]; ring
      have h₂ : a + ((a + 1) * j + tri j) = a * (j + 1) + (tri j + j) := by ring
      rw [h₁, pow_add _ _ (j + 1), ← mul_assoc (q ^ a),
        ← pow_add q a ((a + 1) * j + tri j), h₂]; ring

private lemma vand (a b s : ℕ) :
    G 1 (a + b) s = ∑ p ∈ Finset.antidiagonal s,
      q ^ ((a - p.1) * p.2) * G 1 a p.1 * G 1 b p.2 := by
  apply mul_left_cancel₀ (pow_ne_zero (tri s) q_ne_zero)
  have hr := congrArg (fun f : K[X] => f.coeff s) (row_add 0 a b)
  simp only [row_coeff, zero_mul, zero_add, Polynomial.coeff_mul] at hr
  rw [hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hp
  have hij : i + j = s := Finset.mem_antidiagonal.mp hp
  subst s
  by_cases hi : i ≤ a
  · have he : tri (i + j) + (a - i) * j = tri i + (a * j + tri j) := by
      rw [tri_add, Nat.sub_mul]; have := Nat.mul_le_mul_right j hi; omega
    calc
      q ^ tri i * G 1 a i * (q ^ (a * j + tri j) * G 1 b j) =
          q ^ (tri i + (a * j + tri j)) * (G 1 a i * G 1 b j) := by rw [pow_add]; ring
      _ = _ := by rw [← he, pow_add]; ring
  · simp [G, MathlibExt.gaussBinom_eq_zero_of_lt _ _ _ (by omega : a < i)]

private noncomputable abbrev H (n s : ℕ) : K := G 1 (n - 1 + s) s
private lemma g_step {t n j : ℕ} (ht : 0 < t) (hj : j ≤ n) :
    G t (n + 1) (j + 1) * U (t * (j + 1)) = U (t * (n + 1)) * G t n j := by
  rw [g_fac ht (by omega : j + 1 ≤ n + 1), g_fac ht hj, Nat.succ_sub_succ_eq_sub,
    f_succ, f_succ]
  field_simp [f_ne ht, u_ne (Nat.mul_pos ht (Nat.succ_pos j))]
private lemma g_symm (t n j : ℕ) (ht : 0 < t) (hj : j ≤ n) : G t n (n - j) = G t n j := by
  rw [g_fac ht (Nat.sub_le ..), g_fac ht hj, show n - (n - j) = j by omega, mul_comm]
private lemma vand_good (a b s : ℕ) (x : K)
    (h : ∀ i j, i + j = s → Good (G 1 a i * G 1 b j * x)) : Good (G 1 (a + b) s * x) := by
  rw [vand, Finset.sum_mul]
  apply good_sum
  rintro ⟨i, j⟩ hp
  simpa only [mul_assoc] using (good_q.pow ((a - i) * j)).mul
    (h i j (Finset.mem_antidiagonal.mp hp))
private lemma transfer (a b : K) {d e f g : ℕ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hfg : f ∣ g) (ha : Good (a * (U e / U d))) (hb : Good (b * (U f / U e))) :
    Good (a * b * (U g / U d)) := by
  convert (ha.mul hb).mul (good_ratio hf hfg) using 1
  field_simp [u_ne hd, u_ne he, u_ne hf]
private lemma gcd_transfer (d i j : ℕ) : (d.gcd i).gcd j ∣ d.gcd (i + j) := by
  have h := Nat.gcd_dvd_left (d.gcd i) j
  exact Nat.dvd_gcd (h.trans (Nat.gcd_dvd_left d i))
    (Nat.dvd_add (h.trans (Nat.gcd_dvd_right d i)) (Nat.gcd_dvd_right _ _))

-- Write E(n,s) for the subset Gaussian and H(n,s) for the multiset Gaussian. If d divides
-- n, both enumerators times [gcd(d,s)]/[d] have nonnegative coefficients. For E split the
-- alphabet at d, unless d = n, when the factorial formula reduces E to a smaller H. For H
-- split its Gaussian at n: the factors are E(n,i) and H(i,s-i). The remaining denominator
-- after the first factor is [gcd(d,i)], which divides the alphabet size of the second in
-- the sense gcd(d,i) ∣ i. Strong induction on n+s handles both reductions.
private def EPos (n s : ℕ) : Prop := ∀ d, 0 < d → d ∣ n → Good (G 1 n s * (U (d.gcd s) / U d))
private def HPos (n s : ℕ) : Prop := 0 < n → ∀ d, 0 < d → d ∣ n →
  Good (H n s * (U (d.gcd s) / U d))
private lemma positive_step (n s : ℕ)
    (ih : ∀ a b, a + b < n + s → EPos a b ∧ HPos a b) : EPos n s ∧ HPos n s := by
  have ep : EPos n s := by
    intro d hd hdn
    by_cases hs : s = 0
    · subst s; simpa [G, u_ne hd] using good_one
    by_cases hsn : s ≤ n
    · by_cases heq : d = n
      · subst d
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        have hj : j ≤ m := by omega
        let b := m - j
        have hmb : j + b = m := by dsimp [b]; omega
        have hgb : (m + 1).gcd (j + 1) = (j + 1).gcd b := by
          apply Nat.dvd_antisymm
          · exact Nat.dvd_gcd (Nat.gcd_dvd_right ..) (by
              change (m + 1).gcd (j + 1) ∣ m - j
              rw [← Nat.succ_sub_succ_eq_sub m j]
              exact Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
          · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left ..)
            rw [show m + 1 = (j + 1) + b by omega]
            exact Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
        have hp := (ih (j + 1) b (by omega)).2 (by omega) _ (by omega) (dvd_refl _)
        have hh : H (j + 1) b = G 1 m j := by
          change G 1 (j + 1 - 1 + b) b = _
          rw [show j + 1 - 1 + b = m by omega]; exact g_symm 1 m j (by decide) hj
        have hs' := g_step (t := 1) (by decide) hj
        simp only [one_mul] at hs'
        rw [hh, ← hgb] at hp
        convert hp using 1
        change G 1 (m + 1) (j + 1) * (U ((m + 1).gcd (j + 1)) / U (m + 1)) = _
        have hn0 := u_ne (Nat.succ_pos m)
        have hj0 := u_ne (Nat.succ_pos j)
        calc
          _ = (G 1 (m + 1) (j + 1) * U (j + 1)) * U ((m + 1).gcd (j + 1)) /
              (U (m + 1) * U (j + 1)) := by field_simp [hn0, hj0]
          _ = _ := by rw [hs']; field_simp [hn0, hj0]
      · have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn) heq
        have hn : d + (n - d) = n := by omega
        rw [← hn] at ⊢
        apply vand_good
        intro i j hij
        have he := Nat.gcd_pos_of_pos_left i hd
        have hf := Nat.gcd_pos_of_pos_left j he
        apply transfer _ _ hd he hf (hij ▸ gcd_transfer d i j)
        · exact (ih d i (by omega)).1 _ hd (dvd_refl _)
        · exact (ih (n - d) j (by omega)).1 _ he
            ((Nat.gcd_dvd_left d i).trans (Nat.dvd_sub hdn (dvd_refl d)))
    · simpa [G, MathlibExt.gaussBinom_eq_zero_of_lt _ _ _ (by omega : n < s)] using good_zero
  refine ⟨ep, ?_⟩
  intro hn d hd hdn
  by_cases hs : s = 0
  · subst s; simpa [H, G, u_ne hd] using good_one
  change Good (G 1 (n - 1 + s) s * _)
  rw [show n - 1 + s = n + (s - 1) by omega]
  apply vand_good
  intro i j hij
  by_cases hi : i = 0
  · have hj : s - 1 < j := by omega
    simpa [G, MathlibExt.gaussBinom_eq_zero_of_lt _ _ _ hj] using good_zero
  have he := Nat.gcd_pos_of_pos_left i hd
  have hf := Nat.gcd_pos_of_pos_left j he
  apply transfer _ _ hd he hf (hij ▸ gcd_transfer d i j)
  · by_cases his : i = s
    · subst i; exact ep d hd hdn
    · exact (ih n i (by omega)).1 _ hd hdn
  · have h := (ih i j (by omega)).2 (by omega) _ he (Nat.gcd_dvd_right d i)
    simpa only [H, show i - 1 + j = s - 1 by omega] using h
private lemma positive_pair (n s : ℕ) : EPos n s ∧ HPos n s := by
  generalize h : n + s = w
  induction w using Nat.strong_induction_on generalizing n s with
  | ind w ih => exact positive_step n s (fun a b hab => ih (a + b) (by omega) a b rfl)

private noncomputable def vprod (a : ℕ) (ds : List ℕ) : K := (ds.map (fun d => U (a + d))).prod
private noncomputable abbrev ratio (a : ℕ) (ds : List ℕ) : K := vprod a ds / vprod 0 ds
private lemma v_ne (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) : vprod 0 ds ≠ 0 := by
  induction ds with
  | nil => simp [vprod]
  | cons d ds ih =>
    exact mul_ne_zero (u_ne (by simpa using h d (by simp))) (ih (fun j hj => h j (by simp [hj])))
private lemma emb_qInt (n : ℕ) : emb (qInt n) * U 1 = U n := by
  induction n with
  | zero => simp [qInt, U]
  | succ n ih =>
    rw [show qInt (n + 1) = qInt n + X ^ n by simp [qInt, Finset.sum_range_succ], map_add,
      add_mul, ih, map_pow, u_add]
private lemma emb_prod (a : ℕ) (ds : List ℕ) :
    emb ((ds.map (fun d => qInt (a + d))).prod) * U 1 ^ ds.length = vprod a ds := by
  induction ds with
  | nil => simp [vprod]
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ]
    change _ = U (a + d) * vprod a ds
    rw [← ih, ← emb_qInt (a + d)]; ring
private lemma finish (ds : List ℕ) (a : ℕ) (hd : ∀ d ∈ ds, 0 < d) (h : Good (ratio a ds)) :
    ∃ p : ℕ[X], p.map (Nat.castRingHom ℤ) * (ds.map qInt).prod =
      (ds.map (fun d => qInt (a + d))).prod := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, (IsFractionRing.injective ℤ[X] K) ?_⟩
  rw [map_mul]
  apply mul_right_cancel₀ (pow_ne_zero ds.length (u_ne (by decide : 0 < 1)))
  rw [mul_assoc, emb_prod]
  have e := emb_prod 0 ds
  simp only [zero_add] at e
  change liftP p * _ = _
  rw [e, hp]; exact div_mul_cancel₀ _ (v_ne ds hd)

private def span (t a n : ℕ) : List ℕ := (List.range n).map (fun i => t * (a + i + 1))
private lemma span_pos {t : ℕ} (ht : 0 < t) (a n : ℕ) (d : ℕ) (hd : d ∈ span t a n) : 0 < d := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; positivity
private lemma span_succ (t a n : ℕ) : span t a (n + 1) = span t a n ++ [t * (a + n + 1)] := by
  simp [span, List.range_succ]
private lemma span_max (t a n : ℕ) : (span t a (n + 1)).foldr max 0 = t * (a + n + 1) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span_succ, List.foldr_append]; simp only [List.foldr_cons, List.foldr_nil, Nat.max_zero]
    suffices h : ∀ (l : List ℕ) (v : ℕ), (∀ i ∈ l, i ≤ v) → l.foldr max v = v by
      apply h; intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact Nat.mul_le_mul_left _ (by have := List.mem_range.mp hj; omega)
    intro l v hl
    induction l with
    | nil => rfl
    | cons i l ih' => rw [List.foldr_cons, ih' (fun j hj => hl j (by simp [hj])),
        max_eq_right (hl _ (by simp))]
private lemma vspan (t a b n : ℕ) (ht : 0 < t) :
    vprod (t * b) (span t a n) = F t (a + b + n) / F t (a + b) := by
  induction n with
  | zero => simp [span, vprod, f_ne ht]
  | succ n ih =>
    rw [span_succ]; simp only [vprod, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, show a + b + (n + 1) = (a + b + n) + 1 by omega, f_succ,
      show t * b + t * (a + n + 1) = t * (a + b + n + 1) by ring]; ring
private lemma span_gauss (t b n : ℕ) (ht : 0 < t) : ratio (t * b) (span t 0 n) = G t (b + n) n := by
  have hz : vprod 0 (span t 0 n) = F t n := by simpa [F] using vspan t 0 0 n ht
  rw [ratio, vspan t 0 b n ht, hz, g_fac ht (by omega : n ≤ b + n)]
  simp only [zero_add, Nat.add_sub_cancel]; ring
private lemma typeA (n k : ℕ) : Good (ratio (k * (n + 1)) (span 1 1 n)) := by
  let r := n + 1
  let s := k * r + 1
  have hg : r.gcd s = 1 := by simp [s]
  have hp := (positive_pair r s).2 (by dsimp [r]; omega) r (by dsimp [r]; omega) (dvd_refl _)
  rw [hg] at hp
  convert hp using 1
  change vprod (k * r) (span 1 1 n) / vprod 0 (span 1 1 n) = _
  rw [show k * r = 1 * (k * r) by simp, vspan 1 1 (k * r) n (by decide)]
  have hv := vspan 1 1 0 n (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at hv
  rw [hv, H, g_fac (by decide) (by dsimp [r, s]; omega),
    show 1 + k * r = s by dsimp [s]; omega, show 1 + n = r by dsimp [r]; omega,
    show r - 1 + s = n + s by simp [r], Nat.add_sub_cancel, Nat.add_comm s n]
  have fr := f_succ 1 n
  have fo := f_succ 1 0
  simp only [one_mul, MathlibExt.qPochFin_zero, one_mul] at fr fo
  change F 1 (n + s) / F 1 s / (F 1 (n + 1) / F 1 1) = _
  rw [fr, fo]
  dsimp [r]
  field_simp [f_ne (by decide : 0 < 1), u_ne (Nat.succ_pos n), u_ne (by decide : 0 < 1)]
private lemma adjacent (c m : ℕ) (hm : 0 < m) :
    G 2 (m + c) (c + 1) * U (2 * (c + 1)) = G 2 (m + c) c * U (2 * m) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [g_fac (by decide) (by omega : c + 1 ≤ b + 1 + c),
    g_fac (by decide) (by omega : c ≤ b + 1 + c),
    show b + 1 + c - (c + 1) = b by omega, show b + 1 + c - c = b + 1 by omega,
    f_succ 2 c, f_succ 2 b]
  field_simp [f_ne (by decide : 0 < 2), u_ne (by omega : 0 < 2 * (c + 1)),
    u_ne (by omega : 0 < 2 * (b + 1))]
private lemma typeD (c m : ℕ) (hm : 0 < m) : Good (ratio (2 * m) ((c + 1) :: span 2 0 c)) := by
  let n := c + 1
  have hp := (g_good 2 (m + c) c).add (((good_q.pow n).mul (good_one.add (good_q.pow n))).mul
    (g_good 2 (m + c) n))
  convert hp using 1
  change U (2 * m + n) * vprod (2 * m) (span 2 0 c) / (U (0 + n) * vprod 0 (span 2 0 c)) = _
  rw [mul_div_mul_comm, ← ratio, span_gauss _ _ _ (by decide), zero_add,
    Nat.add_comm (2 * m) n, u_add]
  have e := adjacent c m hm
  change G 2 (m + c) n * U (2 * n) = _ at e
  have ee : U (2 * n) = U n * (1 + q ^ n) := by rw [two_mul, u_add]; ring
  rw [ee] at e
  field_simp [u_ne (by dsimp [n]; omega : 0 < n)]
  linear_combination - (q ^ n) * e

-- A certificate either cancels one divisible q-integer, or cuts a numerator into two
-- geometric intervals, one for each of two possible denominator cancellations.
private inductive Cut where
  | done
  | one (i j : ℕ) (rest : Cut)
  | split (i j h c : ℕ) (left right : Cut)

private def item (l : List ℕ) (i : ℕ) := l[i]?.getD 0
private def Cut.check : Cut → ℕ → List ℕ → List ℕ → Bool
  | .done, _, ds, vs => ds.isEmpty && vs.isEmpty
  | .one i j z, p, ds, vs =>
    let d := item ds i
    decide (i < ds.length ∧ j < vs.length ∧ 0 < d ∧ d ∣ p ∧ d ∣ item vs j) &&
      z.check p (ds.eraseIdx i) (vs.eraseIdx j)
  | .split i j h c l r, p, ds, vs =>
    let d := item ds i
    let e := item ds h
    let x := c * d
    let v := item vs j
    decide (i < ds.length ∧ j < vs.length ∧ h < ds.length ∧ 0 < d ∧ 0 < e ∧
      x ≤ v ∧ e ∣ p ∧ e ∣ v - x) &&
      (l.check p (ds.eraseIdx i) (vs.eraseIdx j) && r.check p (ds.eraseIdx h) (vs.eraseIdx j))
private lemma extract (a : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    vprod a xs = U (a + item xs i) * vprod a (xs.eraseIdx i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [vprod, item]
    | succ i =>
      have h := ih i (by simpa using hi)
      simpa [vprod, item, List.eraseIdx, mul_left_comm] using congrArg (U (a + x) * ·) h
private lemma take_ratio (m : ℕ) {p d v : ℕ} (hd : 0 < d) (hdp : d ∣ p) (hdv : d ∣ v) :
    Good (U (p * m + v) / U d) := good_ratio hd (Nat.dvd_add (dvd_mul_of_dvd_left hdp m) hdv)
private lemma Cut.sound (z : Cut) (p m : ℕ) (ds vs : List ℕ) (hc : z.check p ds vs = true) :
    Good (vprod (p * m) vs / vprod 0 ds) := by
  induction z generalizing ds vs with
  | done => cases ds <;> cases vs <;> simp_all [Cut.check, vprod, good_one]
  | one i j z ih =>
    simp only [Cut.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hi, hj, hd, hp, hv⟩, hr⟩ := hc
    rw [extract _ vs j hj, extract _ ds i hi, zero_add, mul_div_mul_comm]
    exact (take_ratio m hd hp hv).mul (ih _ _ hr)
  | split i j h c l r il ir =>
    simp only [Cut.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hi, hj, hh, hd, he, hx, hp, hv⟩, hl, hr⟩ := hc
    let x := c * item ds i
    let y := p * m + (item vs j - x)
    have eq : p * m + item vs j = x + y := by dsimp [x, y]; omega
    have h₁ : Good (U x * vprod (p * m) (vs.eraseIdx j) / vprod 0 ds) := by
      rw [extract 0 ds i hi, zero_add, mul_div_mul_comm]
      exact (good_ratio hd (dvd_mul_left _ _)).mul (il _ _ hl)
    have h₂ : Good (U y * vprod (p * m) (vs.eraseIdx j) / vprod 0 ds) := by
      rw [extract 0 ds h hh, zero_add, mul_div_mul_comm]
      exact (take_ratio m he hp hv).mul (ir _ _ hr)
    rw [extract _ vs j hj, eq, u_add]
    convert h₁.add ((good_q.pow x).mul h₂) using 1; ring

-- For k = L*m + r, each shifted degree is (L*h)*m + (r*h+d). At a direct step choose
-- a denominator dividing both its base numerator and L*h. At a split, write a base
-- numerator as c*d + b, cancel d in the first summand and a divisor of b and L*h in the
-- second. The tables record choices only: check verifies all divisions and both subtrees.
-- They can be found by trying single cancellations first, then pairs of denominators.
-- A direct step packs two three-bit indices. A split also stores the second index,
-- the multiple cut off on the left, and the bit length of its first subcertificate.
private def unpack : ℕ → ℕ → Cut
  | 0, _ => .done
  | n + 1, v =>
    if v % 2 = 0 then .one (v / 2 % 8) (v / 16 % 8) (unpack n (v / 128))
    else
      let bits := v / 32768 % 1024
      .split (v / 2 % 8) (v / 16 % 8) (v / 128 % 8) (v / 1024 % 32)
        (unpack n (v / 33554432 % 2 ^ bits)) (unpack n (v / 33554432 / 2 ^ bits))
private lemma periodic (L h k : ℕ) (hL : 0 < L) (hk : 0 < k) (ds : List ℕ) (codes : Array ℕ)
    (hc : ∀ i : Fin L, (unpack ds.length (codes[i.val]?.getD 0)).check (L * h) ds
      (ds.map (fun d => (i.val + 1) * h + d)) = true) : Good (ratio (k * h) ds) := by
  let i : Fin L := ⟨(k - 1) % L, Nat.mod_lt _ hL⟩
  let m := (k - 1) / L
  have eq : L * m + (i.val + 1) = k := by
    have := Nat.div_add_mod (k - 1) L
    dsimp [m, i]; omega
  have e := (unpack ds.length (codes[i.val]?.getD 0)).sound (L * h) m ds _ (hc i)
  convert e using 1
  unfold ratio vprod
  simp only [List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro d _
  congr 1
  rw [← eq]; ring

private def codesH3 : Array ℕ :=
  #[292, 147584, 2340]

private lemma posH3 (k : ℕ) (hk : 0 < k) : Good (ratio (k * 10) [2, 6, 10]) :=
  periodic 3 10 k (by decide) hk _ codesH3 (by decide +kernel)

private def codesH4 : Array ℕ :=
  #[1298308282175784195, 299574]

private lemma posH4 (k : ℕ) (hk : 0 < k) : Good (ratio (k * 30) [2, 12, 20, 30]) :=
  periodic 2 30 k (by decide) hk _ codesH4 (by decide +kernel)

private def codesF4 : Array ℕ :=
  #[18890770, 299574]

private lemma posF4 (k : ℕ) (hk : 0 < k) : Good (ratio (k * 12) [2, 6, 8, 12]) :=
  periodic 2 12 k (by decide) hk _ codesF4 (by decide +kernel)

private def codesE6 : Array ℕ :=
  #[0x4a4081612442448a2891480985930fc24080, 21269177052158832427062,
    134611160797696720125988, 80907573825956345043802, 461393852951452191012, 309506679898,
    0xc48a2c48a40502c9c48a2891480985930fc24080, 2675209312176968246,
    608967805549450105416, 588679256922, 22837638796366883416847446720548, 309506974810,
    748421094043075672758644644822270080, 1346837568495684686390, 309506380360,
    194245522346227991068762, 0x32064081614040640c8102c280800dc24080, 309506677594,
    0x90324081c140c2448a2891480985930fc24080, 309506380342, 2675209314324451912,
    1812835155101148519258, 0x948102c240e40c8102c2808605204024, 1138511160410,
    80917373678536666431506, 21269177052158832427044, 21269177052158832427080,
    730780235336784730, 0x1240c8102c240e40c8102c2808605204024, 4908229722]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
-- Check every residue certificate by kernel reduction.
private lemma posE6 (k : ℕ) (hk : 0 < k) : Good (ratio (k * 12) [2, 5, 6, 8, 9, 12]) :=
  periodic 30 12 k (by decide) hk _ codesE6 (by decide +kernel)

private def codesE7 : Array ℕ :=
  #[628151950700, 5445065107255138805885804, 75355273102700, 59397982267811893847525740,
    628185503084, 2722454662676330550919430, 39616849710188, 110535354752364, 180904128484204,
    39625373091180, 180904064552044, 75350945145964, 10280611441881311912927572,
    332491798408409165164, 216088465968236, 216092731614316, 74801221862764,
    0x149189103024084c4880c4880050848882164c06c, 75355272580204, 39616816683848,
    75355306175852, 39616817241452, 194273191362855665697388, 75355206321516, 145170004282476,
    41559236680439858028, 74801221804824, 145719727107436, 628185505132,
    30384057746232604232784748, 75350948316524, 39616816687980, 145719756395884,
    0x52064081622048520640816220490701404012, 619629129068, 74101693804,
    161862262033628647172972, 15192029526912924377417068, 180904031259756, 216088433239148,
    74801222583064, 2722749811848147567118700, 75355272584556, 29699646646624605366658156,
    628185236844, 161871485405352001831788, 619662677356, 2722454662676337026667080,
    75351011732844, 59399162860699242446457196, 110539645191020, 74202350956,
    20561369442433718072388204, 5711857996469947125907605948780, 39616816157464, 74101960044,
    109985594219884, 0x624692206909145891a4881a42452074164c06c, 69805933932,
    216088432941932, 628151948652, 10281201738817561901926742, 145724050320748, 75350944914796,
    216088500575084, 312977989485178153633132, 74801159965804, 30385238336727425793139820,
    74801222585112, 39616816983404, 75350915030380, 110535354983532, 145724051359084,
    44494895102139449092739806598793580, 69839754604, 39616782861128, 59058413178301277047916,
    15192029526912924376898924, 110539644670828, 74168796524, 74801259580524,
    41559235576599980908, 2722454662676337026930948, 145719689358700, 145170000579692,
    30384057746232604233302892, 623957378412, 59397982267811893847528044, 110535384304748,
    2722454662676330550659382, 623856987500, 628253138284, 464093716938076214831724,
    332491797862981600620, 180904031521900, 216092693865580, 10281201738817566196898072,
    10890110459469272744734060, 69839756652, 216088470987884, 109985631700332,
    96837345040708682427244, 75355272582508, 96837345040983560327752, 39625474026860,
    39625372573036, 180908422409068, 110539616159084, 74801259842668, 41559236680406571884,
    39616816415512, 39616816686188, 180904128486764, 15944871434292890244743908901273708,
    110535349765484, 216088399119212, 74801222129004,
    0x90202408004824084902024080048848a41102c980, 619595574636, 216088432944236,
    180908423447404, 39621078648172, 24863353073481631983207020, 232042899853775938561132,
    250723083031320, 39621077609836, 619662679404, 464093716937801336431724, 628151682412,
    161871485405351968545644, 69806200172, 74801188774728, 161853038662107188473196,
    332491797862948314476, 110539644672876, 180904027030892, 10281865821885694717463660,
    1019557949271517956063733934997612, 39616816155416, 628253404524]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
-- Check every residue certificate by kernel reduction.
private lemma posE7 (k : ℕ) (hk : 0 < k) : Good (ratio (k * 18) [2, 6, 8, 10, 12, 14, 18]) :=
  periodic 140 18 k (by decide) hk _ codesE7 (by decide +kernel)

private def codesE8 : Array ℕ :=
  #[2924628785505071840959006022609996,
    0x6488489124098c91c9140901a21239228324500265245b08c120407e,
    0x481012040024120504b2040c19232040024164c00b8160d116, 2205469258509463612299711102,
    0x22041492290153123248a29245202a164c43120200128, 5071511355266686,
    0x189149891480a0d85942040d29232040024361456220242268, 10359858659140339496302206,
    0x881900a2206409004848096902402648a2c91480985930fc2408e21404002,
    0x192300462064094048240c8104981932220167e, 3012017908150116858883492786248232,
    5070952536127102, 0x2903481034480d1032040b3102190581000ac4c,
    1944712005832475420684262270,
    0x2408090200120903204012064650cb2040c19232040024164c00b81604832,
    7559476886963300883574142, 657959206788030877063812172, 2723773608298076103906942,
    0x189149288103024885416065102060491c818810302888623204740a0241968,
    9645466305607294, 0x22064028891881040985952d9228b2452026164c008c1404002,
    0x1923004620434922892038224640849245102a6245b08e120407e,
    2923530686712832142159803316738600, 27659324324492926, 5519718730061549205454066315996236,
    0x2c91030848b0b2440c2122d02e0b020327e,
    (0x188190205848101881902058481041c0501903881034281e20640 * 2 ^ 200 +
      0x8161204311a072c81030648c8100090593154c409d21604832),
    5070952535534974, 0x220416245202832472072040c0a06003813220014c,
    4078666465114396387552179870635646, 696949425653852624053406568,
    2651522745688058694675510910,
    (0x440829245202a624649145248a40542c988624 * 2 ^ 200 +
      0x649145248a40542c9e48a2c91480985930fc2409361404002),
    1019666621114118907819523219494526,
    0x1204048100091891942040d09232040024164c56220241a28, 27659319492654718,
    0x881900a22064090048480c8121204802472043d12020014c,
    0x648a0c9144098501c9100d01a31420327e,
    0x120404810009048145290205849190200121a072c81030648c8100090593154c409841604832,
    43830629476260525976958, 0x881c4081a520640e2040d0a06188901000944c, 5070961666561662,
    5846427818619740587802601796182632, 1325760856920743381400071550,
    0x22040481200909032d9228b2452026164c008c140c116,
    0x1923004620790288140903204a7205102832043f09020167e,
    0x902024080048c48cb2040c09232040024164c550a0241128, 9485050885758,
    5520777217190337294453267723496524, 0x2491c91030848b092472440c2122d03a0b020327e,
    0x4a40816120404a408161204106014064080c81881030288862340580c61604832,
    348474196822571689169202558, 5519401817411446175358936460334156, 348549755010555466699052670,
    0x1440c8102c640c81a2040e1a0619050320ca268, 9644920945423998,
    0x44082c9148098481c9100d81a19439228b2452026164c008c2644002,
    0x3246008c40e204a028420640e2040d2902983809020167e, 348511975754433302580759336,
    5070952535832190, 0x39228392288141203c9149204102462043f0c0200168,
    1944712005832475420751364990,
    (0x12c81030648c810009059301284081a124640800482c992174a40ca102068491 * 2 ^ 200 +
      0x90200120b26425081034248c8100090593242e850134c24090),
    348474196822571689168907646, 5520777212316855228247222456980556, 42558950266645221611134,
    6024035825897114419670037832704616, 10115735608571234530942,
    0x22071020694819038810342818622404b481c4081a140c2648a2c91480985930fc2409201404002,
    1019666621114118907819523186464382, 0x640e40818140c048101204002472443d0b0a41944,
    5070952535829886, 657996985575778405631503436,
    0x192283245002612479021324510264244400b020327e,
    (0x120404810009189190202408004884887a140659020604 * 2 ^ 200 +
      0x9190200120b272c81030648c8100090593154c409861604832),
    5070948206226814, 11041554424709119322979899837289548, 8841185181918071042180719742,
    0x481212048024320640a4948102c240852340c540b0a41944, 1325589689582483744004421246,
    0x44082948102c2488522404b4a4081612442648a2c91480985930fc2409101404002,
    0xc9180209024a40c8051102983009020167e, 0x481c4081a140f1032040b09021885032089a28,
    80416435779198]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
-- Check every residue certificate by kernel reduction.
private lemma posE8 (k : ℕ) (hk : 0 < k) : Good (ratio (k * 30) [2, 8, 12, 14, 18, 20, 24, 30]) :=
  periodic 84 30 k (by decide) hk _ codesE8 (by decide +kernel)

private lemma dihedral (m k : ℕ) (hm : 3 ≤ m) (hk : 0 < k) : Good (ratio (k * m) [2, m]) := by
  let a := k * m + 2
  let b := k * m + m
  change Good ((U a * (U b * 1)) / (U (0 + 2) * (U (0 + m) * 1)))
  simp only [mul_one, zero_add]
  have hmb : m ∣ b := ⟨k + 1, by dsimp [b]; ring⟩
  by_cases ha : 2 ∣ a
  · rw [mul_div_mul_comm]
    exact (good_ratio (by decide) ha).mul (good_ratio (by omega) hmb)
  · have he : 2 ∣ b := by
      dsimp [a] at ha; dsimp [b]; rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso; apply ha; exact ⟨t * m + 1, by rw [ht]; ring⟩
      · exact ⟨(t + 1) * m, by rw [ht]; ring⟩
    let w := a - m
    have hw : m + w = a := by dsimp [w, a]; have := Nat.le_mul_of_pos_left m hk; omega
    have hw2 : 2 ∣ w := by dsimp [w, a, b] at *; omega
    have h₁ : Good (U m * U b / (U 2 * U m)) := by
      rw [mul_comm (U 2), mul_div_mul_comm, div_self (u_ne (by omega : 0 < m)), one_mul]
      exact good_ratio (by decide) he
    have h₂ : Good (U w * U b / (U 2 * U m)) := by
      rw [mul_div_mul_comm]; exact (good_ratio (by decide) hw2).mul (good_ratio (by omega) hmb)
    rw [← hw, u_add]
    convert h₁.add ((good_q.pow m).mul h₂) using 1; ring

/--
**Positivity of q-Fuss-Catalan numbers of Coxeter groups.** Let $T$ be one of the types $A_n$
($n \ge 1$), $B_n$ ($n \ge 2$), $D_n$ ($n \ge 4$), $E_6$, $E_7$, $E_8$, $F_4$, $H_3$, $H_4$ or
$I_2(m)$ ($m \ge 3$) of irreducible finite Coxeter groups, with degrees $d_1, \dots, d_r$ and
Coxeter number $h$ (the largest degree), and let $k \ge 1$ be an integer. With the $q$-integers
$[a]_q = 1 + q + \dots + q^{a-1}$, there is a polynomial $P(q)$ with nonnegative integer
coefficients such that $P(q) \prod_i [d_i]_q = \prod_i [kh + d_i]_q$; that is, the quotient
$\prod_i [kh + d_i]_q / [d_i]_q$ is a polynomial in $q$ with nonnegative integer coefficients.

Gordon and Griffeth proved this for every irreducible finite Coxeter group (a well-generated real
reflection group, for which their Hecke algebra hypothesis holds).

Source: AIM workshop Braid groups, clusters and free probability (January 2005), outline by D.
Armstrong, Problem 2.1 (C. Athanasiadis), https://aimath.org/WWN/braidgroups/braidgroups.pdf;
resolution: I. Gordon and S. Griffeth, Catalan numbers for complex reflection groups, Amer. J. Math.
134 (2012), no. 6, 1491-1502, arXiv:0912.1578, Theorem in §1.6: the q-Fuss-Catalan number
C_W^{(m)}(q) lies in ℕ[q] for every irreducible complex reflection group W under Hypothesis 2.4
(freeness of the Hecke algebra, which the paper notes is known for all real W); §1.9: for
well-generated W, in particular every irreducible finite Coxeter group, C_W^{(m)}(q) = ∏ [mh +
d_i]_q / [d_i]_q, https://doi.org/10.1353/ajm.2012.0047.
-/
public theorem coxeterFussCatalanPositive_holds : coxeterFussCatalanPositive := by
  intro T hT k hk
  cases T with
  | A n =>
    change 1 ≤ n at hT
    have hd : (CoxeterType.A n).degrees = span 1 1 n := by
      simp [CoxeterType.degrees, span, Nat.add_comm, Nat.add_left_comm]
    have hh : (CoxeterType.A n).coxeterNumber = n + 1 := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simpa [CoxeterType.coxeterNumber, hd, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
        span_max 1 1 c
    rw [hd, hh]; exact finish _ _ (span_pos (by decide) _ _) (typeA n k)
  | B n =>
    change 2 ≤ n at hT
    have hd : (CoxeterType.B n).degrees = span 2 0 n := by simp [CoxeterType.degrees, span]
    have hh : (CoxeterType.B n).coxeterNumber = 2 * n := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simpa [CoxeterType.coxeterNumber, hd] using span_max 2 0 c
    rw [hd, hh, show k * (2 * n) = 2 * (k * n) by ring]
    apply finish _ _ (span_pos (by decide) _ _)
    rw [span_gauss _ _ _ (by decide)]; exact g_good ..
  | D n =>
    change 4 ≤ n at hT
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hd : (CoxeterType.D (c + 1)).degrees = (c + 1) :: span 2 0 c := by
      simp [CoxeterType.degrees, span]
    have hh : (CoxeterType.D (c + 1)).coxeterNumber = 2 * c := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
      simp only [CoxeterType.coxeterNumber, hd, List.foldr_cons, span_max, zero_add]
      omega
    rw [hd, hh, show k * (2 * c) = 2 * (k * c) by ring]
    apply finish _ _ _ (typeD c (k * c) (Nat.mul_pos hk (by omega)))
    intro d h; rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact span_pos (by decide) _ _ _ h
  | I2 m =>
    change 3 ≤ m at hT
    have hh : (CoxeterType.I2 m).coxeterNumber = m := by
      simp [CoxeterType.coxeterNumber, CoxeterType.degrees, max_eq_right (by omega : 2 ≤ m)]
    rw [hh]; apply finish _ _ _ (dihedral m k hT hk)
    intro d h; simp at h; omega
  | H3 => exact finish _ _ (by decide) (posH3 k hk)
  | H4 => exact finish _ _ (by decide) (posH4 k hk)
  | F4 => exact finish _ _ (by decide) (posF4 k hk)
  | E6 => exact finish _ _ (by decide) (posE6 k hk)
  | E7 => exact finish _ _ (by decide) (posE7 k hk)
  | E8 => exact finish _ _ (by decide) (posE8 k hk)

end MathlibExt.Combinatorics.CoxeterFussCatalanPositivityAIMProbabilityProblem148Wanted
