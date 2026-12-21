/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SuperFibocatalan
import MathlibExt.NumberTheory.LucasPolynomialRealAtoms
import MathlibExt.NumberTheory.LucasPolynomialDivisorCounts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors

/-!
# Quotients of products of Lucas polynomials

## References

* K. Killpatrick, [*Super FiboCatalan Numbers and Their Lucas Analogues*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Killpatrick/killp6.pdf), J. Integer Sequences 28 (2025), Article 25.5.8,
  Theorem 1, p. 4 (quoted from Sagan and Tirrell).
* B. E. Sagan and J. Tirrell, [*Lucas atoms*](https://doi.org/10.1016/j.aim.2020.107387),
  Adv. Math. 374 (2020), 107387, Theorem 1.1, p. 3 and proof in §2.
-/

namespace MathlibExt.NumberTheory.SuperFibocatalanWanted

open MvPolynomial Finset

private abbrev P (R : Type) [CommSemiring R] := MvPolynomial (Fin 2) R
private noncomputable abbrev φ := map (σ := Fin 2) (Int.castRingHom ℝ)
private noncomputable abbrev φ₁ := map (σ := Fin 1) (Int.castRingHom ℝ)
private noncomputable abbrev F (n : ℕ) := finSuccEquiv ℤ 1 (lucasPoly n)

private lemma F_monic (n : ℕ) : (F (n+1)).Monic ∧ (F (n+1)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [F, lucasPoly]
  | one => simp [F, lucasPoly, finSuccEquiv_X_zero]
  | more n ih₀ ih₁ =>
    have he : F (n+2+1) = Polynomial.X * F (n+2) + Polynomial.C (X 0) * F (n+1) := by
      simp only [F, lucasPoly, map_add, map_mul, finSuccEquiv_X_zero,
        show (1 : Fin 2) = (0 : Fin 1).succ by rfl, finSuccEquiv_X_succ]
    have hlt : (Polynomial.C (X 0) * F (n+1)).natDegree < (Polynomial.X * F (n+2)).natDegree := by
      rw [
        Polynomial.natDegree_X_mul ih₁.1.ne_zero, ih₁.2]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
    rw [he]
    exact ⟨(Polynomial.monic_X.mul ih₁.1).add_of_left (Polynomial.degree_lt_degree hlt), by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_X_mul ih₁.1.ne_zero, ih₁.2]⟩

private lemma prod_monic (ns : List ℕ) (hn : ∀ n ∈ ns, 1 ≤ n) :
    (finSuccEquiv ℤ 1 (ns.map lucasPoly).prod).Monic := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h := hn n (by simp)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [List.map_cons, List.prod_cons, map_mul]
    exact (F_monic n).1.mul (ih (fun j hj ↦ hn j (by simp [hj])))

private lemma finSucc_map (a : P ℤ) :
    finSuccEquiv ℝ 1 (φ a) = (finSuccEquiv ℤ 1 a).map φ₁ := by
  ext i m
  rw [finSuccEquiv_coeff_coeff, coeff_map, Polynomial.coeff_map, coeff_map,
    finSuccEquiv_coeff_coeff]

private lemma dvd_of_map (ns ks : List ℕ) (hk : ∀ k ∈ ks, 1 ≤ k)
    (h : φ (ks.map lucasPoly).prod ∣ φ (ns.map lucasPoly).prod) :
    (ks.map lucasPoly).prod ∣ (ns.map lucasPoly).prod := by
  let e := finSuccEquiv ℤ 1
  obtain ⟨q, hq⟩ := h
  have hm : (e (ks.map lucasPoly).prod).map φ₁ ∣ (e (ns.map lucasPoly).prod).map φ₁ := by
    refine ⟨finSuccEquiv ℝ 1 q, ?_⟩
    rw [← finSucc_map, ← finSucc_map, hq, map_mul]
  obtain ⟨r, hr⟩ := (Polynomial.map_dvd_map φ₁
    (MvPolynomial.map_injective _ (Int.cast_injective (α := ℝ))) (prod_monic ks hk)).mp hm
  exact ⟨e.symm r, e.injective (by rwa [map_mul, e.apply_symm_apply])⟩

private lemma coeff_nonneg_mul {a b : P ℝ} (ha : ∀ σ, 0 ≤ a.coeff σ) (hb : ∀ σ, 0 ≤ b.coeff σ) :
    ∀ σ, 0 ≤ (a*b).coeff σ := by
  intro σ
  rw [coeff_mul]
  exact sum_nonneg fun i _ ↦ mul_nonneg (ha _) (hb _)

private lemma coeff_nonneg_prod_pow {A : ℕ → P ℝ} (hA : ∀ n, 2 ≤ n → ∀ σ, 0 ≤ (A n).coeff σ)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) (e : ℕ → ℕ) : ∀ σ, 0 ≤ (∏ i ∈ s, (A i)^(e i)).coeff σ := by
  classical
  have h1 (σ) : 0 ≤ (1 : P ℝ).coeff σ := by rw [coeff_one]; split <;> positivity
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [prod_insert ha]
    apply coeff_nonneg_mul _ (ih (fun j hj ↦ hs j (mem_insert_of_mem hj)))
    induction e a with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact coeff_nonneg_mul ih (hA _ (hs _ (mem_insert_self ..)))

private lemma expand_prod (A : ℕ → P ℝ) (hA : ∀ n, 0 < n →
    φ (lucasPoly n) = ∏ d ∈ n.divisors.filter (2 ≤ ·), A d) (ns : List ℕ) (B : ℕ)
    (hn : ∀ n ∈ ns, 0 < n ∧ n ≤ B) :
    φ (ns.map lucasPoly).prod = ∏ d ∈ Icc 2 B, A d ^ ns.countP (fun n ↦ d ∣ n) := by
  classical
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h := hn n (by simp)
    simp only [List.map_cons, List.prod_cons, map_mul, hA _ h.1,
      ih (fun j hj ↦ hn j (List.mem_cons_of_mem _ hj)), List.countP_cons]
    have hsingle : ∏ d ∈ n.divisors.filter (2 ≤ ·), A d =
        ∏ d ∈ Icc 2 B, (if d ∣ n then A d else 1) := by
      rw [← prod_filter]
      congr 1
      ext d
      simp only [mem_filter, Nat.mem_divisors, h.1.ne', ne_eq, not_false_eq_true, and_true, mem_Icc]
      exact ⟨fun ⟨hd, h₂⟩ ↦ ⟨⟨h₂, (Nat.le_of_dvd h.1 hd).trans h.2⟩, hd⟩,
        fun ⟨⟨h₂, _⟩, hd⟩ ↦ ⟨hd, h₂⟩⟩
    rw [hsingle, ← prod_mul_distrib]
    exact prod_congr rfl fun d _ ↦ by by_cases h : d ∣ n <;> simp [h, pow_succ, mul_comm]

private lemma sufficiency (A : ℕ → P ℝ) (hpos : ∀ n, 2 ≤ n → ∀ σ, 0 ≤ (A n).coeff σ)
    (hA : ∀ n, 0 < n → φ (lucasPoly n) = ∏ d ∈ n.divisors.filter (2 ≤ ·), A d)
    (ns ks : List ℕ) (hn : ∀ n ∈ ns, 1 ≤ n) (hk : ∀ k ∈ ks, 1 ≤ k)
    (h : ∀ d, 2 ≤ d → ks.countP (fun k ↦ d ∣ k) ≤ ns.countP (fun n ↦ d ∣ n)) :
    ∃ q : P ℤ, q * (ks.map lucasPoly).prod = (ns.map lucasPoly).prod ∧ ∀ σ, 0 ≤ q.coeff σ := by
  classical
  let B := ns.sum + ks.sum
  let e (d : ℕ) := ns.countP (fun n ↦ d ∣ n) - ks.countP (fun k ↦ d ∣ k)
  let Q := ∏ d ∈ Icc 2 B, A d ^ e d
  have hposQ := coeff_nonneg_prod_pow hpos (Icc 2 B) (fun _ h ↦ (mem_Icc.mp h).1) e
  have he : Q * φ (ks.map lucasPoly).prod = φ (ns.map lucasPoly).prod := by
    have le_sum {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) a h
    rw [expand_prod A hA ks B (fun k h ↦ ⟨hk k h, (le_sum h).trans (Nat.le_add_left ..)⟩),
      expand_prod A hA ns B (fun n h ↦ ⟨hn n h, (le_sum h).trans (Nat.le_add_right ..)⟩)]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun d hd ↦ by rw [← pow_add, Nat.sub_add_cancel (h d (mem_Icc.mp hd).1)]
  obtain ⟨q, hq⟩ := dvd_of_map ns ks hk ⟨Q, by rw [← he, mul_comm]⟩
  refine ⟨q, (mul_comm ..).trans hq.symm, ?_⟩
  have hnz : φ (ks.map lucasPoly).prod ≠ 0 := by
    apply (map_ne_zero_iff _ (MvPolynomial.map_injective _ (Int.cast_injective (α := ℝ)))).mpr
    exact fun hz ↦ (prod_monic ks hk).ne_zero (by rw [hz, map_zero])
  have hQ : φ q = Q := by
    apply mul_right_cancel₀ hnz
    rw [he, ← map_mul, mul_comm, ← hq]
  intro σ
  have hh := hposQ σ
  change 0 ≤ Q.coeff σ at hh
  rw [← hQ, coeff_map] at hh
  change (0 : ℝ) ≤ (q.coeff σ : ℝ) at hh
  exact_mod_cast hh

/-- **Theorem 1** (Sagan and Tirrell, Theorem 1.1, quoted): for
`f = ∏ {n_i}` and `g = ∏ {k_j}` with positive indices, whose
decompositions into the Lucas atoms `P_d` (`{n} = ∏_{d ∣ n} P_d`)
have exponents `a_d = #{i : d ∣ n_i}` and `b_d = #{j : d ∣ k_j}`,
`f/g` is a polynomial iff `a_d ≥ b_d` for all `d ≥ 2`; in that
case `f/g` has non-negative integer coefficients. The criterion
involves only the exponents, so the atoms do not appear.

Source: Kendra Killpatrick, *Super FiboCatalan Numbers and Their
Lucas Analogues*, Journal of Integer Sequences 28 (2025), Article
25.5.8, Theorem 1. -/
public theorem lucasPoly_prod_quotient_iff
    (ns ks : List ℕ) (hns : ∀ n ∈ ns, 1 ≤ n) (hks : ∀ k ∈ ks, 1 ≤ k) :
    ((∃ q : MvPolynomial (Fin 2) ℤ,
        q * (ks.map lucasPoly).prod = (ns.map lucasPoly).prod) ↔
      ∀ d, 2 ≤ d → ks.countP (fun k => d ∣ k) ≤ ns.countP (fun n => d ∣ n)) ∧
    ∀ q : MvPolynomial (Fin 2) ℤ,
      q * (ks.map lucasPoly).prod = (ns.map lucasPoly).prod →
        ∀ σ : Fin 2 →₀ ℕ, 0 ≤ q.coeff σ := by
  obtain ⟨A, hp, hA⟩ := MetaMathlibExt.exists_lucasRealAtoms
  have hs := sufficiency A hp hA ns ks hns hks
  have hn := countP_dvd_le_of_lucasPoly_prod_quotient ns ks hns hks
  refine ⟨⟨hn, fun h ↦ ?_⟩, fun q hq ↦ ?_⟩
  · obtain ⟨q, he, _⟩ := hs h
    exact ⟨q, he⟩
  · obtain ⟨r, hr, hpos⟩ := hs (hn ⟨q, hq⟩)
    have hz : (ks.map lucasPoly).prod ≠ 0 := fun hz ↦
      (prod_monic ks hks).ne_zero (by rw [hz, map_zero])
    rwa [mul_right_cancel₀ hz (hr.trans hq.symm)] at hpos

private def inds (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => k*(n+1) :: inds k n

private lemma pos_inds {k n : ℕ} (hk : 0 < k) : ∀ i ∈ inds k n, 1 ≤ i := by
  induction n with
  | zero => simp [inds]
  | succ n ih =>
    simp only [inds, List.forall_mem_cons]
    exact ⟨Nat.mul_pos hk (Nat.succ_pos n), ih⟩

private lemma prod_inds (k n : ℕ) : ((inds k n).map lucasPoly).prod =
    ∏ i ∈ Icc 1 n, lucasPoly (k*i) := by
  induction n with
  | zero => simp [inds]
  | succ n ih =>
    rw [inds, List.map_cons, List.prod_cons, ih, prod_Icc_succ_top (by omega), mul_comm]

private lemma count_inds (k n d : ℕ) (hd : 0 < d) :
    (inds k n).countP (fun i ↦ d ∣ i) = n / (d / d.gcd k) := by
  let g := d.gcd k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have he (i : ℕ) : d ∣ k*i ↔ d/g ∣ i := by
    have hh := (Nat.coprime_div_gcd_div_gcd hg).dvd_mul_left (n := i)
    apply Iff.trans _ hh
    symm
    rw [← Nat.mul_dvd_mul_iff_left hg, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  induction n with
  | zero => simp [inds]
  | succ n ih =>
    by_cases h : d/g ∣ n+1
    · simp [inds, he, h, Nat.succ_div_of_dvd h, ih, g] at *
    · simp [inds, he, h, Nat.succ_div_of_not_dvd h, ih, g] at *

/-- **A sufficient floor criterion for Lucas factorial quotients.** For $k>0$, put
$F(n)=\prod_{i=1}^n\{ki\}$, where $\{j\}$ is the Lucas polynomial. Let $a,b,c,u,v$ be
natural numbers. If, for every positive integer $d$, the sum of the floors of $a/d,b/d,c/d$
is at most the sum of the floors of $u/d,v/d$, then $F(u)F(v)/(F(a)F(b)F(c))$ is an
integer polynomial with nonnegative coefficients. Derived from Killpatrick, Theorem 1,
by counting multiples in the defining products. -/
public theorem exists_lucasFactorialQuotient_of_floor
    (k a b c u v : ℕ) (hk : 0 < k)
    (h : ∀ d, 0 < d → a / d + b / d + c / d ≤ u / d + v / d) :
    let F := fun n ↦ ∏ i ∈ Icc 1 n, lucasPoly (k*i)
    ∃ p : MvPolynomial (Fin 2) ℤ, (∀ σ, 0 ≤ p.coeff σ) ∧ p*(F a*F b*F c) = F u*F v := by
  dsimp only
  have criterion (ns ks : List ℕ) (hn : ∀ n ∈ ns, 1 ≤ n) (hk : ∀ k ∈ ks, 1 ≤ k)
      (h : ∀ d, 2 ≤ d → ks.countP (fun k ↦ d ∣ k) ≤ ns.countP (fun n ↦ d ∣ n)) :
      ∃ p : MvPolynomial (Fin 2) ℤ, (∀ σ, 0 ≤ p.coeff σ) ∧
        p * (ks.map lucasPoly).prod = (ns.map lucasPoly).prod := by
    have hc := lucasPoly_prod_quotient_iff ns ks hn hk
    obtain ⟨q, hq⟩ := hc.1.mpr h
    exact (show ∃ p : MvPolynomial (Fin 2) ℤ, (∀ σ, 0 ≤ p.coeff σ) ∧
      p * (ks.map lucasPoly).prod = (ns.map lucasPoly).prod from ⟨q, hc.2 q hq, hq⟩)
  have hp (n : ℕ) := pos_inds (n := n) hk
  obtain ⟨p, h₁, h₂⟩ := criterion (inds k u ++ inds k v) ((inds k a ++ inds k b) ++ inds k c)
    (by simpa only [List.forall_mem_append] using And.intro (hp u) (hp v))
    (by simpa only [List.forall_mem_append] using And.intro (And.intro (hp a) (hp b)) (hp c)) (by
      intro d hd
      have hg := Nat.gcd_pos_of_pos_left k (by omega : 0 < d)
      have hh := h (d/d.gcd k) (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..)) hg)
      simpa only [List.countP_append, count_inds k _ d (by omega)] using hh)
  exact ⟨p, h₁, by simpa only [List.map_append, List.prod_append, prod_inds] using h₂⟩

/-- **The Lucas quotient $\{2n+1\} \{2\} \{2n\}!/(\{n+2\}! \, \{n\}!)$ has non-negative
coefficients.** Let $\{k\}$ be the Lucas polynomials in $s$ and $t$ ($\{0\} = 0$, $\{1\} = 1$,
$\{k+2\} = s\{k+1\} + t\{k\}$) and let $\{k\}! = \{1\}\{2\} \cdots \{k\}$ be the Lucas
factorial. For every natural number $n \ge 1$,
$$\{n+2\} \, \{2n+1\} \, \{2n\}! \, \{n\}! \, \{n+1\}! = \{n+2\}! \, \{n\}! \, \{2n+1\}!,$$
and there is a polynomial $p \in \mathbb{Z}[s, t]$ with non-negative coefficients such that
$p \, \{n+2\}! \, \{n\}! = \{2n+1\} \, \{2\} \, \{2n\}!$. That is, the quotient
$\{2n+1\} \{2\} \{2n\}!/(\{n+2\}! \, \{n\}!)$, which by the first identity equals
$\{2\} \, \frac{1}{\{n+2\}} \, \{2n+1\}!/(\{n\}! \, \{n+1\}!)$, is a polynomial in $s$ and $t$
with non-negative integer coefficients.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Corollary 12. -/
public theorem exists_nonneg_poly_lucasQuotient (n : ℕ)
    (hn : 1 ≤ n) :
    lucasPoly (n + 2) *
          (lucasPoly (2 * n + 1) * lucasFactorial (2 * n)) *
        (lucasFactorial n * lucasFactorial (n + 1)) =
      (lucasFactorial (n + 2) * lucasFactorial n) *
        lucasFactorial (2 * n + 1) ∧
    ∃ p : MvPolynomial (Fin 2) ℤ,
      (∀ σ : Fin 2 →₀ ℕ, 0 ≤ p.coeff σ) ∧
      p * (lucasFactorial (n + 2) * lucasFactorial n) =
        lucasPoly (2 * n + 1) * lucasPoly 2 *
          lucasFactorial (2 * n) := by
  have succ (k : ℕ) : lucasFactorial (k + 1) = lucasFactorial k * lucasPoly (k + 1) :=
    prod_Icc_succ_top (show 1 ≤ k + 1 by omega) lucasPoly
  constructor
  · rw [succ (n + 1), succ (2 * n)]
    ac_rfl
  -- Unless d divides n, replacing n by n - 1 leaves its floor unchanged.
  have floors (d : ℕ) : (n + 2) / d + n / d + 0 / d ≤ (2 * n + 1) / d + 2 / d := by
    rw [Nat.zero_div, add_zero]
    by_cases h : d ∣ n
    · rw [Nat.add_div_of_dvd_right h, add_right_comm]
      apply Nat.add_le_add_right
      exact Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (by omega))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.succ_div_of_not_dvd h]
      apply le_add_right
      rw [show 2 * (m + 1) + 1 = (m + 1 + 2) + m by omega]
      exact Nat.div_add_div_le_add_div
  obtain ⟨p, hp, he⟩ := exists_lucasFactorialQuotient_of_floor 1 (n + 2) n 0 (2 * n + 1) 2
    Nat.one_pos (fun d _ ↦ floors d)
  refine ⟨p, hp, ?_⟩
  simp only [one_mul] at he
  change p * (lucasFactorial (n + 2) * lucasFactorial n * lucasFactorial 0) =
    lucasFactorial (2 * n + 1) * lucasFactorial 2 at he
  rw [show lucasFactorial 0 = 1 by simp [lucasFactorial], mul_one, succ (2 * n), succ 1,
    show lucasFactorial 1 = 1 by simp [lucasFactorial, lucasPoly], one_mul] at he
  rw [he]
  ac_rfl

/-- **Lucas super FiboCatalan numbers have non-negative coefficients.** Let $\{k\}$ be the
Lucas polynomials in $s$ and $t$ ($\{0\} = 0$, $\{1\} = 1$, $\{k+2\} = s\{k+1\} + t\{k\}$) and
let $\{k\}! = \{1\}\{2\} \cdots \{k\}$ be the Lucas factorial. For all natural numbers $m$
and $n$ there is a polynomial $p \in \mathbb{Z}[s, t]$ with non-negative coefficients such
that $p \, \{m\}! \, \{n\}! \, \{m+n\}! = \{2m\}! \, \{2n\}!$; that is, the Lucas analogue
$S\{m, n\} = \{2m\}! \, \{2n\}!/(\{m\}! \, \{n\}! \, \{m+n\}!)$ of the super FiboCatalan number
is a polynomial in $s$ and $t$ with non-negative integer coefficients.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Theorem 3. -/
public theorem exists_nonneg_poly_superLucasCatalan (m n : ℕ) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      (∀ σ : Fin 2 →₀ ℕ, 0 ≤ p.coeff σ) ∧
      p * (lucasFactorial m * lucasFactorial n *
          lucasFactorial (m + n)) =
        lucasFactorial (2 * m) * lucasFactorial (2 * n) := by
  simpa only [lucasFactorial, one_mul] using
    exists_lucasFactorialQuotient_of_floor 1 m n (m + n) (2 * m) (2 * n) Nat.one_pos
      (superFibonacciCatalan_floor_le m n)

end MathlibExt.NumberTheory.SuperFibocatalanWanted
