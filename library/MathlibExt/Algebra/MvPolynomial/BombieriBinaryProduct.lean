/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bombieri's product inequality for binary forms -/

public noncomputable section
namespace MvPolynomial
open Finset ComplexConjugate
namespace BinaryBombieri
private abbrev E := Fin 2 →₀ ℕ
private abbrev P := MvPolynomial (Fin 2) ℂ
private abbrev fac (a : E) := (a 0).factorial * (a 1).factorial
private abbrev bin (a b : E) := (a 0).choose (b 0) * (a 1).choose (b 1)
private abbrev fall (a b : E) := (a 0).descFactorial (b 0) * (a 1).descFactorial (b 1)
private def ex (v : ℕ × ℕ) : E := Finsupp.single 0 v.1 + Finsupp.single 1 v.2
@[simp] private lemma ex_zero (v : ℕ × ℕ) : ex v 0 = v.1 := by simp [ex]
@[simp] private lemma ex_one (v : ℕ × ℕ) : ex v 1 = v.2 := by simp [ex]
private lemma ex_inj : Function.Injective ex := fun _ _ h ↦ Prod.ext
  (by simpa using congrArg (· 0) h) (by simpa using congrArg (· 1) h)
private def box (m : ℕ) := ((range (m + 1)) ×ˢ (range (m + 1))).image ex
private lemma in_box {a : E} {m : ℕ} (h0 : a 0 ≤ m) (h1 : a 1 ≤ m) : a ∈ box m := by
  refine mem_image.mpr ⟨(a 0, a 1), by simp [h0, h1], ?_⟩
  ext i; fin_cases i <;> simp

private lemma bin_zero {a b : E} (h : ¬ b ≤ a) : bin a b = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  fin_cases i
  · change ¬ b 0 ≤ a 0 at hi; simp [bin, Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
  · change ¬ b 1 ≤ a 1 at hi; simp [bin, Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
private lemma fall_zero {a b : E} (h : ¬ b ≤ a) : fall a b = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  fin_cases i
  · change ¬ b 0 ≤ a 0 at hi; rw [fall, Nat.descFactorial_of_lt (lt_of_not_ge hi), zero_mul]
  · change ¬ b 1 ≤ a 1 at hi; rw [fall, Nat.descFactorial_of_lt (lt_of_not_ge hi), mul_zero]
private lemma fac_add (a b : E) : fac (a + b) = fac b * fall (a + b) a := by
  have h (i : Fin 2) := Nat.factorial_mul_descFactorial (Nat.le_add_right (a i) (b i))
  simp only [Nat.add_sub_cancel_left] at h
  simp only [fac, fall, Finsupp.add_apply]; rw [← h 0, ← h 1]; ring

private def extend {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : E → V) : P →ₗ[ℂ] V :=
  (Finsupp.lift V ℂ E f).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
private lemma extend_mono {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : E → V) (a : E) (c : ℂ) :
    extend f (monomial a c) = c • f a := by
  change (monomial a c : P).coeff.sum (fun b x ↦ x • f b) = _; simp
private def ip (F G : P) : ℂ := extend (fun a ↦ (fac a : ℂ) * conj (G.coeff a)) F
private lemma ip_eq (F G : P) :
    ip F G = ∑ a ∈ F.support, F.coeff a * ((fac a : ℂ) * conj (G.coeff a)) := rfl
private lemma ip_mono (a : E) (x : ℂ) (G : P) :
    ip (monomial a x) G = x * ((fac a : ℂ) * conj (G.coeff a)) := extend_mono _ _ _
private lemma ip_swap (F G : P) : ip F G = conj (ip G F) := by
  classical
  have enlarge (U V : P) : ip U V = ∑ a ∈ U.support ∪ V.support,
      U.coeff a * ((fac a : ℂ) * conj (V.coeff a)) := by
    rw [ip_eq]; apply sum_subset subset_union_left; intro i _ hi; simp [notMem_support_iff.mp hi]
  rw [enlarge F G, enlarge G F, union_comm G.support, map_sum]
  apply sum_congr rfl; intro i _; simp; ring
private lemma ip_sum {ι : Type*} (S : Finset ι) (f : ι → P) (G : P) :
    ip (∑ i ∈ S, f i) G = ∑ i ∈ S, ip (f i) G := map_sum _ _ _
private lemma ip_smul (c : ℂ) (F G : P) : ip (c • F) G = c * ip F G := map_smul _ _ _
private lemma ip_sum_right {ι : Type*} (S : Finset ι) (f : ι → P) (G : P) :
    ip G (∑ i ∈ S, f i) = ∑ i ∈ S, ip G (f i) := by
  rw [ip_swap, ip_sum, map_sum]; exact sum_congr rfl fun i _ ↦ (ip_swap ..).symm
private lemma ip_smul_right (c : ℂ) (F G : P) : ip F (c • G) = conj c * ip F G := by
  rw [ip_swap, ip_smul, map_mul, ← ip_swap]
private abbrev sqN (G : P) := (ip G G).re
private lemma sqN_eq (G : P) : sqN G = ∑ a ∈ G.support, (fac a : ℝ) * ‖G.coeff a‖ ^ 2 := by
  simp only [sqN, ip_eq, Complex.re_sum]; apply sum_congr rfl; intro a _
  rw [mul_left_comm, Complex.mul_conj']; norm_cast
private lemma sqN_nonneg (F : P) : 0 ≤ sqN F := by
  rw [sqN_eq]; exact sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
private lemma sqN_smul (c : ℂ) (F : P) : sqN (c • F) = ‖c‖ ^ 2 * sqN F := by
  simp only [sqN, ip_smul, ip_smul_right, ← mul_assoc, Complex.conj_mul']
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

-- On monomials L_a is the ordinary mixed partial of order (a₀,a₁).
private def L (a : E) : P →ₗ[ℂ] P := extend (fun b ↦ monomial (b - a) (fall b a : ℂ))
private lemma L_mono (a b : E) (c : ℂ) : L a (monomial b c) = monomial (b - a) (c * fall b a) := by
  rw [L, extend_mono, smul_monomial, smul_eq_mul]
private lemma L_zero (F : P) : L 0 F = F := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | monomial a c => simp [L_mono, fall]
private abbrev up (a : E) (F : P) : P := monomial a 1 * F
private lemma adj (a : E) (F G : P) : ip (up a F) G = ip F (L a G) := by
  classical
  have coef (b : E) : (L a G).coeff b = (fall (a + b) a : ℂ) * G.coeff (a + b) := by
    induction G using MvPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq, mul_add]
    | monomial i c =>
      rw [L_mono, coeff_monomial, coeff_monomial]; by_cases le : a ≤ i
      · have iff : i - a = b ↔ i = a + b := by rw [tsub_eq_iff_eq_add_of_le le, add_comm b a]
        by_cases h : i = a + b
        · simp [h, mul_comm]
        · simp [iff, h]
      · have neq : i ≠ a + b := fun h ↦ le (h ▸ le_self_add)
        simp [fall_zero le, neq]
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [up, mul_add, ip, map_add] at hp hq ⊢; rw [hp, hq]
  | monomial b c =>
    rw [up, monomial_mul_monomial, one_mul, ip_mono, ip_mono, coef, fac_add,
      map_mul, map_natCast, Nat.cast_mul]; ring
private lemma adj_right (a : E) (F G : P) : ip F (up a G) = ip (L a F) G := by
  rw [ip_swap, adj, ← ip_swap]

-- Vandermonde's identity is the coefficient form of the one-variable Leibniz rule.
private lemma normal_nat (a b c m : ℕ) (ha : a ≤ m) :
    (b + c).descFactorial a = ∑ k ∈ range (m + 1),
      (k.factorial * a.choose k * b.choose k) * c.descFactorial (a - k) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  calc
    _ = ∑ k ∈ range (a + 1), (k.factorial * a.choose k * b.choose k) * c.descFactorial (a - k) := by
      apply sum_congr rfl; intro k hk
      have le : k ≤ a := by simpa using hk
      rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.choose_mul_factorial_mul_factorial le]
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega)); intro k _ hk
      simp [Nat.choose_eq_zero_of_lt (by simpa using hk : a < k)]

private lemma normal_scalar (a b c : E) (m : ℕ) (h0 : a 0 ≤ m) (h1 : a 1 ≤ m) :
    fall (b + c) a = ∑ k ∈ box m, (fac k * bin a k * bin b k) * fall c (a - k) := by
  classical
  rw [box, sum_image (fun _ _ _ _ h ↦ ex_inj h), sum_product]
  simp only [fall, fac, bin, ex_zero, ex_one, Finsupp.tsub_apply, Finsupp.add_apply]
  rw [normal_nat _ _ _ m h0, normal_nat _ _ _ m h1, sum_mul]
  apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _; ring

private lemma normal (a b : E) (m : ℕ) (h0 : a 0 ≤ m) (h1 : a 1 ≤ m) (G : P) :
    L a (up b G) = ∑ k ∈ box m,
      ((fac k * bin a k * bin b k : ℕ) : ℂ) • up (b - k) (L (a - k) G) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [up, mul_add, map_add, smul_add, sum_add_distrib] at hp hq ⊢; rw [hp, hq]
  | monomial c t =>
    simp only [up, monomial_mul_monomial, one_mul, L_mono, smul_monomial, smul_eq_mul]
    rw [normal_scalar a b c m h0 h1, Nat.cast_sum, mul_sum, map_sum]
    apply sum_congr rfl; intro k _; rw [Nat.cast_mul]
    by_cases hka : k ≤ a <;> by_cases hkb : k ≤ b <;> by_cases h : a - k ≤ c
    all_goals try {simp [bin_zero hka]}
    all_goals try {simp [bin_zero hkb]}
    all_goals try {simp [fall_zero h]}
    have eq : b + c - a = (b - k) + (c - (a - k)) := by
      ext i; have := hka i; have := hkb i; have := h i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at *; omega
    rw [eq]; congr 1; ring

private lemma degree_pair {F : P} {m : ℕ} (hf : F.IsHomogeneous m) {a : E} (ha : a ∈ F.support) :
    a 0 + a 1 = m := by
  have hd : a.degree = m := by
    by_contra h; exact (mem_support_iff.mp ha) (hf.coeff_eq_zero h)
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hd

-- H_k is (∂^k F)*(D)G divided by k!, with * denoting coefficient conjugation.
private def H (F G : P) (k : E) := ∑ a ∈ F.support,
  ((bin a k : ℂ) * conj (F.coeff a)) • L (a - k) G

private lemma pair_up (a b : E) (m : ℕ) (h0 : a 0 ≤ m) (h1 : a 1 ≤ m) (G : P) :
    ip (up a G) (up b G) = ∑ k ∈ box m,
      ((fac k * bin a k * bin b k : ℕ) : ℂ) * ip (L (b - k) G) (L (a - k) G) := by
  rw [adj, normal a b m h0 h1 G, ip_sum_right]
  apply sum_congr rfl; intro k _; rw [ip_smul_right, map_natCast, adj_right]

private lemma rotate (S T : Finset E) (f : E → E → E → ℂ) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ k ∈ T, f a b k) = ∑ k ∈ T, ∑ b ∈ S, ∑ a ∈ S, f a b k := by
  calc
    _ = ∑ a ∈ S, ∑ k ∈ T, ∑ b ∈ S, f a b k := sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ k ∈ T, ∑ a ∈ S, ∑ b ∈ S, f a b k := sum_comm
    _ = _ := sum_congr rfl fun _ _ ↦ sum_comm

private lemma decomposition {F : P} {m : ℕ} (hf : F.IsHomogeneous m) (G : P) :
    sqN (F * G) = ∑ k ∈ box m, (fac k : ℝ) * sqN (H F G k) := by
  classical
  have expn : F * G = ∑ a ∈ F.support, F.coeff a • up a G := by
    calc
      F * G = (∑ a ∈ F.support, monomial a (F.coeff a)) * G := congrArg (· * G) F.as_sum
      _ = _ := by
        rw [sum_mul]; apply sum_congr rfl; intro a _; simp [up, ← smul_mul_assoc, smul_monomial]
  let t (a b k : E) := (fac k : ℂ) * ((bin b k : ℂ) * conj (F.coeff b)) *
    conj ((bin a k : ℂ) * conj (F.coeff a)) * ip (L (b - k) G) (L (a - k) G)
  have id : ip (F * G) (F * G) = ∑ k ∈ box m, (fac k : ℂ) * ip (H F G k) (H F G k) := by
    calc
      _ = ∑ a ∈ F.support, ∑ b ∈ F.support, ∑ k ∈ box m, t a b k := by
        rw [expn, ip_sum]; apply sum_congr rfl; intro a ha
        rw [ip_smul, ip_sum_right, mul_sum]; apply sum_congr rfl; intro b _
        have hd := degree_pair hf ha
        rw [ip_smul_right, pair_up a b m (by omega) (by omega) G, mul_sum, mul_sum]
        apply sum_congr rfl; intro k _
        simp only [t, map_mul, map_natCast, Complex.conj_conj, Nat.cast_mul]; ring
      _ = _ := (rotate F.support (box m) t).trans (by
        apply sum_congr rfl; intro k _; rw [H, ip_sum, mul_sum]
        apply sum_congr rfl; intro b _; rw [ip_smul, ip_sum_right, mul_sum, mul_sum]
        apply sum_congr rfl; intro a _; rw [ip_smul_right]; dsimp only [t]; ring)
  have eq := congrArg Complex.re id
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using eq

private lemma top_contraction {F : P} {m : ℕ} (hf : F.IsHomogeneous m) (G : P) {k : E}
    (hk : k ∈ F.support) : H F G k = conj (F.coeff k) • G := by
  rw [H, sum_eq_single_of_mem k hk]; · simp [bin, L_zero]
  intro a ha ak; have notle : ¬ k ≤ a := by
    intro le; apply ak; have e1 := degree_pair hf hk; have e2 := degree_pair hf ha
    have h0 := le 0; have h1 := le 1
    ext i; fin_cases i
    · change a 0 = k 0; omega
    · change a 1 = k 1; omega
  simp [bin_zero notle]

private lemma fischer_bound {F : P} {m : ℕ} (hf : F.IsHomogeneous m) (G : P) :
    sqN F * sqN G ≤ sqN (F * G) := by
  rw [decomposition hf, sqN_eq F, sum_mul]
  calc
    _ = ∑ k ∈ F.support, (fac k : ℝ) * sqN (H F G k) := by
      apply sum_congr rfl; intro k hk
      rw [top_contraction hf G hk, sqN_smul, Complex.norm_conj, mul_assoc]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      have := degree_pair hf hk; exact in_box (by omega) (by omega))
      (fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sqN_nonneg _))

end BinaryBombieri

/-- **Squared Bombieri norm of a complex binary form.** A coefficient of $X^jY^k$ contributes
its squared modulus divided by $\binom{j+k}{j}$. On a homogeneous form the degree $j+k$ is fixed.

Source: J. M. Aldaz, A. Bravo and H. Render, *The apolar inner product and a Bombieri-type
inequality for polynomials*, J. Inequal. Appl. (2025), Paper No. 90,
[DOI](https://doi.org/10.1186/s13660-025-03343-1), read in
[arXiv:2403.10584v1](https://arxiv.org/pdf/2403.10584v1), §2, p. 2, following (2): the squared
norm of a monomial of exponent $\alpha$ is $\alpha!/|\alpha|!$. -/
@[expose] def binaryBombieriNormSq (F : MvPolynomial (Fin 2) ℂ) : ℝ :=
  ∑ a ∈ F.support, ‖F.coeff a‖ ^ 2 / ((a 0 + a 1).choose (a 0) : ℝ)

open BinaryBombieri in
private lemma fischer_normalization {F : MvPolynomial (Fin 2) ℂ} {m : ℕ} (hf : F.IsHomogeneous m) :
    sqN F = m.factorial * binaryBombieriNormSq F := by
  rw [sqN_eq, binaryBombieriNormSq, mul_sum]; apply sum_congr rfl; intro a ha
  have hd := degree_pair hf ha
  have hc := Nat.choose_mul_factorial_mul_factorial (show a 0 ≤ m by omega)
  rw [show m - a 0 = a 1 by omega] at hc
  have pos : 0 < (m.choose (a 0) : ℝ) := by exact_mod_cast Nat.choose_pos (show a 0 ≤ m by omega)
  rw [hd]; field_simp [pos.ne']; dsimp only [fac]; push_cast
  have eq : (m.choose (a 0) : ℝ) * (a 0).factorial * (a 1).factorial = m.factorial := by
    exact_mod_cast hc
  linear_combination ‖F.coeff a‖ ^ 2 * eq

open BinaryBombieri in
/-- **Bombieri's product inequality for binary forms.** For homogeneous complex binary forms
$F,G$ of degrees $m,n$, the product of their squared Bombieri norms is at most
$\binom{m+n}{m}$ times the squared Bombieri norm of $FG$. The bound includes zero and constant
forms. The binomial coefficient cannot be reduced: the forms $X^m$ and $Y^n$ attain equality.

Source: J. M. Aldaz, A. Bravo and H. Render, *The apolar inner product and a Bombieri-type
inequality for polynomials*, J. Inequal. Appl. (2025), Paper No. 90,
[DOI](https://doi.org/10.1186/s13660-025-03343-1), read in
[arXiv:2403.10584v1](https://arxiv.org/pdf/2403.10584v1), §1, p. 1, immediately before (1),
for the classical homogeneous inequality in apolar norm (including Beauzamy–Bombieri–Enflo–
Montgomery [3] among the references), and §2, p. 2, for the Bombieri normalization. This is its
squared binary specialization. -/
theorem bombieri_binary_product {m n : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hf : F.IsHomogeneous m) (hg : G.IsHomogeneous n) :
    binaryBombieriNormSq F * binaryBombieriNormSq G ≤
      ((m + n).choose m : ℝ) * binaryBombieriNormSq (F * G) := by
  have h := fischer_bound hf G
  rw [fischer_normalization hf, fischer_normalization hg, fischer_normalization (hf.mul hg)] at h
  have fac : ((m + n).choose m : ℝ) * m.factorial * n.factorial = (m + n).factorial := by
    have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [Nat.add_sub_cancel_left] at e; exact_mod_cast e
  apply le_of_mul_le_mul_left (a := (m.factorial : ℝ) * n.factorial) _ (by positivity)
  rw [← fac] at h; linarith

/-- **Sharpness for disjoint pure powers.** For $X^m$ and $Y^n$ the two sides of the binary
Bombieri product inequality are equal, for every pair of degrees $m,n$.

Source: J. M. Aldaz, A. Bravo and H. Render, *The apolar inner product and a Bombieri-type
inequality for polynomials*, J. Inequal. Appl. (2025), Paper No. 90,
[DOI](https://doi.org/10.1186/s13660-025-03343-1), read in
[arXiv:2403.10584v1](https://arxiv.org/pdf/2403.10584v1), §4, Theorem 8, p. 6, for equality
when the factors use disjoint variables (Reznick [14] as attributed, not read). This is the case
$P=X^m$, $Q=Y^n$ with $T$ the identity, in the Bombieri normalization. -/
theorem bombieri_binary_product_pure_powers (m n : ℕ) :
    let F := (X 0 : MvPolynomial (Fin 2) ℂ) ^ m; let G := (X 1 : MvPolynomial (Fin 2) ℂ) ^ n
    binaryBombieriNormSq F * binaryBombieriNormSq G =
      ((m + n).choose m : ℝ) * binaryBombieriNormSq (F * G) := by
  have mono (s : Fin 2 →₀ ℕ) : binaryBombieriNormSq (monomial s (1 : ℂ)) =
      1 / ((s 0 + s 1).choose (s 0) : ℝ) := by simp [binaryBombieriNormSq, support_monomial]
  dsimp only
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, mono, mono, mono]
  simp [Nat.choose_pos (Nat.le_add_right m n) |>.ne']

end MvPolynomial
