/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.Basic
public import MathlibExt.Probability.IIDRepeatProbability
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Frobenius certificates for sampled monic polynomials

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1 and Corollary 5.1.11, pp. 97–98.
-/

public section

namespace Polynomial.FrobeniusCheck

open Finset
open scoped ENNReal

variable {F : Type*} [Field F]

private theorem prime_quotient_cover {d s : ℕ} (hd : d ∣ s) (hne : d ≠ s) :
    ∃ p, p.Prime ∧ p ∣ s ∧ d ∣ s / p := by
  obtain ⟨u, hu⟩ := hd
  have hu₁ : u ≠ 1 := fun h ↦ hne (by simpa [h] using hu.symm)
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu₁
  rw [hu]
  refine ⟨p, hp, Nat.dvd_mul_left_of_dvd hpu d, ?_⟩
  rw [Nat.mul_div_assoc d hpu]
  exact Nat.dvd_mul_right d _

/-- **Prime-quotient certificate.** Over a finite field of size $q$, a polynomial of degree
$s>1$ is irreducible precisely when it divides $X^{q^s}-X$ and is coprime to $X^{q^{s/p}}-X$
for each prime $p$ dividing $s$. In particular $s/p=1$ is a genuine test. No leading
coefficient condition is needed in this divisibility formulation.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1 and preceding discussion, pp. 97–98. The
printed loop excludes $1$ and $s$. The prime-quotient test is posed in Exercise 5.5(2), p. 103.
Here the corrected certificate checks $s/p$ for every prime divisor $p$ of $s$, including $1$
when $s$ is prime; the divisibility criterion needs no monicity. -/
theorem irreducible_iff_prime_quotient [Finite F] (f : F[X]) (hs : 1 < f.natDegree) :
    Irreducible f ↔ f ∣ X ^ (Nat.card F ^ f.natDegree) - X ∧
      ∀ p ∈ f.natDegree.primeFactors, IsCoprime f (X ^ (Nat.card F ^ (f.natDegree / p)) - X) := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime]
  simp only [show 0 < f.natDegree by omega, true_and]
  constructor
  · rintro ⟨ht, hd⟩
    refine ⟨ht, fun p hp ↦ ?_⟩
    obtain ⟨hp', hps, _⟩ := Nat.mem_primeFactors.mp hp
    exact hd _ (Nat.div_dvd_of_dvd hps) (Nat.div_lt_self (by omega) hp'.one_lt).ne
  · rintro ⟨ht, hp⟩
    refine ⟨ht, fun d hd hne ↦ ?_⟩
    obtain ⟨p, hprime, hps, hdp⟩ := prime_quotient_cover hd hne
    exact (hp p (Nat.mem_primeFactors.mpr ⟨hprime, hps, by omega⟩)).of_isCoprime_of_dvd_right
      (dvd_pow_pow_sub_self_of_dvd hdp)

/-- **Modular Frobenius chain.** For a polynomial $f$ over a field and natural $q$, start at the
indeterminate $X$. Each subsequent entry is the $q$th power of the previous entry, reduced by
Mathlib's monic-division remainder modulo $f$; when $f$ is not monic this remainder leaves its
argument unchanged, so the $n$th entry is then $X^{q^n}$. The irreducibility test `accepts`
evaluates this chain at its input $f$, and its correctness theorem `accepts_iff` assumes $f$ monic.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1, pp. 97–98. It tests gcds against Frobenius
powers minus $X$; the iterated reduction modulo a monic candidate is the implementation defined
here. -/
@[expose] noncomputable def residue (f : F[X]) (q : ℕ) : ℕ → F[X]
  | 0 => X
  | n + 1 => (residue f q n ^ q) %ₘ f

private theorem residue_mk (f : F[X]) (hf : f.Monic) (q n : ℕ) :
    AdjoinRoot.mk f (residue f q n) = AdjoinRoot.mk f (X ^ (q ^ n)) := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    have hred (g : F[X]) : AdjoinRoot.mk f (g %ₘ f) = AdjoinRoot.mk f g := by
      rw [← AdjoinRoot.modByMonicHom_mk hf]; exact AdjoinRoot.mk_leftInverse hf _
    rw [residue, hred, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

private theorem coprime_mod {f u v : F[X]} (h : f ∣ u - v) : IsCoprime f u ↔ IsCoprime f v := by
  obtain ⟨a, ha⟩ := h
  have huv : u = v + a * f := by rw [mul_comm]; linear_combination ha
  rw [huv]
  exact ⟨fun hc ↦ by simpa only [neg_mul, add_neg_cancel_right] using hc.add_mul_right_right (-a),
    fun hc ↦ hc.add_mul_right_right a⟩

/-- **Remainder and gcd checks.** Fix a monic polynomial $f$ of degree $s>1$ over a finite field of
size $q$, and let $r_n$ be the $n$th entry of the modular Frobenius chain of $f$ with exponent $q$
(so $r_0=X$). Check that $f$ divides $r_s-X$. For each prime factor $p$ of $s$, compute the
Euclidean gcd of $f$ and $r_{s/p}-X$ and check that it is a unit (equivalently its monic
normalization is one).

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1, p. 98. The printed proper-divisor loop
omits index $1$; this corrected modular test uses $s/p$ for prime $p$ dividing $s$, including
index $1$ when $s$ is prime. -/
@[expose] noncomputable def accepts [DecidableEq F] (f : F[X]) : Bool :=
  let s := f.natDegree
  let q := Nat.card F
  decide (((residue f q s - X) %ₘ f) = 0 ∧ ∀ p ∈ s.primeFactors,
    (EuclideanDomain.gcd f (residue f q (s / p) - X)).degree = 0)

/-- **Exact acceptance.** For a finite field with decidable equality and a monic candidate
of degree greater than one, the modular test accepts exactly the irreducible candidates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1 and Corollary 5.1.11, pp. 97–98. The book
describes Las Vegas sampling in expected polynomial time. Exact acceptance is proved here for
the corrected prime-quotient test, not for the literal printed loop. -/
theorem accepts_iff [Finite F] [DecidableEq F] (f : F[X]) (hf : f.Monic) (hs : 1 < f.natDegree) :
    accepts f = true ↔ Irreducible f := by
  rw [irreducible_iff_prime_quotient f hs]
  have h (n) : f ∣ (residue f (Nat.card F) n - X) - (X ^ (Nat.card F ^ n) - X) := by
    rw [sub_sub_sub_cancel_right]; exact AdjoinRoot.mk_eq_mk.mp (residue_mk f hf _ n)
  simp only [accepts, decide_eq_true_eq, modByMonic_eq_zero_iff_dvd hf,
    ← isUnit_iff_degree_eq_zero, EuclideanDomain.gcd_isUnit_iff, coprime_mod (h _)]
  exact and_congr_left' (by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero, map_sub, map_sub, residue_mk f hf])

/-- **Monic candidate parametrization.** For a field $F$ and natural degree $s$, the $s$
coefficients below the leading term range freely. Adjoining $X^s$ gives a bijection from
coefficient words to monic degree-$s$ polynomials.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1, line 3, p. 98. It samples the lower
coefficients uniformly over a finite field. The coefficient-word bijection is formalized here
over any field; it is not a restart bound. -/
@[expose] noncomputable def candidateEquiv (F : Type*) [Field F] (s : ℕ) :
    (Fin s → F) ≃ {f : F[X] // f.Monic ∧ f.natDegree = s} :=
  (degreeLTEquiv F s).symm.toEquiv.trans (monicEquivDegreeLT s).symm

/-- **First passing candidate.** For a field $F$ with decidable equality and a list of
coefficient words $a = (a_0, \dots, a_{s-1})$, return the first word in the list for which the
modular test `accepts` returns true on the monic polynomial $X^s+\sum_{i<s} a_i X^i$, if there
is one. The test takes $q$ to be the cardinality of $F$ given by `Nat.card` (the number of
elements of $F$ when $F$ is finite).

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1, pp. 97–98, which samples candidates until
one passes; the scan of a finite list is defined here. -/
@[expose] noncomputable def firstPassing [DecidableEq F] {s : ℕ} (xs : List (Fin s → F)) :=
  xs.find? (fun a ↦ accepts (candidateEquiv F s a).val)

/-- **Soundness after restarts.** For a finite field with decidable equality and target degree
$s>1$, any coefficient word returned from a finite batch gives a monic irreducible of degree $s$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1 and Corollary 5.1.11, p. 98. The source
aims to return a monic irreducible by repeated sampling; soundness of the finite batch using
the corrected candidate test is proved here. -/
theorem firstPassing_sound [Finite F] [DecidableEq F] {s : ℕ} (hs : 1 < s)
    {xs : List (Fin s → F)} {a : Fin s → F} (h : firstPassing xs = some a) :
    Irreducible (candidateEquiv F s a).val :=
  (accepts_iff _ (candidateEquiv F s a).property.1
    ((candidateEquiv F s a).property.2.symm ▸ hs)).mp
    (List.find?_some (p := fun w ↦ accepts (candidateEquiv F s w).val) h)

/-- **Probability of exhausting a batch.** Let $F$ be a finite field with decidable equality and let
$s>1$. A word $a\in F^s$ encodes the monic candidate $X^s+\sum_{i<s}a_iX^i$ of degree $s$
(`candidateEquiv`). Sample $N$ independent uniform words. The probability that no sampled word's
candidate passes the modular test `accepts` (so that `firstPassing` returns nothing) equals the
$N$th power of the probability that the candidate of one uniform word is reducible.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1.2, Algorithm 5.1.1 and Corollary 5.1.11, pp. 97–98. The book
repeats independent samples until success and gives expected running time. The exact $N$th-power
failure mass for a fixed batch is derived here. -/
theorem restart_failure_mass [Fintype F] [DecidableEq F] (s N : ℕ) (hs : 1 < s) :
    let P := PMF.uniformFintype (Fin s → F)
    ((P.iidTuple N).map (fun w ↦ firstPassing (List.ofFn w))) none =
      (P.toOuterMeasure {a | ¬ Irreducible (candidateEquiv F s a).val}) ^ N := by
  classical
  intro P
  rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply_fintype, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hi (a : Fin s → F) := accepts_iff (candidateEquiv F s a).val
    (candidateEquiv F s a).property.1
    ((candidateEquiv F s a).property.2.symm ▸ hs)
  have hn : firstPassing (List.ofFn w) = none ↔
      ∀ i, ¬ Irreducible (candidateEquiv F s (w i)).val := by
    simp only [firstPassing, List.find?_eq_none, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, hi]
  by_cases hall : ∀ i, ¬ Irreducible (candidateEquiv F s (w i)).val
  · rw [ite_eq_left (hn.mpr hall).symm, PMF.iidTuple_apply]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hall i) _).symm
  · rw [ite_eq_right (Ne.symm (mt hn.mp hall))]
    push Not at hall
    obtain ⟨i, h⟩ := hall
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Set.indicator_of_notMem (by simpa using h) _

private theorem exists_good_word [Finite F] (s : ℕ) (hs : 1 < s) :
    ∃ a : Fin s → F, Irreducible (candidateEquiv F s a).val := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero s := ⟨by omega⟩
  let L := FiniteField.Extension F p s
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top F L
  have hi := Algebra.IsIntegral.isIntegral (R := F) x
  have hd := ((Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hx).trans
    (FiniteField.finrank_extension F p s)
  let f : {f : F[X] // f.Monic ∧ f.natDegree = s} := ⟨minpoly F x, minpoly.monic hi, hd⟩
  refine ⟨(candidateEquiv F s).symm f, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact minpoly.irreducible hi

/-- **Vanishing restart failure.** For a finite field $F$ with decidable equality and a target
degree $s>1$, draw $N$ independent uniform words of $s$ coefficients (those below the leading
term $X^s$). The probability that `firstPassing` finds no word among them that passes the
modular test `accepts` tends to zero as $N \to \infty$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§5.1.1–5.1.2, Theorem 5.1.9 and Corollary 5.1.11, pp. 97–98.
The source discusses irreducible density and unbounded sampling. Convergence of the
bounded-batch failure probability to zero for fixed degree is proved here. -/
theorem tendsto_restart_failure_zero [Fintype F] [DecidableEq F] (s : ℕ) (hs : 1 < s) :
    let P := PMF.uniformFintype (Fin s → F)
    Filter.Tendsto (fun N ↦ ((P.iidTuple N).map (fun w ↦ firstPassing (List.ofFn w))) none)
      Filter.atTop (nhds 0) := by
  classical
  dsimp only
  simp only [restart_failure_mass s _ hs]
  apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
  rw [PMF.toOuterMeasure_uniformFintype_apply]
  obtain ⟨a, ha⟩ := exists_good_word (F := F) s hs
  rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast Fintype.card_subtype_lt (p := fun w ↦ ¬ Irreducible (candidateEquiv F s w).val)
    (not_not_intro ha)

end Polynomial.FrobeniusCheck
