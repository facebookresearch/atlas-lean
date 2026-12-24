/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Recognizing bounded-degree polynomials on a full finite-field grid

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.6, p. 287, asks for reconstruction in
$O(q^{3m})$ operations for $0\le r<m(q-1)-1$. Here a canonical reduced representative decides
existence at any natural cutoff, without a runtime bound.
-/

namespace Cslib.CodingTheory.ReedMuller.Grid

open MvPolynomial Finset

universe u
variable {F σ : Type u} [Field F] [Fintype F] [Fintype σ]

/-- **Indicator interpolation on the full grid.** Let $F$ be a field of size $q$ and $σ$ a
finite index set of variables. For a complete table $g:F^σ→F$, sum $g(a)$ times the indicator
polynomial $\prod_i(1-(X_i-a_i)^{q-1})$ over all grid points $a$. The result is a formal
polynomial computed from the table without choosing a representative.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.6, p. 287, asks for bounded-degree
reconstruction. The explicit full-grid indicator interpolant used here is one construction, not
a formula specified in the exercise. -/
@[expose] public noncomputable def interpolate (g : (σ → F) → F) : MvPolynomial σ F := by
  classical
  exact ∑ a : σ → F, g a • MvPolynomial.indicator a

/-- **Exact table and uniqueness of the reduced representative.** For a complete table $g$ on
finitely many variables over a field of size $q$, its indicator interpolant evaluates to $g$ at
every point and the exponents in every coordinate are strictly below $q$.
Among polynomials obeying those exponent bounds, no second polynomial gives the same evaluations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.1, p. 174, and Exercise 9.10, p. 185 (at $r=m(q-1)$), state that
every function on $\mathbb F_q^m$ is induced by a unique polynomial of degree below $q$ in each
variable (not read; unverified); §13.4, Exercise 13.6, p. 287, asks for bounded-degree
reconstruction. -/
public theorem interpolate_spec (g : (σ → F) → F) :
    let R := restrictDegree σ F (Fintype.card F - 1)
    interpolate g ∈ R ∧ (∀ x, eval x (interpolate g) = g x) ∧
      ∀ P ∈ R, (∀ x, eval x P = g x) → P = interpolate g := by
  classical
  intro R
  have hR : interpolate g ∈ R := R.sum_mem fun a _ ↦ R.smul_mem _ (indicator_mem_restrictDegree a)
  have he (x : σ → F) : eval x (interpolate g) = g x := by
    simp only [interpolate, map_sum, smul_eval]
    rw [sum_eq_single x, eval_indicator_apply_eq_one, mul_one]
    · intro a _ h; rw [eval_indicator_apply_eq_zero _ _ h.symm, mul_zero]
    · simp
  refine ⟨hR, he, fun P hP hp ↦ sub_eq_zero.mp ?_⟩
  exact eq_zero_of_eval_eq_zero σ F _ (fun x ↦ by rw [map_sub, hp, he, sub_self]) (R.sub_mem hP hR)

private def exponent (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => d % (q - 1) + 1

private lemma exponent_le (q d : ℕ) : exponent q d ≤ d := by
  cases d with
  | zero => rfl
  | succ d => exact Nat.succ_le_succ (Nat.mod_le _ _)

private lemma exponent_lt {q : ℕ} (hq : 1 < q) (d : ℕ) : exponent q d < q := by
  cases d with
  | zero => exact Nat.zero_lt_of_lt hq
  | succ d => have := Nat.mod_lt d (by omega : 0 < q - 1); change d % (q - 1) + 1 < q; omega

private lemma pow_exponent {M : Type*} [Monoid M] (z : M) {q : ℕ} (hq : 1 < q)
    (hz : z ^ q = z) (d : ℕ) : z ^ exponent q d = z ^ d := by
  have hh (b : ℕ) : z ^ (1 + (q - 1) * b) = z := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, ih, ← pow_succ', Nat.sub_add_cancel (by omega),
        hz]
  cases d with
  | zero => rfl
  | succ d =>
    change z ^ (d % (q - 1) + 1) = z ^ (d + 1)
    rw [pow_succ]
    calc
      _ = z ^ (d % (q - 1) + (1 + (q - 1) * (d / (q - 1)))) := by rw [pow_add, hh]
      _ = _ := by congr 1; have := Nat.mod_add_div d (q - 1); omega

private noncomputable def shrink (q : ℕ) (d : σ →₀ ℕ) : σ →₀ ℕ := d.mapRange (exponent q) rfl

private noncomputable def reduce (P : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ d ∈ P.support, monomial (shrink (Fintype.card F) d) (P.coeff d)

omit [Fintype σ] in
private lemma reduce_degree [Finite σ] (P : MvPolynomial σ F) :
    (reduce P).totalDegree ≤ P.totalDegree := by
  let := Fintype.ofFinite σ
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_monomial_le ..).trans
  apply le_trans _ (le_totalDegree hd)
  change (shrink (Fintype.card F) d).degree ≤ d.degree
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact sum_le_sum fun i _ ↦ exponent_le _ _

omit [Fintype σ] in
private lemma reduce_mem (P : MvPolynomial σ F) :
    reduce P ∈ restrictDegree σ F (Fintype.card F - 1) := by
  classical
  apply Submodule.sum_mem
  intro d _
  rw [mem_restrictDegree]
  intro d' hd i
  obtain rfl := mem_singleton.mp (support_monomial_subset hd)
  exact Nat.le_sub_one_of_lt (exponent_lt Fintype.one_lt_card (d i))

omit [Fintype σ] in
private lemma map_reduce [Finite σ] {A : Type*} [CommRing A] (φ : MvPolynomial σ F →+* A)
    (h : ∀ i, φ (X i) ^ Fintype.card F = φ (X i)) (P : MvPolynomial σ F) : φ (reduce P) = φ P := by
  classical
  let := Fintype.ofFinite σ
  conv_rhs => rw [P.as_sum]
  simp only [reduce, map_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  have he (e : σ →₀ ℕ) : e.prod (fun i n ↦ (X i : MvPolynomial σ F) ^ n) =
      ∏ i, X i ^ e i := Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)
  simp only [monomial_eq, he, map_mul, map_prod, map_pow]
  apply congrArg (φ (C (P.coeff d)) * ·)
  exact prod_congr rfl fun i _ ↦ pow_exponent _ Fintype.one_lt_card (h i) (d i)

/-- **Interpolation is degree-nonincreasing reduction.** Let $F$ have $q$ elements, let $σ$ be
a finite set of variables and $P$ any formal polynomial over $F$. Interpolating the evaluations
of $P$ does not raise its total degree. The difference between $P$ and that interpolant belongs
to the ideal generated by all $X_i^q-X_i$; no degree restriction on $P$ is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.1, p. 174, for the nonincrease of total degree
(not read; unverified); §13.4, Exercise 13.6, p. 287, asks for bounded-degree reconstruction.
The membership of the difference in the ideal generated by the $X_i^q-X_i$ is added here. -/
public theorem reduction_spec (P : MvPolynomial σ F) :
    let Q := interpolate (fun x ↦ eval x P)
    Q.totalDegree ≤ P.totalDegree ∧
      P - Q ∈ Ideal.span
        (Set.range fun i : σ ↦ (X i : MvPolynomial σ F) ^ Fintype.card F - X i) := by
  intro Q
  have hQ : reduce P = Q := (interpolate_spec _).2.2 _ (reduce_mem P) fun x ↦
    map_reduce (eval x) (fun _ ↦ FiniteField.pow_card _) P
  refine ⟨hQ ▸ reduce_degree P, ?_⟩
  let I := Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ F) ^ Fintype.card F - X i)
  change P - Q ∈ I
  rw [← Ideal.Quotient.eq, ← hQ]
  symm
  apply map_reduce
  intro i
  rw [← map_pow, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- **Bounded-degree table recognizer.** For a complete table on finitely many variables
over a finite field $F$ and natural cutoff $r$, return its indicator interpolant if its total
degree is at most $r$ and `none` otherwise. A successful answer is a formal polynomial.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.6, p. 287, asks for a bounded operation count at
restricted cutoffs. The recognizer here uses a canonical interpolant at any natural cutoff and
makes no operation-count claim. -/
public noncomputable def recognize (r : ℕ) (g : (σ → F) → F) : Option (MvPolynomial σ F) :=
  if (interpolate g).totalDegree ≤ r then some (interpolate g) else none

/-- **Recognition is sound and complete at every cutoff.** For a finite field $F$, a finite
variable set $σ$, any full table $g$ and any natural $r$, the recognizer returns
`some (interpolate g)` exactly when $g$ belongs to the order-$r$ Reed–Muller code, that is,
when some polynomial of total degree at most $r$ induces $g$, and returns `none` exactly when
no polynomial of total degree at most $r$ induces $g$, whatever its individual degrees.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.6, p. 287, asks to produce a polynomial when one
exists for $r<m(q-1)-1$. Here success and rejection are certified for every natural cutoff,
without proving the stated complexity. -/
public theorem recognize_spec (r : ℕ) (g : (σ → F) → F) :
    (recognize r g = some (interpolate g) ↔ g ∈ code F σ r) ∧
      (recognize r g = none ↔
        ¬∃ P : MvPolynomial σ F, P.totalDegree ≤ r ∧ ∀ x, eval x P = g x) := by
  have h : (interpolate g).totalDegree ≤ r ↔ g ∈ code F σ r := by
    rw [mem_code_iff]
    refine ⟨fun hr ↦ ⟨_, hr, (interpolate_spec _).2.1⟩, ?_⟩
    rintro ⟨P, hP, he⟩
    have hh := (reduction_spec P).1.trans hP
    simpa only [_root_.funext he] using hh
  rw [← h, ← mem_code_iff, ← h]
  unfold recognize
  split_ifs <;> simp_all

end Cslib.CodingTheory.ReedMuller.Grid
