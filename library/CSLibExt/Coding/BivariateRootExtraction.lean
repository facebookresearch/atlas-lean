/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GuruswamiSudan
public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Bivariate root extraction by reduction to an extension field

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace Cslib.CodingTheory.BivariateRootExtraction

open Polynomial AdjoinRoot GuruswamiSudan
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] {D : ℕ}

private lemma coeff_degree_le {Q : F[X][Y]} (hQ : WeightedDegLE 1 D Q) {j : ℕ}
    (hj : Q.coeff j ≠ 0) : (Q.coeff j).natDegree ≤ D := by
  have h := hQ j _ (show (Q.coeff j).coeff (Q.coeff j).natDegree ≠ 0 by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hj)
  omega

-- Remove the initial power of Y before taking the constant coefficient. A nonzero root of
-- the remaining polynomial divides that coefficient, which is nonzero and has degree ≤ D.
private lemma root_degree_le {Q : F[X][Y]} (hne : Q ≠ 0) (hQ : WeightedDegLE 1 D Q)
    {P : F[X]} (hr : Q.IsRoot P) : P.natDegree ≤ D := by
  by_cases hP : P = 0
  · simp [hP]
  let a := Q.natTrailingDegree
  have ha : Q.coeff a ≠ 0 := trailingCoeff_ne_zero.mpr hne
  obtain ⟨H, hH⟩ := X_pow_dvd_iff.mpr (fun j (hj : j < a) ↦
    coeff_eq_zero_of_lt_natTrailingDegree (p := Q) hj)
  have hc : Q.coeff a = H.coeff 0 := by
    rw [hH]; simpa only [zero_add] using coeff_X_pow_mul H a 0
  have hh : H.IsRoot P := by
    rw [IsRoot, hH, eval_mul, eval_pow, eval_X] at hr
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hP)
  exact (natDegree_le_of_dvd (hc ▸ hh.dvd_coeff_zero) ha).trans (coeff_degree_le hQ ha)

/-- **Extension-field candidates.** Let $g$ be monic and irreducible over a field $F$, and let $\bar
Q$ be the reduction of $Q\in F[X][Y]$ modulo $g$. If $\bar Q=0$, the candidate set is empty.
Otherwise it consists of the canonical polynomial representatives of the distinct roots of $\bar Q$
in $F[X]/(g)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542 (candidate step). -/
@[expose] noncomputable def candidates (g : F[X]) (hm : g.Monic) [Fact (Irreducible g)]
    (Q : F[X][Y]) : Finset F[X] := by
  classical
  exact (Q.map (mk g)).roots.toFinset.image (modByMonicHom hm)

/-- **Verified root list.** For $Q\in F[X][Y]$ over a field and a monic irreducible modulus
$g\in F[X]$, keep a lifted candidate $P$ precisely when $Y-P(X)$ divides $Q$ before reduction.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542 (verification step).
-/
@[expose] noncomputable def rootsFromModulus (g : F[X]) (hm : g.Monic) [Fact (Irreducible g)]
    (Q : F[X][Y]) : Finset F[X] := by
  classical
  exact (candidates g hm Q).filter fun P ↦ Y - C P ∣ Q

/-- **Soundness and completeness for a chosen modulus.** Suppose $Q\ne0$ and every nonzero
coefficient of $X^iY^j$ has $i+j\le D$. For any monic irreducible $g$ over the base field
with $\deg g>D$, the output consists exactly of the $P\in F[X]$ for which $Y-P(X)$ divides $Q$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542 (correctness over a finite
field; the statement here allows any field with such a modulus). -/
theorem mem_rootsFromModulus (g : F[X]) (hm : g.Monic) [Fact (Irreducible g)]
    (hg : D < g.natDegree) {Q : F[X][Y]} (hne : Q ≠ 0) (hQ : WeightedDegLE 1 D Q) (P : F[X]) :
    P ∈ rootsFromModulus g hm Q ↔ Y - C P ∣ Q := by
  classical
  refine Finset.mem_filter.trans ⟨And.right, fun hd ↦ ⟨?_, hd⟩⟩
  have hr := dvd_iff_isRoot.mp hd
  have hP := (root_degree_le hne hQ hr).trans_lt hg
  have hj : Q.coeff Q.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hne
  have hmap : Q.map (mk g) ≠ 0 := by
    intro h
    apply mk_ne_zero_of_natDegree_lt hm hj ((coeff_degree_le hQ hj).trans_lt hg)
    simpa only [coeff_map, coeff_zero] using
      congrArg (fun H : (AdjoinRoot g)[X] ↦ H.coeff Q.natDegree) h
  refine Finset.mem_image.mpr ⟨mk g P, Multiset.mem_toFinset.mpr ((mem_roots hmap).mpr
    (hr.map (mk g))), ?_⟩
  rw [modByMonicHom_mk, (modByMonic_eq_self_iff hm).mpr (degree_lt_degree hP)]

/-- **Auxiliary modulus.** Over every finite field $F$ and for every natural number $D$, a monic
irreducible polynomial of degree $D+1$ exists in $F[X]$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542 (the source chooses a
modulus of degree greater than $D$; here its degree is $D+1$). -/
theorem exists_modulus (F : Type*) [Field F] [Finite F] (D : ℕ) :
    ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g.natDegree = D + 1 := by
  let p := ringChar F
  let : Fact p.Prime := ⟨CharP.prime_ringChar F⟩
  let K := FiniteField.Extension F p (D + 1)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top F K
  have hi := IsIntegral.of_finite F x
  exact ⟨minpoly F x, minpoly.monic hi, minpoly.irreducible hi,
    ((Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hx).trans
      (FiniteField.finrank_extension F p (D + 1))⟩

/-- **Polynomial root extraction over a finite field.** For a finite field $F$, a natural
number $D$ and $Q\in F[X][Y]$, use a monic irreducible modulus of degree $D+1$ to form the
verified list. The choice of modulus and the field root enumeration carry no time bound.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542 (root extraction). -/
noncomputable def extract [Finite F] (D : ℕ) (Q : F[X][Y]) : Finset F[X] :=
  let h := exists_modulus F D
  letI : Fact (Irreducible h.choose) := ⟨h.choose_spec.2.1⟩
  rootsFromModulus h.choose h.choose_spec.1 Q

/-- **Exact finite output.** For nonzero $Q\in F[X][Y]$ of total degree at most $D$ over a
finite field, the extractor returns at most $D$ distinct polynomials. Its entries are precisely
those $P\in F[X]$ for which division of $Q$ by $Y-P(X)$ leaves remainder zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Theorem D.7.9, pp. 541–542 (exact root list).
The cardinality bound from the outer degree is proved here. -/
theorem extract_spec [Finite F] {Q : F[X][Y]} (hne : Q ≠ 0) (hQ : WeightedDegLE 1 D Q) :
    (∀ P, P ∈ extract D Q ↔ Y - C P ∣ Q) ∧ (extract D Q).card ≤ D := by
  let h := exists_modulus F D
  let : Fact (Irreducible h.choose) := ⟨h.choose_spec.2.1⟩
  have he (P : F[X]) : P ∈ extract D Q ↔ Y - C P ∣ Q :=
    mem_rootsFromModulus _ h.choose_spec.1 (by rw [h.choose_spec.2.2]; omega) hne hQ P
  refine ⟨he, ?_⟩
  simpa using card_le_div_of_dvd (by decide : 1 ≤ 1) hne hQ (extract D Q)
    (fun P hP ↦ (he P).mp hP)

end Cslib.CodingTheory.BivariateRootExtraction
