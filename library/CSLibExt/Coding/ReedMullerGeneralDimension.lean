/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Dimension of Reed–Muller evaluation codes over finite fields

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Proposition 9.4.4, p. 181.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial Module Finset

/-- **Count of reduced monomials.** $K_{q,m,r}$ counts exponent tuples with $m$ entries in
$\{0,\ldots,q-1\}$ and total exponent at most $r$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, equation (9.5) and Proposition 9.4.4, p. 181. -/
@[expose] def reducedMonomialCount (q m r : ℕ) : ℕ :=
  (univ.filter fun a : Fin m → Fin q ↦ (∑ i, (a i).val) ≤ r).card

private def exponents (q m r : ℕ) : Set (Fin m →₀ ℕ) :=
  {a | (∀ i, a i < q) ∧ (∑ i, a i) ≤ r}

private noncomputable def exponentEquiv (q m r : ℕ) :
    ↥(exponents q m r) ≃ {a : Fin m → Fin q // (∑ i, (a i).val) ≤ r} where
  toFun a := ⟨fun i ↦ ⟨a.val i, a.property.1 i⟩, a.property.2⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (a.val i).val), by
    change (∀ i, _ < q) ∧ _ ≤ r
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact ⟨fun i ↦ (a.val i).isLt, a.property⟩⟩
  left_inv a := by apply Subtype.ext; ext i; rfl
  right_inv a := by apply Subtype.ext; funext i; rfl

variable (F : Type*) [Field F] [Fintype F]

private theorem reduce_exponent (n : ℕ) : ∃ k < Fintype.card F, k ≤ n ∧ ∀ x : F, x ^ n = x ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < Fintype.card F
    · exact ⟨n, hn, le_rfl, fun _ ↦ rfl⟩
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    let j := n - Fintype.card F
    have hj : j + Fintype.card F = n := Nat.sub_add_cancel (le_of_not_gt hn)
    obtain ⟨k, hk, hkj, hpow⟩ := ih (j + 1) (by omega)
    refine ⟨k, hk, by omega, fun x ↦ ?_⟩
    calc x ^ n = x^j * x^(Fintype.card F) := by rw [← pow_add, hj]
         _ = x^(j+1) := by rw [FiniteField.pow_card, pow_succ]
         _ = x^k := hpow x

private theorem reduce_monomial {m r : ℕ} (d : Fin m →₀ ℕ) (hd : (∑ i, d i) ≤ r) :
    ∃ b ∈ exponents (Fintype.card F) m r,
      evalₗ F (Fin m) (monomial d 1) = evalₗ F (Fin m) (monomial b 1) := by
  choose k hk hle hx using fun i : Fin m ↦ reduce_exponent F (d i)
  let b := Finsupp.equivFunOnFinite.symm k
  refine ⟨b, ⟨hk, (sum_le_sum fun i _ ↦ hle i).trans hd⟩, ?_⟩
  funext x
  simp only [evalₗ_apply, eval_monomial, one_mul, Finsupp.prod_pow]
  exact prod_congr rfl fun i _ ↦ hx i (x i)

omit [Fintype F] in
private theorem image_totalDegree (m r : ℕ) :
    (restrictTotalDegree (Fin m) F r).map (evalₗ F (Fin m)) = code F (Fin m) r := by
  ext w
  rw [mem_code_iff, Submodule.mem_map]
  simp only [mem_restrictTotalDegree, funext_iff, evalₗ_apply]

private theorem image_reduced (m r : ℕ) :
    (restrictSupport F (exponents (Fintype.card F) m r)).map (evalₗ F (Fin m)) =
      code F (Fin m) r := by
  rw [← image_totalDegree, restrictTotalDegree]
  apply le_antisymm
  · apply Submodule.map_mono
    apply restrictSupport_mono
    intro a ha
    change a.sum (fun _ e ↦ e) ≤ r
    rw [a.sum_fintype (fun _ e ↦ e) (fun _ ↦ rfl)]
    exact ha.2
  · rw [Submodule.map_le_iff_le_comap, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    have ht : (∑ i, d i) ≤ r := by
      change d.sum (fun _ e ↦ e) ≤ r at hd
      rwa [d.sum_fintype (fun _ e ↦ e) (fun _ ↦ rfl)] at hd
    obtain ⟨b, hb, he⟩ := reduce_monomial F d ht
    exact ⟨monomial b 1, (monomial_mem_restrictSupport F).mpr (Or.inl hb), he.symm⟩

/-- **Dimension of the Reed–Muller code.** On the full grid $F^m$ over a field of size $q$,
the code of evaluations of polynomials of total degree at most $r$ has dimension $K_{q,m,r}$.
There is no restriction comparing $r$ with $q$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Proposition 9.4.4, p. 181, for at least one variable. The
formula here also covers the zero-variable case. -/
theorem finrank_code_eq_reducedMonomialCount (m r : ℕ) :
    finrank F (code F (Fin m) r) = reducedMonomialCount (Fintype.card F) m r := by
  classical
  let A := exponents (Fintype.card F) m r
  let S := restrictSupport F A
  let E := (evalₗ F (Fin m)).comp S.subtype
  have hrange : E.range = code F (Fin m) r := by
    rw [show E = (evalₗ F (Fin m)).comp S.subtype from rfl, LinearMap.range_comp,
      Submodule.range_subtype]
    exact image_reduced F m r
  have hinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro p hp
    apply Subtype.ext
    apply eq_zero_of_eval_zero_at_prod_finset p.val (fun _ ↦ univ)
    · intro i
      rw [card_univ]
      have hq : 0 < Fintype.card F := Fintype.card_pos
      have hdeg : p.val.degreeOf i ≤ Fintype.card F - 1 := by
        apply degreeOf_le_iff.mpr
        intro d hd
        have h := ((mem_restrictSupport_iff F).mp p.property hd).1 i
        omega
      omega
    · exact fun x _ ↦ congrFun (LinearMap.mem_ker.mp hp) x
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  let e := exponentEquiv (Fintype.card F) m r
  rw [finrank_eq_card_basis ((basisRestrictSupport F A).reindex e), Fintype.card_subtype]
  rfl

end Cslib.CodingTheory.ReedMuller
