/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Euclidean duals of Reed–Muller evaluation codes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.15(3), pp. 185–186.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open Finset MvPolynomial Module
universe u
variable (F σ : Type u) [Field F] [Fintype F] [Fintype σ] [DecidableEq σ]

private abbrev Exponents := σ → Fin (Fintype.card F)
private abbrev weight (a : Exponents F σ) := ∑ i, (a i).val
private abbrev Low (r : ℕ) := {a : Exponents F σ // weight F σ a ≤ r}

private lemma card_low_le_finrank (r : ℕ) :
    Fintype.card (Low F σ r) ≤ finrank F (code F σ r) := by
  classical
  let ex (a : Low F σ r) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (a.val i).val
  have hx : Function.Injective ex := by
    intro a b h; apply Subtype.ext; funext i; apply Fin.ext
    exact congrFun (congrArg Finsupp.equivFunOnFinite h) i
  let P (a : Low F σ r) : MvPolynomial σ F := monomial (ex a) 1
  have hdeg (a) : (P a).totalDegree ≤ r := by
    dsimp only [P]; rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
    exact a.prop
  let B := restrictDegree σ F (Fintype.card F - 1)
  have hb (a) : P a ∈ B := by
    apply (mem_restrictDegree ..).mpr
    intro s hs i
    have he : s = ex a := by simpa [P, support_monomial] using hs
    subst s; exact Nat.le_pred_of_lt (a.val i).isLt
  let v (a : Low F σ r) : B := ⟨P a, hb a⟩
  have hv : LinearIndependent F v := LinearIndependent.of_comp B.subtype
    ((basisMonomials σ F).linearIndependent.comp ex hx)
  let E := (evalₗ F σ).comp B.subtype
  have hker : LinearMap.ker E = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp; apply Subtype.ext
    exact eq_zero_of_eval_eq_zero σ F p.val (fun x ↦ congrFun hp x) p.prop
  have hw := hv.map' E hker
  have hc (a) : E (v a) ∈ code F σ r := mem_code_iff.mpr ⟨P a, hdeg a, fun _ ↦ rfl⟩
  exact (hw.codRestrict (code F σ r) hc).fintype_card_le_finrank

omit [Field F] in
private lemma card_low_add (r : ℕ) (hr : r < Fintype.card σ * (Fintype.card F - 1)) :
    Fintype.card (Low F σ r) +
      Fintype.card (Low F σ (Fintype.card σ * (Fintype.card F - 1) - r - 1)) =
      Fintype.card (σ → F) := by
  classical
  let D := Fintype.card σ * (Fintype.card F - 1)
  let e : Exponents F σ ≃ Exponents F σ := Equiv.piCongrRight fun _ ↦ Fin.revPerm
  have hrev (a) : weight F σ a + weight F σ (e a) = D := by
    unfold weight; rw [← sum_add_distrib]
    calc _ = ∑ _ : σ, (Fintype.card F - 1) := by
               apply sum_congr rfl; intro i _
               change (a i).val + (a i).rev.val = _
               rw [Fin.val_rev]; have := (a i).isLt; omega
         _ = D := by simp [D]
  let eqv : {a : Exponents F σ // ¬weight F σ a ≤ r} ≃ Low F σ (D-r-1) :=
    e.subtypeEquiv fun a ↦ by have := hrev a; change (¬_ ≤ r) ↔ _ ≤ D-r-1; omega
  have hcard := Fintype.card_congr eqv
  have ht := Fintype.card_subtype_compl (fun a : Exponents F σ ↦ weight F σ a ≤ r)
  have hle := Fintype.card_subtype_le (fun a : Exponents F σ ↦ weight F σ a ≤ r)
  change Fintype.card (Low F σ r) + Fintype.card (Low F σ (D-r-1)) = _
  have hu : Fintype.card (Exponents F σ) = Fintype.card (σ → F) := by simp [Exponents]
  rw [← hu, ← hcard, ht]; exact Nat.add_sub_of_le hle

/-- **Euclidean dual of a Reed–Muller code.** Over a finite field of size $q$, take $m$
variables and $0\le r<m(q-1)$. The dual of the degree-$r$ evaluation code is the evaluation
code of order $m(q-1)-r-1$. In particular, over the binary field the complementary order is
$m-r-1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.5, Exercise 9.15(3), pp. 185–186, asks for this
complementary-order duality. Its printed range involves an unspecified $s$; the identity here
is proved for $0\le r<m(q-1)$, so the complementary order is nonnegative. -/
theorem dual_code {r : ℕ} (hr : r < Fintype.card σ * (Fintype.card F - 1)) :
    LinearCode.dual (code F σ r) = code F σ (Fintype.card σ * (Fintype.card F - 1) - r - 1) := by
  classical
  let s := Fintype.card σ * (Fintype.card F - 1) - r - 1
  have hsub : code F σ s ≤ LinearCode.dual (code F σ r) := by
    intro v hv; apply LinearCode.mem_dual.mpr; intro w hw
    obtain ⟨p, hp, he⟩ := mem_code_iff.mp hv
    obtain ⟨q, hq, he'⟩ := mem_code_iff.mp hw
    have hdeg : (p*q).totalDegree < (Fintype.card F - 1) * Fintype.card σ := by
      rw [Nat.mul_comm]; exact (totalDegree_mul ..).trans_lt (by dsimp [s] at hp; omega)
    simpa only [dotProduct, map_mul, he, he'] using sum_eval_eq_zero (p*q) hdeg
  apply Eq.symm (Submodule.eq_of_le_of_finrank_le hsub ?_)
  have htot := LinearCode.finrank_add_finrank_dual (code F σ r)
  have hc := card_low_add F σ r hr
  have h₁ := card_low_le_finrank F σ r
  have h₂ := card_low_le_finrank F σ s
  change _ + Fintype.card (Low F σ s) = _ at hc
  omega

end Cslib.CodingTheory.ReedMuller
