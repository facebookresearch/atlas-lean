/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.IndependentWordEquationSystems
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Compactness property of free monoids

Every system of constant-free word equations over finitely many unknowns has the same solutions as
one of its finite subsystems.

## Main statements

* `freeMonoid_compactness`: the compactness property over any alphabet, with its consequences for
  decreasing chains and independent systems.

## References

* [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
  (Theorem 3.2 and Theorem 4.1)][karhumakiSaarela2015chains]
-/

public section

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

open StringConstraints

variable {α V : Type*}

-- The unknowns of a word without constants.
private def vars (w : List (Empty ⊕ V)) : List V := w.map (Sum.elim Empty.elim id)

-- An equation holds when the images of the unknowns concatenate to the same word on both sides.
private theorem satisfiedBy_iff (e : Equation V) (σ : V → List α) :
    e.SatisfiedBy σ ↔ (vars e.lhs).flatMap σ = (vars e.rhs).flatMap σ := by
  have h (w : List (Empty ⊕ V)) :
      evalWord σ (w.map (Sum.map Empty.elim id)) = (vars w).flatMap σ := by
    rw [evalWord, vars, List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    rcases x with x | x
    · exact x.elim
    · rfl
  rw [Equation.SatisfiedBy, WordEq.Satisfies, Equation.over, h, h]

-- The unknown `(x, false)` stands for `b ^ n`, where `n` is the length of the image of `x`, and
-- `(x, true)` for the number that this image writes in base `b`, least significant digit first.
-- `lengthPoly` and `valuePoly` are the same two quantities for the image of a whole word.
private noncomputable def lengthPoly (w : List V) : MvPolynomial (V × Bool) ℤ :=
  (w.map fun x => MvPolynomial.X (x, false)).prod

private noncomputable def valuePoly : List V → MvPolynomial (V × Bool) ℤ
  | [] => 0
  | x :: w => MvPolynomial.X (x, true) + MvPolynomial.X (x, false) * valuePoly w

-- The values of the unknowns at a substitution, with letters read as digits through `c`.
private def point (b : ℕ) (c : α → ℕ) (σ : V → List α) (p : V × Bool) : ℤ :=
  if p.2 then (Nat.ofDigits b ((σ p.1).map c) : ℕ) else (b ^ (σ p.1).length : ℕ)

private theorem eval_lengthPoly (b : ℕ) (c : α → ℕ) (σ : V → List α) (w : List V) :
    MvPolynomial.eval (point b c σ) (lengthPoly w) = (b ^ (w.flatMap σ).length : ℕ) := by
  induction w with
  | nil => simp [lengthPoly]
  | cons x w ih =>
    rw [lengthPoly, List.map_cons, List.prod_cons, ← lengthPoly, map_mul, ih]
    simp [point, pow_add]

private theorem eval_valuePoly (b : ℕ) (c : α → ℕ) (σ : V → List α) (w : List V) :
    MvPolynomial.eval (point b c σ) (valuePoly w) =
      (Nat.ofDigits b ((w.flatMap σ).map c) : ℕ) := by
  induction w with
  | nil => simp [valuePoly]
  | cons x w ih =>
    rw [valuePoly, map_add, map_mul, ih, List.flatMap_cons, List.map_append, Nat.ofDigits_append]
    simp [point]

-- The two polynomial equations of a word equation.
private noncomputable def equationIdeal (e : Equation V) : Ideal (MvPolynomial (V × Bool) ℤ) :=
  Ideal.span {lengthPoly (vars e.lhs) - lengthPoly (vars e.rhs),
    valuePoly (vars e.lhs) - valuePoly (vars e.rhs)}

-- A substitution solves an equation exactly when its point is a zero of the two polynomials,
-- provided that `c` gives distinct digits below `b` to the letters it uses.
private theorem equationIdeal_le_ker_iff {b : ℕ} (hb : 1 < b) {c : α → ℕ} {d : ℕ → Option α}
    {σ : V → List α} (hcb : ∀ x, ∀ a ∈ σ x, c a < b) (hdc : ∀ x, ∀ a ∈ σ x, d (c a) = some a)
    (e : Equation V) :
    equationIdeal e ≤ RingHom.ker (MvPolynomial.eval (point b c σ)) ↔ e.SatisfiedBy σ := by
  rw [equationIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, SetLike.mem_coe, RingHom.mem_ker, RingHom.mem_ker, map_sub, map_sub,
    sub_eq_zero, sub_eq_zero, eval_lengthPoly, eval_lengthPoly, eval_valuePoly,
    eval_valuePoly, Nat.cast_inj, Nat.cast_inj, satisfiedBy_iff]
  constructor
  · rintro ⟨hl, hv⟩
    have hl := Nat.pow_right_injective hb hl
    have hd (w : List V) : ∀ k ∈ (w.flatMap σ).map c, k < b := by
      simp only [List.mem_map, List.mem_flatMap]
      rintro _ ⟨a, ⟨x, _, ha⟩, rfl⟩
      exact hcb x a ha
    have h := Nat.ofDigits_inj_of_len_eq hb (by simpa using hl) (hd _) (hd _) hv
    have hs (w : List V) : ((w.flatMap σ).map c).map d = (w.flatMap σ).map some := by
      rw [List.map_map]
      refine List.map_congr_left fun a ha => ?_
      obtain ⟨x, _, ha⟩ := List.mem_flatMap.1 ha
      exact hdc x a ha
    exact (Option.some_injective α).list_map (by rw [← hs, ← hs, h])
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

-- Compactness, by the ascending chain condition on ideals of integer polynomials.
private theorem hasCompactness (α V : Type*) [Finite V] : HasCompactness α V := by
  classical
  intro S
  obtain ⟨t, ht, hsup⟩ := WellFoundedGT.isSupFiniteCompact (equationIdeal '' S)
  obtain ⟨F, hF, rfl⟩ := Finset.subset_set_image_iff.1 ht
  refine ⟨F, hF, fun σ => ⟨fun h => h.mono hF, fun h e he => ?_⟩⟩
  -- The digits are the positions in a list of the finitely many letters that the substitution uses.
  have hfin : {a | ∃ x, a ∈ σ x}.Finite :=
    (Set.finite_iUnion fun x => (σ x).finite_toSet).subset
      fun a ⟨x, ha⟩ => Set.mem_iUnion.2 ⟨x, ha⟩
  let L := hfin.toFinset.toList
  have hL (x : V) (a : α) (ha : a ∈ σ x) : a ∈ L := by
    simpa [L] using ⟨x, ha⟩
  have key := equationIdeal_le_ker_iff (b := L.length + 2) (by omega) (c := L.idxOf)
    (d := fun k => L[k]?) (σ := σ)
    (fun x a ha => (List.idxOf_lt_length_iff.2 (hL x a ha)).trans (by omega))
    (fun x a ha => List.getElem?_idxOf (hL x a ha))
  rw [← key]
  refine (le_sSup (Set.mem_image_of_mem _ he)).trans (hsup.trans_le ?_)
  refine Finset.sup_le fun I hI => ?_
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hI
  exact (key e').2 (h e' he')

-- Compactness excludes infinite decreasing chains.
private theorem not_isDecreasingChain (h : HasCompactness α V) (es : ℕ → Equation V) :
    ¬ IsDecreasingChain α es := by
  classical
  intro hes
  obtain ⟨F, hF, heq⟩ := h (Set.range es)
  rw [← Set.image_univ] at hF
  obtain ⟨I, _, rfl⟩ := Finset.subset_set_image_iff.1 hF
  obtain ⟨σ, hσ, hfail⟩ := (isDecreasingChain_iff_witness α es).1 hes (I.sup id + 1)
  refine hfail ((heq σ).2 (hσ.mono ?_) _ ⟨_, rfl⟩)
  intro e he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
  exact ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj), rfl⟩

/-- **Compactness property of free monoids.** Let $V$ be a finite set of unknowns and let $A$ be any
alphabet, which may be empty or infinite. A substitution sends each unknown to a word over $A$,
possibly empty; it solves a constant-free word equation over $V$ if it gives the same word on both
sides, and a system if it solves every equation in it. Then:

* every system of constant-free word equations over $V$, finite or infinite, has a finite subsystem
  with the same solutions over $A$;
* no infinite sequence $E_1, E_2, \dots$ of equations is a decreasing chain, that is, some equation
  $E_{i+1}$ holds for every solution of $E_1, \dots, E_i$;
* every independent system over $V$, one that has no proper subsystem with the same solutions, is
  finite. So the maximal size of an independent system is a natural number or the value
  $\mathrm{ub}$ for unbounded finite sizes, and not infinite.

The theorem gives no bound on the size of an independent system in terms of the number of unknowns.

This is Ehrenfeucht's conjecture, proved by M. H. Albert and J. Lawrence (Theoretical Computer
Science 41 (1985)) and by V. S. Guba (Mathematical Notes 40 (1986)). It is formalized here, and the
formalization makes no claim of independence or priority.

Source: [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
(Theorem 3.2 for decreasing chains and Theorem 4.1 for the compactness
property)][karhumakiSaarela2015chains]. -/
theorem freeMonoid_compactness (α V : Type*) [Finite V] :
    HasCompactness α V ∧ (∀ es : ℕ → Equation V, ¬ IsDecreasingChain α es) ∧
      (∀ S : System V, Independent α S → S.Finite) ∧
      independentSize α V false ≤ ((⊤ : ℕ∞) : SizeLimit) := by
  have h := hasCompactness α V
  refine ⟨h, not_isDecreasingChain h, fun S hS => hS.finite_of_compactness h, ?_⟩
  rw [independentSize, sizeLimit, ite_eq_right]
  · exact WithTop.coe_le_coe.2 le_top
  · rintro ⟨S, ⟨hS, _⟩, hinf⟩
    exact hinf (hS.finite_of_compactness h)

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
