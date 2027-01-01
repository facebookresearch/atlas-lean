/-
Forall LeanEval. Copyright 2026 Astrio Labs; Copyright 2026 Astrio, Inc.
Benchmark material from leanprover/lean-eval: Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from `proofs/rcf_quantifier_elimination/Submission.lean` in
https://github.com/astrio-labs/forall-lean-eval at 7650b121f37adc88b413f9fdffb52d951f13dff9.
Proof by Forall (Astrio). The source proofs are reorganized and adapted to the ATLAS syntax,
module boundaries, and pinned Mathlib. See N. O. Lwin, FORALL-LEAN-AGENT, arXiv:2610.00885.
-/
module

public import MathlibExt.ModelTheory.RealClosedFieldQE
import MathlibExt.Algebra.Polynomial.RealCauchyIndex
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Quantifier elimination over the real numbers

Treat the bound coordinate as a polynomial indeterminate and the remaining coordinates as
parameters. The roots of a sampling polynomial meet every realizable sign condition. Signed
root counts have quantifier-free fibers by Cauchy-index reciprocity and pseudo-division;
branching on a vanishing leading coefficient handles specializations that lower the degree.
Choosing a defining formula for each projection then eliminates nested quantifiers.
-/

namespace MathlibExt.TheoryOfComputation.RealClosedFieldQEWanted
namespace ProgramVerification.RealClosedFieldQE

open RealPolynomialIndex Polynomial

private abbrev Env := Nat → ℝ

/-- A predicate on environments represented by a quantifier-free ordered-ring formula. -/
private def QFDefinable (P : Env → Prop) : Prop :=
  ∃ φ : Formula, φ.IsQF ∧ ∀ env, φ.Holds env ↔ P env

namespace QFDefinable

private theorem of_formula (φ : Formula) (hφ : φ.IsQF) : QFDefinable φ.Holds :=
  ⟨φ, hφ, fun _ => Iff.rfl⟩

private theorem congr {P Q : Env → Prop} (hP : QFDefinable P)
    (h : ∀ env, P env ↔ Q env) : QFDefinable Q := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  exact ⟨φ, hφ, fun env => (hφP env).trans (h env)⟩

private theorem fals : QFDefinable (fun _ => False) :=
  ⟨.fals, trivial, fun _ => Iff.rfl⟩

private theorem imp {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env → Q env) := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  obtain ⟨ψ, hψ, hψQ⟩ := hQ
  exact ⟨.imp φ ψ, ⟨hφ, hψ⟩, fun env => imp_congr (hφP env) (hψQ env)⟩

private theorem not {P : Env → Prop} (hP : QFDefinable P) :
    QFDefinable (fun env => ¬ P env) := hP.imp fals

private theorem tru : QFDefinable (fun _ => True) := by
  exact fals.not.congr fun _ => not_false_iff

private theorem or {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env ∨ Q env) := by
  classical
  exact (hP.not.imp hQ).congr fun _ => by tauto

private theorem and {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env ∧ Q env) := by
  classical
  exact (hP.imp hQ.not).not.congr fun _ => by tauto

private theorem exists_finset {ι : Type*} (s : Finset ι) (P : ι → Env → Prop)
    (hP : ∀ i ∈ s, QFDefinable (P i)) :
    QFDefinable (fun env => ∃ i ∈ s, P i env) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fals.congr fun _ => by simp
  | @insert i s hi ih =>
    apply ((hP i (Finset.mem_insert_self _ _)).or
      (ih fun j hj => hP j (Finset.mem_insert_of_mem hj))).congr
    intro env
    simp

private theorem forall_finset {ι : Type*} (s : Finset ι) (P : ι → Env → Prop)
    (hP : ∀ i ∈ s, QFDefinable (P i)) :
    QFDefinable (fun env => ∀ i ∈ s, P i env) := by
  classical
  exact (exists_finset s (fun i env => ¬ P i env)
    (fun i hi => (hP i hi).not)).not.congr fun _ => by simp

private theorem exists_finite {ι : Type*} [Finite ι] (P : ι → Env → Prop)
    (hP : ∀ i, QFDefinable (P i)) : QFDefinable (fun env => ∃ i, P i env) := by
  let := Fintype.ofFinite ι
  exact (exists_finset Finset.univ P (fun i _ => hP i)).congr fun _ => by simp

end QFDefinable

/-- The one-variable projection property needed for the general construction. -/
private def EliminatesOne : Prop :=
  ∀ φ : Formula, φ.IsQF → QFDefinable (fun env => ∃ x : ℝ, φ.Holds (cons x env))

/-- Eliminating a single existential quantifier suffices, including under nested binders. -/
private theorem definable_of_eliminatesOne (h : EliminatesOne) (φ : Formula) :
    QFDefinable φ.Holds := by
  induction φ with
  | lt a b => exact QFDefinable.of_formula (.lt a b) trivial
  | eq a b => exact QFDefinable.of_formula (.eq a b) trivial
  | fals => exact QFDefinable.fals
  | imp φ ψ ihφ ihψ => exact ihφ.imp ihψ
  | all φ ih =>
    classical
    obtain ⟨ψ, hψ, hψφ⟩ := ih
    obtain ⟨χ, hχ, hχψ⟩ := h ψ.not ⟨hψ, trivial⟩
    refine ⟨χ.not, ⟨hχ, trivial⟩, ?_⟩
    intro env
    change (¬ χ.Holds env) ↔ ∀ x : ℝ, φ.Holds (cons x env)
    rw [hχψ]
    simp only [Formula.not, Formula.Holds, not_exists]
    exact forall_congr' fun x => not_not.trans (hψφ (cons x env))

/-- Integer polynomials in the free parameters. -/
private abbrev Coeff := MvPolynomial Nat ℤ

/-- Univariate polynomials whose coefficients are integer polynomials in parameters. -/
private abbrev ParamPoly := Polynomial Coeff

private noncomputable def coeffEval (env : Env) : Coeff →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) env

private noncomputable def specialize (env : Env) (p : ParamPoly) : ℝ[X] :=
  p.map (coeffEval env)

/-- Interpret index zero as the univariate indeterminate, and shift the remaining indices. -/
private noncomputable def termPoly : Term → ParamPoly
  | .var 0 => Polynomial.X
  | .var (i + 1) => Polynomial.C (MvPolynomial.X i)
  | .const k => Polynomial.C (MvPolynomial.C k)
  | .add a b => termPoly a + termPoly b
  | .mul a b => termPoly a * termPoly b
  | .neg a => -termPoly a

private theorem eval_termPoly (t : Term) (env : Env) (x : ℝ) :
    (specialize env (termPoly t)).eval x = t.eval (cons x env) := by
  induction t with
  | var i => cases i <;> simp [termPoly, specialize, coeffEval, Term.eval, cons]
  | const k => simp [termPoly, specialize, coeffEval, Term.eval]
  | add a b ha hb => simpa [termPoly, specialize, Term.eval] using congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simpa [termPoly, specialize, Term.eval] using congrArg₂ (· * ·) ha hb
  | neg a ha => simpa [termPoly, specialize, Term.eval] using congrArg Neg.neg ha

/-- Every coefficient polynomial can be written using the fixed term constructors. -/
private theorem exists_coeffTerm (p : Coeff) :
    ∃ t : Term, ∀ env, t.eval env = coeffEval env p := by
  induction p using MvPolynomial.induction_on with
  | C k => exact ⟨.const k, fun env => by simp [Term.eval, coeffEval]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨.add a b, fun env => by simp [Term.eval, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨.mul a (.var i), fun env => by simp [Term.eval, ha, coeffEval]⟩

private theorem qf_coeff_lt (p q : Coeff) :
    QFDefinable (fun env => coeffEval env p < coeffEval env q) := by
  obtain ⟨a, ha⟩ := exists_coeffTerm p
  obtain ⟨b, hb⟩ := exists_coeffTerm q
  exact ⟨.lt a b, trivial, fun env => by simp [Formula.Holds, ha, hb]⟩

private theorem qf_coeff_eq (p q : Coeff) :
    QFDefinable (fun env => coeffEval env p = coeffEval env q) := by
  obtain ⟨a, ha⟩ := exists_coeffTerm p
  obtain ⟨b, hb⟩ := exists_coeffTerm q
  exact ⟨.eq a b, trivial, fun env => by simp [Formula.Holds, ha, hb]⟩

private theorem qf_coeff_sign (p : Coeff) (s : SignType) :
    QFDefinable (fun env => SignType.sign (coeffEval env p) = s) := by
  cases s with
  | zero => exact (qf_coeff_eq p 0).congr fun env => by simp
  | neg => exact (qf_coeff_lt p 0).congr fun env => by simp [sign_eq_neg_one_iff]
  | pos => exact (qf_coeff_lt 0 p).congr fun env => by simp [sign_eq_one_iff]

private noncomputable def atomPolys : Formula → Finset ParamPoly
  | .lt a b => {termPoly a - termPoly b}
  | .eq a b => {termPoly a - termPoly b}
  | .fals => ∅
  | .imp φ ψ => atomPolys φ ∪ atomPolys ψ
  | .all φ => atomPolys φ

/-- Evaluate the Boolean part of a quantifier-free formula from polynomial signs. -/
private def signTruth (v : ParamPoly → SignType) : Formula → Prop
  | .lt a b => v (termPoly a - termPoly b) = -1
  | .eq a b => v (termPoly a - termPoly b) = 0
  | .fals => False
  | .imp φ ψ => signTruth v φ → signTruth v ψ
  | .all _ => False

private theorem signTruth_congr (φ : Formula) (hφ : φ.IsQF) (v w : ParamPoly → SignType)
    (h : ∀ p ∈ atomPolys φ, v p = w p) : signTruth v φ ↔ signTruth w φ := by
  induction φ with
  | lt a b => simp only [signTruth, h (termPoly a - termPoly b) (by simp [atomPolys])]
  | eq a b => simp only [signTruth, h (termPoly a - termPoly b) (by simp [atomPolys])]
  | fals => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hφ.1 (fun p hp => h p (Finset.mem_union_left _ hp)))
      (ihψ hφ.2 (fun p hp => h p (Finset.mem_union_right _ hp)))
  | all φ ih => exact hφ.elim

private theorem holds_iff_signTruth (φ : Formula) (hφ : φ.IsQF) (env : Env) (x : ℝ) :
    φ.Holds (cons x env) ↔
      signTruth (fun p => SignType.sign ((specialize env p).eval x)) φ := by
  induction φ with
  | lt a b =>
    simp only [Formula.Holds, signTruth, sign_eq_neg_one_iff]
    simp [specialize, ← eval_termPoly a env x, ← eval_termPoly b env x, sub_neg]
  | eq a b =>
    simp only [Formula.Holds, signTruth, sign_eq_zero_iff]
    simp [specialize, ← eval_termPoly a env x, ← eval_termPoly b env x, sub_eq_zero]
  | fals => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | all φ ih => exact hφ.elim

/-- The algebraic projection statement, separated from the formula syntax. -/
private def HasSignProjection : Prop :=
  ∀ (s : Finset ParamPoly) (v : s → SignType),
    QFDefinable (fun env => ∃ x : ℝ,
      ∀ p : s, SignType.sign ((specialize env p).eval x) = v p)

private theorem QFDefinable.constant (P : Prop) : QFDefinable (fun _ => P) := by
  classical
  by_cases h : P
  · exact QFDefinable.tru.congr fun _ => iff_of_true trivial h
  · exact QFDefinable.fals.congr fun _ => iff_of_false id h

/-- Finite sign projection supplies the missing one-variable elimination step. -/
private theorem eliminatesOne_of_signProjection (h : HasSignProjection) : EliminatesOne := by
  classical
  intro φ hφ
  let s := atomPolys φ
  let extend : (s → SignType) → ParamPoly → SignType :=
    fun v p => if hp : p ∈ s then v ⟨p, hp⟩ else 0
  have hd : QFDefinable (fun env => ∃ v : s → SignType,
      signTruth (extend v) φ ∧
        ∃ x : ℝ, ∀ p : s, SignType.sign ((specialize env p).eval x) = v p) :=
    QFDefinable.exists_finite _ fun v =>
      (QFDefinable.constant (signTruth (extend v) φ)).and (h s v)
  apply hd.congr
  intro env
  constructor
  · rintro ⟨v, hv, x, hx⟩
    refine ⟨x, (holds_iff_signTruth φ hφ env x).mpr ?_⟩
    apply (signTruth_congr φ hφ (extend v)
      (fun p => SignType.sign ((specialize env p).eval x)) ?_).mp hv
    intro p hp
    simpa [extend, show p ∈ s from hp] using (hx ⟨p, hp⟩).symm
  · rintro ⟨x, hx⟩
    let v : s → SignType := fun p => SignType.sign ((specialize env p).eval x)
    refine ⟨v, ?_, x, fun _ => rfl⟩
    apply (signTruth_congr φ hφ
      (fun p => SignType.sign ((specialize env p).eval x)) (extend v) ?_).mp
        ((holds_iff_signTruth φ hφ env x).mp hx)
    intro p hp
    simp [extend, v, show p ∈ s from hp]

/-- A function with finitely many values, each with a quantifier-free definable fiber. -/
private def FiniteQFMap {α : Type*} (f : Env → α) : Prop :=
  ∃ s : Finset α, (∀ env, f env ∈ s) ∧ ∀ a, QFDefinable (fun env => f env = a)

namespace FiniteQFMap

private theorem constant {α : Type*} (a : α) : FiniteQFMap (fun _ => a) := by
  classical
  exact ⟨{a}, fun _ => Finset.mem_singleton_self a,
    fun b => QFDefinable.constant (a = b)⟩

private theorem pred {α : Type*} {f : Env → α} (hf : FiniteQFMap f) (P : α → Prop) :
    QFDefinable (fun env => P (f env)) := by
  obtain ⟨s, hs, h⟩ := hf
  apply (QFDefinable.exists_finset s (fun a env => f env = a ∧ P a)
    (fun a _ => (h a).and (QFDefinable.constant (P a)))).congr
  intro env
  exact ⟨fun ⟨_, _, he, hp⟩ => he.symm ▸ hp, fun hp => ⟨f env, hs env, rfl, hp⟩⟩

private theorem map {α β : Type*} {f : Env → α} (hf : FiniteQFMap f) (g : α → β) :
    FiniteQFMap (fun env => g (f env)) := by
  classical
  have hpred := hf.pred
  obtain ⟨s, hs, _⟩ := hf
  exact ⟨s.image g, fun env => Finset.mem_image_of_mem g (hs env),
    fun b => hpred (fun a => g a = b)⟩

private theorem pair {α β : Type*} {f : Env → α} {g : Env → β}
    (hf : FiniteQFMap f) (hg : FiniteQFMap g) :
    FiniteQFMap (fun env => (f env, g env)) := by
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨s ×ˢ t, fun env => Finset.mem_product.mpr ⟨hs env, ht env⟩, ?_⟩
  rintro ⟨a, b⟩
  exact ((h a).and (k b)).congr fun _ => by simp

private theorem map₂ {α β γ : Type*} {f : Env → α} {g : Env → β}
    (hf : FiniteQFMap f) (hg : FiniteQFMap g) (k : α → β → γ) :
    FiniteQFMap (fun env => k (f env) (g env)) :=
  (hf.pair hg).map (fun a => k a.1 a.2)

private theorem congr {α : Type*} {f g : Env → α} (hf : FiniteQFMap f)
    (h : ∀ env, f env = g env) : FiniteQFMap g := by
  simpa only [show f = g from funext h] using hf

private theorem ite {α : Type*} (P : Env → Prop) [DecidablePred P] (hP : QFDefinable P)
    {f g : Env → α} (hf : FiniteQFMap f) (hg : FiniteQFMap g) :
    FiniteQFMap (fun env => if P env then f env else g env) := by
  classical
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro env
    dsimp only
    split_ifs
    · exact Finset.mem_union_left _ (hs env)
    · exact Finset.mem_union_right _ (ht env)
  · intro a
    exact ((hP.and (h a)).or (hP.not.and (k a))).congr
      (fun env => by by_cases he : P env <;> simp [he])

end FiniteQFMap

/-- A signed sum over the distinct real roots of the first polynomial. -/
private noncomputable def rootQuery (p q : ParamPoly) (env : Env) : ℚ :=
  ∑ x ∈ (specialize env p).roots.toFinset,
    (SignType.sign ((specialize env q).eval x) : ℚ)

/-- A finite list of sign requirements. -/
private abbrev SignConditions := List (ParamPoly × SignType)

private def meets (cs : SignConditions) (env : Env) (x : ℝ) : Prop :=
  ∀ c ∈ cs, SignType.sign ((specialize env c.1).eval x) = c.2

/-- A signed sum with additional sign requirements imposed at the roots. -/
private noncomputable def constrainedQuery (p : ParamPoly) (cs : SignConditions) (q : ParamPoly)
    (env : Env) : ℚ := by
  classical
  exact ∑ x ∈ (specialize env p).roots.toFinset,
    if meets cs env x then (SignType.sign ((specialize env q).eval x) : ℚ) else 0

private def weight₀ (s : SignType) : ℚ := if s = 0 then 1 else 0

private def weight₁ (s : SignType) : ℚ := (s : ℚ) / 2

private def weight₂ (s : SignType) : ℚ := if s = 0 then -1 else 1 / 2

/-- Interpolation of a sign indicator on the three-point set `{-1, 0, 1}`. -/
private theorem sign_indicator (s t : SignType) :
    (if t = s then (1 : ℚ) else 0) =
      weight₀ s + weight₁ s * (t : ℚ) + weight₂ s * (t : ℚ) ^ 2 := by
  cases s <;> cases t <;> norm_num [weight₀, weight₁, weight₂]

private theorem weighted_sign_indicator (s t : SignType) (z : ℚ) :
    (if t = s then z else 0) =
      weight₀ s * z + weight₁ s * (z * (t : ℚ)) + weight₂ s * (z * (t : ℚ) ^ 2) := by
  calc
    _ = (if t = s then (1 : ℚ) else 0) * z := by split_ifs <;> simp
    _ = _ := by rw [sign_indicator]; ring

private theorem constrainedQuery_nil (p q : ParamPoly) :
    constrainedQuery p [] q = rootQuery p q := by
  funext env
  simp [constrainedQuery, rootQuery, meets]

/-- A new sign constraint is reduced to three queries with one fewer constraint. -/
private theorem constrainedQuery_cons (p a q : ParamPoly) (s : SignType) (cs : SignConditions)
    (env : Env) :
    constrainedQuery p ((a, s) :: cs) q env =
      weight₀ s * constrainedQuery p cs q env +
      weight₁ s * constrainedQuery p cs (q * a) env +
      weight₂ s * constrainedQuery p cs (q * a ^ 2) env := by
  classical
  simp only [constrainedQuery, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hm : meets ((a, s) :: cs) env x ↔
      SignType.sign ((specialize env a).eval x) = s ∧ meets cs env x := by
    simp [meets]
  by_cases hc : meets cs env x
  · simp only [hm, hc, and_true, ite_true]
    simp only [specialize, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
      Polynomial.eval_pow, sign_mul, sign_pow, SignType.coe_mul, SignType.coe_pow]
    exact weighted_sign_indicator s _ _
  · simp [hm, hc]

/-- Each signed root query has finite range and quantifier-free level sets. -/
private def HasRootQueries : Prop :=
  ∀ p q : ParamPoly, FiniteQFMap (rootQuery p q)

private theorem finiteQF_constrainedQuery (h : HasRootQueries) (p : ParamPoly)
    (cs : SignConditions) (q : ParamPoly) : FiniteQFMap (constrainedQuery p cs q) := by
  induction cs generalizing q with
  | nil => simpa only [constrainedQuery_nil] using h p q
  | cons c cs ih =>
    obtain ⟨a, s⟩ := c
    have hf := ((ih q).pair ((ih (q * a)).pair (ih (q * a ^ 2)))).map
      (fun v => weight₀ s * v.1 + weight₁ s * v.2.1 + weight₂ s * v.2.2)
    exact hf.congr fun env => (constrainedQuery_cons p a q s cs env).symm

private theorem constrainedQuery_one_pos_iff (p : ParamPoly) (cs : SignConditions) (env : Env) :
    0 < constrainedQuery p cs 1 env ↔
      ∃ x ∈ (specialize env p).roots.toFinset, meets cs env x := by
  classical
  simp only [constrainedQuery, specialize, Polynomial.map_one, Polynomial.eval_one,
    sign_one, SignType.coe_one]
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => by split_ifs <;> norm_num)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  split_ifs <;> simp_all

/-- All simultaneous sign requirements at real roots follow from signed root queries. -/
private theorem qf_exists_root_meets (h : HasRootQueries) (p : ParamPoly) (cs : SignConditions) :
    QFDefinable (fun env =>
      ∃ x ∈ (specialize env p).roots.toFinset, meets cs env x) :=
  ((finiteQF_constrainedQuery h p cs 1).pred (0 < ·)).congr
    (constrainedQuery_one_pos_iff p cs)

private theorem qf_specialize_natDegree_le (p : ParamPoly) (n : ℕ) :
    QFDefinable (fun env => (specialize env p).natDegree ≤ n) := by
  apply (QFDefinable.forall_finset (p.support.filter (n < ·))
    (fun i env => coeffEval env (p.coeff i) = 0)
    (fun i _ => (qf_coeff_eq (p.coeff i) 0).congr (fun _ => by simp))).congr
  intro env
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i hi
    simp only [specialize, coeff_map]
    by_cases his : i ∈ p.support
    · exact h i (Finset.mem_filter.mpr ⟨his, hi⟩)
    · rw [mem_support_iff, not_not] at his
      simp [his]
  · intro h i hi
    simpa [specialize] using h i (Finset.mem_filter.mp hi).2

private theorem qf_specialize_natDegree_eq (p : ParamPoly) (n : ℕ) :
    QFDefinable (fun env => (specialize env p).natDegree = n) := by
  cases n with
  | zero => exact (qf_specialize_natDegree_le p 0).congr (fun _ => by omega)
  | succ n =>
    exact ((qf_specialize_natDegree_le p (n + 1)).and
      (qf_specialize_natDegree_le p n).not).congr (fun _ => by omega)

private theorem finiteQF_coeffSign (p : Coeff) :
    FiniteQFMap (fun env => SignType.sign (coeffEval env p)) := by
  exact ⟨Finset.univ, fun _ => Finset.mem_univ _, qf_coeff_sign p⟩

private noncomputable def jumpValue (p : ParamPoly) (env : Env) : ℚ :=
  if Odd (specialize env p).natDegree then (SignType.sign (specialize env p).leadingCoeff : ℚ)
  else 0

private theorem qf_jumpValue (p : ParamPoly) (r : ℚ) :
    QFDefinable (fun env => jumpValue p env = r) := by
  have hval (n : ℕ) : QFDefinable (fun env =>
      (if Odd n then (SignType.sign (coeffEval env (p.coeff n)) : ℚ) else 0) = r) := by
    by_cases hn : Odd n
    · exact ((finiteQF_coeffSign (p.coeff n)).pred (fun s => (s : ℚ) = r)).congr
        (fun _ => by simp [hn])
    · exact (QFDefinable.constant ((0 : ℚ) = r)).congr (fun _ => by simp [hn])
  apply (QFDefinable.exists_finset (Finset.range (p.natDegree + 1))
    (fun n env => (specialize env p).natDegree = n ∧
      (if Odd n then (SignType.sign (coeffEval env (p.coeff n)) : ℚ) else 0) = r)
    (fun n _ => (qf_specialize_natDegree_eq p n).and (hval n))).congr
  intro env
  have hlc : (specialize env p).leadingCoeff =
      coeffEval env (p.coeff (specialize env p).natDegree) := by
    simp only [leadingCoeff, specialize, coeff_map]
  constructor
  · rintro ⟨n, _, hn, hv⟩
    subst n
    simpa only [jumpValue, hlc] using hv
  · intro hv
    refine ⟨(specialize env p).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, ?_⟩
    simpa only [jumpValue, hlc] using hv

private theorem finiteQF_jumpValue (p : ParamPoly) : FiniteQFMap (jumpValue p) := by
  classical
  refine ⟨Finset.univ.image (fun s : SignType => (s : ℚ)), ?_, qf_jumpValue p⟩
  intro env
  unfold jumpValue
  split_ifs
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

/-- Pseudo-division with an even power of the leading coefficient. After specialization
at a nonzero leading coefficient, the multiplier is strictly positive. -/
private theorem exists_even_pseudo_remainder (p q : ParamPoly) (hpd : 0 < p.natDegree) :
    ∃ (k : ℕ) (s r : ParamPoly),
      C (p.leadingCoeff ^ (2 * k)) * q = p * s + r ∧ r.natDegree < p.natDegree := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpd
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  induction q using Polynomial.degree_lt_wf.induction with
  | h q ih =>
    by_cases hq : q = 0
    · exact ⟨0, 0, 0, by simp [hq], by simpa using hpd⟩
    by_cases hlow : q.natDegree < p.natDegree
    · exact ⟨0, 0, q, by simp, hlow⟩
    have hqc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    let a : ParamPoly := C q.leadingCoeff * X ^ (q.natDegree - p.natDegree)
    let u : ParamPoly := C p.leadingCoeff * q
    let v : ParamPoly := a * p
    let t : ParamPoly := u - v
    have ha : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr hqc) (pow_ne_zero _ X_ne_zero)
    have hu : u ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hq
    have hv : v ≠ 0 := mul_ne_zero ha hp
    have hnu : u.natDegree = q.natDegree := by
      dsimp [u]
      rw [natDegree_mul (C_ne_zero.mpr hc) hq, natDegree_C, zero_add]
    have hnv : v.natDegree = q.natDegree := by
      dsimp [v]
      rw [natDegree_mul ha hp]
      dsimp [a]
      rw [natDegree_C_mul_X_pow _ _ hqc]
      omega
    have hdu : u.degree = q.degree := by
      rw [degree_eq_natDegree hu, degree_eq_natDegree hq, hnu]
    have hdv : v.degree = q.degree := by
      rw [degree_eq_natDegree hv, degree_eq_natDegree hq, hnv]
    have hlc : u.leadingCoeff = v.leadingCoeff := by
      change (C p.leadingCoeff * q).leadingCoeff =
        ((C q.leadingCoeff * X ^ (q.natDegree - p.natDegree)) * p).leadingCoeff
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C_mul_X_pow]
      exact mul_comm _ _
    have ht : t.degree < q.degree :=
      (degree_sub_lt_left (hdu.trans hdv.symm) hu hlc).trans_eq hdu
    obtain ⟨k, s, r, hid, hr⟩ := ih t ht
    refine ⟨k + 1, C (p.leadingCoeff ^ (2 * k + 1)) * a + C p.leadingCoeff * s,
      C p.leadingCoeff * r, ?_, ?_⟩
    · dsimp [t, u, v] at hid
      simp only [Nat.mul_add, Nat.mul_one, map_pow, map_mul, pow_add, pow_one, pow_two] at hid ⊢
      linear_combination C p.leadingCoeff * hid
    · have hle : (C p.leadingCoeff * r).natDegree ≤ (C p.leadingCoeff).natDegree + r.natDegree :=
        natDegree_mul_le
      simp only [natDegree_C, zero_add] at hle
      exact hle.trans_lt hr

/-- A symbolic signed-remainder argument: every Cauchy index has definable fibers. -/
private theorem finiteQF_cauchyIndex (p q : ParamPoly) :
    FiniteQFMap (fun env => cauchyIndex (specialize env p) (specialize env q)) := by
  classical
  by_cases hd : p.natDegree = 0
  · apply (FiniteQFMap.constant (0 : ℚ)).congr
    intro env
    have hreal : (specialize env p).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact natDegree_map_le.trans hd.le
    exact (cauchyIndex_of_natDegree_zero hreal (specialize env q)).symm
  have hpd : 0 < p.natDegree := Nat.pos_of_ne_zero hd
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpd
  have hedeg : p.eraseLead.natDegree < p.natDegree := by
    by_cases he : p.eraseLead = 0
    · simpa [he] using hpd
    · exact (natDegree_lt_natDegree_iff he).mpr (p.degree_eraseLead_lt hp)
  obtain ⟨k, s, r, hdiv, hrdeg⟩ := exists_even_pseudo_remainder p q hpd
  have hz := finiteQF_cauchyIndex p.eraseLead q
  have hn := (finiteQF_jumpValue (p * r)).map₂ (finiteQF_cauchyIndex r p) (· - ·)
  have htest : QFDefinable (fun env => coeffEval env p.leadingCoeff = 0) :=
    (qf_coeff_eq p.leadingCoeff 0).congr (fun _ => by simp)
  apply (FiniteQFMap.ite (fun env => coeffEval env p.leadingCoeff = 0) htest hz hn).congr
  intro env
  split_ifs with hc
  · have he : specialize env p.eraseLead = specialize env p := by
      have hh := congrArg (specialize env) p.eraseLead_add_C_mul_X_pow
      simpa only [specialize, Polynomial.map_add, Polynomial.map_mul, map_C, hc,
        C_0, zero_mul, add_zero] using hh
    rw [he]
  · have hpos : 0 < coeffEval env p.leadingCoeff ^ (2 * k) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero hc) k
    have hdiv' : C (coeffEval env p.leadingCoeff ^ (2 * k)) * specialize env q =
        specialize env p * specialize env s + specialize env r := by
      have hh := congrArg (specialize env) hdiv
      simpa [specialize] using hh
    have hrem : cauchyIndex (specialize env p) (specialize env q) =
        cauchyIndex (specialize env p) (specialize env r) := by
      calc
        _ = cauchyIndex (specialize env p)
            (C (coeffEval env p.leadingCoeff ^ (2 * k)) * specialize env q) :=
          (cauchyIndex_C_mul_pos _ _ hpos).symm
        _ = cauchyIndex (specialize env p)
            (specialize env p * specialize env s + specialize env r) := by rw [hdiv']
        _ = cauchyIndex (specialize env p) (specialize env r) := by
          rw [add_comm, cauchyIndex_add_mul]
    have hmul : specialize env (p * r) = specialize env p * specialize env r := by
      simp [specialize]
    have hrec : cauchyIndex (specialize env p) (specialize env r) +
        cauchyIndex (specialize env r) (specialize env p) = jumpValue (p * r) env := by
      simpa only [jumpValue, hmul] using cauchyIndex_add_swap (specialize env p) (specialize env r)
    linarith
termination_by p.natDegree
decreasing_by all_goals assumption

/-- Signed root queries are finite functions whose fibers have quantifier-free formulas. -/
private theorem hasRootQueries : HasRootQueries := by
  intro p q
  apply (finiteQF_cauchyIndex p (p.derivative * q)).congr
  intro env
  simpa only [rootQuery, specialize, Polynomial.map_mul, derivative_map] using
    cauchyIndex_derivative_mul (specialize env p) (specialize env q)

open Filter Set
open scoped Topology

/-- A positive objective vanishing on the walls of a sign region has a stationary sample
inside that region, provided the objective tends to zero at infinity. -/
private theorem exists_same_sign_isLocalMax {ι : Type*} [Finite ι]
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (f : ℝ → ℝ) (hf : Continuous f) (hlim : Tendsto f (cocompact ℝ) (𝓝 0))
    (hzero : ∀ y, (∃ i, g i y = 0) → f y = 0)
    (x : ℝ) (hx : ∀ i, g i x ≠ 0) (hfx : 0 < f x) :
    ∃ y, (∀ i, SignType.sign (g i y) = SignType.sign (g i x)) ∧ IsLocalMax f y := by
  let S : Set ℝ := {y | ∀ i, 0 < g i x * g i y}
  let T : Set ℝ := {y | ∀ i, 0 ≤ g i x * g i y}
  have hopen : IsOpen S := by
    simp only [S, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((hg i).const_mul _)
  have hclosed : IsClosed T := by
    simp only [T, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((hg i).const_mul _)
  have hxT : x ∈ T := fun i => mul_self_nonneg _
  have hevent : ∀ᶠ y in cocompact ℝ ⊓ 𝓟 T, f y ≤ f x :=
    ((hlim.eventually (gt_mem_nhds hfx)).mono (fun _ hy => hy.le)).filter_mono inf_le_left
  obtain ⟨y, hyT, hmax⟩ := hf.continuousOn.exists_isMaxOn' hclosed hxT hevent
  have hfy : 0 < f y := hfx.trans_le (hmax hxT)
  have hyS : y ∈ S := by
    intro i
    apply lt_of_le_of_ne (hyT i)
    intro heq
    have hiy : g i y = 0 := (mul_eq_zero.mp heq.symm).resolve_left (hx i)
    exact hfy.ne' (hzero y ⟨i, hiy⟩)
  refine ⟨y, ?_, hmax.isLocalMax ?_⟩
  · intro i
    rcases mul_pos_iff.mp (hyS i) with hpos | hneg
    · rw [sign_pos hpos.1, sign_pos hpos.2]
    · rw [sign_neg hneg.1, sign_neg hneg.2]
  · exact mem_of_superset (hopen.mem_nhds hyS) (fun z hz i => (hz i).le)

/-- The nonnegative function $p(x)^2/(1+x^2)^N$ has the same zeros as $p$.
If `p ≠ 0` and `p.natDegree < N`, it tends to zero as $|x|$ tends to infinity. -/
private noncomputable def normalizedSquare (p : ℝ[X]) (N : ℕ) : ℝ → ℝ :=
  fun x => p.eval x ^ 2 / (x ^ 2 + 1) ^ N

private theorem continuous_normalizedSquare (p : ℝ[X]) (N : ℕ) :
    Continuous (normalizedSquare p N) := by
  exact (p.differentiable.continuous.pow 2).div
    (((continuous_id.pow 2).add continuous_const).pow N)
    (fun x => pow_ne_zero N (by positivity))

private theorem normalizedSquare_pos {p : ℝ[X]} {N : ℕ} {x : ℝ} (hx : p.eval x ≠ 0) :
    0 < normalizedSquare p N x := by
  exact div_pos (sq_pos_of_ne_zero hx) (pow_pos (by positivity) _)

private theorem tendsto_normalizedSquare {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : Tendsto (normalizedSquare p N) (cocompact ℝ) (𝓝 0) := by
  have hdeg : (p ^ 2).degree < ((X ^ 2 + C 1 : ℝ[X]) ^ N).degree := by
    rw [← natDegree_lt_natDegree_iff (pow_ne_zero 2 hp), natDegree_pow,
      natDegree_pow, natDegree_X_pow_add_C]
    omega
  have he : (fun x : ℝ => (p ^ 2).eval x / (((X ^ 2 + C 1 : ℝ[X]) ^ N).eval x)) =
      normalizedSquare p N := by
    funext x
    simp [normalizedSquare]
  rw [← he, cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · exact (p ^ 2).div_tendsto_atBot_zero_of_degree_lt hdeg
  · exact (p ^ 2).div_tendsto_atTop_zero_of_degree_lt hdeg

/-- The factor $(1+x^2)p′(x) - Nx p(x)$ that remains after extracting $2p(x)$ from the
numerator of the derivative of $p(x)^2/(1+x^2)^N$, with denominator $(1+x^2)^{N+1}$. -/
private noncomputable def criticalPoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  (X ^ 2 + 1) * p.derivative - C (N : ℝ) * (X * p)

private theorem coeff_criticalPoly (p : ℝ[X]) (N : ℕ) :
    (criticalPoly p N).coeff (p.natDegree + 1) =
      ((p.natDegree : ℝ) - N) * p.leadingCoeff := by
  have hz : p.derivative.coeff (p.natDegree + 1) = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  simp only [criticalPoly, add_mul, one_mul, coeff_sub, coeff_add, coeff_C_mul,
    coeff_X_mul, hz, add_zero]
  cases hn : p.natDegree with
  | zero =>
    simp [coeff_X_pow_mul', ← coeff_natDegree, hn]
  | succ n =>
    rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul, coeff_derivative]
    rw [← coeff_natDegree, hn]
    push_cast
    ring

private theorem criticalPoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : criticalPoly p N ≠ 0 := by
  intro hz
  have hcoef := coeff_criticalPoly p N
  rw [hz, coeff_zero] at hcoef
  have hn : (p.natDegree : ℝ) - N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne)
  exact mul_ne_zero hn (leadingCoeff_ne_zero.mpr hp) hcoef.symm

private theorem eval_mul_criticalPoly_eq_zero {p : ℝ[X]} {N : ℕ} {x : ℝ}
    (hx : IsLocalMax (normalizedSquare p (N + 1)) x) :
    (p * criticalPoly p (N + 1)).eval x = 0 := by
  have hb : x ^ 2 + 1 ≠ 0 := by positivity
  have hb' := ((hasDerivAt_id x).pow 2).add_const (1 : ℝ)
  have hd := ((p.hasDerivAt x).pow 2).div (hb'.pow (N + 1)) (pow_ne_zero _ hb)
  have he : ((fun y : ℝ => p.eval y) ^ 2 /
      (fun y : ℝ => ((id : ℝ → ℝ) ^ 2) y + 1) ^ (N + 1)) =
        normalizedSquare p (N + 1) := by
    funext y
    simp [normalizedSquare]
  rw [he] at hd
  have hz := hx.deriv_eq_zero
  rw [hd.deriv] at hz
  have hz' := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (pow_ne_zero _ hb))
  have hf : (2 * (x ^ 2 + 1) ^ N) * (p * criticalPoly p (N + 1)).eval x = 0 := by
    simp only [criticalPoly, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C]
    simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.reduceSub, pow_one, mul_one] at hz'
    rw [pow_succ (x ^ 2 + 1) N] at hz'
    convert hz' using 1
    ring
  exact (mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero N hb))

/-- For a finite family of nonzero real polynomials with product `p`, if `p.natDegree ≤ N`,
the real roots of `p * criticalPoly p (N + 1)` realize every sign vector attained by the family. -/
private noncomputable def samplePoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  p * criticalPoly p (N + 1)

private theorem samplePoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) : samplePoly p N ≠ 0 :=
  mul_ne_zero hp (criticalPoly_ne_zero hp (by omega))

private theorem exists_root_same_sign {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (hp : ∀ i, p i ≠ 0) (N : ℕ) (hN : (∏ i, p i).natDegree ≤ N) (x : ℝ) :
    ∃ y ∈ (samplePoly (∏ i, p i) N).roots.toFinset,
      ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x) := by
  classical
  let P := ∏ i, p i
  change P.natDegree ≤ N at hN
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hsample : samplePoly P N ≠ 0 := samplePoly_ne_zero hP hN
  have hzero : ∀ y, (∃ i, (p i).eval y = 0) → normalizedSquare P (N + 1) y = 0 := by
    rintro y ⟨i, hi⟩
    have hy : P.eval y = 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [normalizedSquare, hy]
  by_cases hx : ∃ i, (p i).eval x = 0
  · obtain ⟨i, hi⟩ := hx
    refine ⟨x, ?_, fun _ => rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    rw [IsRoot, samplePoly, eval_mul]
    apply mul_eq_zero.mpr ∘ Or.inl
    simp only [P, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · have hx' : ∀ i, (p i).eval x ≠ 0 := by simpa using hx
    have hPx : P.eval x ≠ 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx' i)
    obtain ⟨y, hy, hmax⟩ := exists_same_sign_isLocalMax (fun i => (p i).eval)
      (fun i => (p i).differentiable.continuous) (normalizedSquare P (N + 1))
      (continuous_normalizedSquare P (N + 1))
      (tendsto_normalizedSquare hP (by omega)) hzero x hx' (normalizedSquare_pos hPx)
    refine ⟨y, ?_, hy⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    exact eval_mul_criticalPoly_eq_zero hmax

private noncomputable def conditionsOf (s : Finset ParamPoly) (v : s → SignType) : SignConditions :=
  s.attach.toList.map (fun p => (p.1, v p))

private theorem meets_conditionsOf (s : Finset ParamPoly) (v : s → SignType) (env : Env) (x : ℝ) :
    meets (conditionsOf s v) env x ↔
      ∀ p : s, SignType.sign ((specialize env p).eval x) = v p := by
  constructor
  · intro h p
    apply h (p.1, v p)
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩
  · intro h c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact h p

private noncomputable def familyProduct (s : Finset ParamPoly) : ParamPoly := ∏ p ∈ s, p

/-- A uniform sampling polynomial, using the symbolic degree as an upper bound. -/
private noncomputable def parameterSample (s : Finset ParamPoly) : ParamPoly :=
  let p := familyProduct s
  p * ((X ^ 2 + 1) * p.derivative - C (p.natDegree + 1 : Coeff) * (X * p))

private theorem specialize_familyProduct (s : Finset ParamPoly) (env : Env) :
    specialize env (familyProduct s) = ∏ p : s, specialize env p := by
  rw [Finset.prod_coe_sort]
  exact Polynomial.map_prod (coeffEval env) (fun p => p) s

private theorem specialize_parameterSample (s : Finset ParamPoly) (env : Env) :
    specialize env (parameterSample s) =
      samplePoly (specialize env (familyProduct s)) (familyProduct s).natDegree := by
  simp [parameterSample, samplePoly, criticalPoly, specialize, derivative_map]

/-- A finite union over subsets handles coefficients that specialize to zero. -/
private theorem signProjection_of_rootQueries (h : HasRootQueries) : HasSignProjection := by
  classical
  intro s v
  have hd : QFDefinable (fun env => ∃ t ∈ s.powerset,
      ∃ x ∈ (specialize env (parameterSample t)).roots.toFinset,
        ∀ p : s, SignType.sign ((specialize env p).eval x) = v p) := by
    apply QFDefinable.exists_finset
    intro t _
    exact (qf_exists_root_meets h (parameterSample t) (conditionsOf s v)).congr
      (fun env => by simp only [meets_conditionsOf])
  apply hd.congr
  intro env
  constructor
  · rintro ⟨t, _, x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    let t := s.filter (fun p => specialize env p ≠ 0)
    have hts : t ⊆ s := Finset.filter_subset _ _
    have ht : ∀ p : t, specialize env p ≠ 0 := fun p =>
      (Finset.mem_filter.mp p.2).2
    have hdegree : (∏ p : t, specialize env p).natDegree ≤ (familyProduct t).natDegree := by
      rw [← specialize_familyProduct]
      exact natDegree_map_le
    obtain ⟨y, hy, hsign⟩ := exists_root_same_sign (fun p : t => specialize env p)
      ht (familyProduct t).natDegree hdegree x
    refine ⟨t, Finset.mem_powerset.mpr hts, y, ?_, ?_⟩
    · simpa only [specialize_parameterSample, specialize_familyProduct] using hy
    · intro p
      by_cases hp : p.1 ∈ t
      · exact (hsign ⟨p, hp⟩).trans (hx p)
      · have hz : specialize env p = 0 := by
          by_contra hn
          exact hp (Finset.mem_filter.mpr ⟨p.2, hn⟩)
        simpa only [hz, eval_zero, sign_zero] using hx p

private theorem represents (φ : Formula) : QFDefinable φ.Holds :=
  definable_of_eliminatesOne
    (eliminatesOne_of_signProjection (signProjection_of_rootQueries hasRootQueries)) φ

/--
**Quantifier elimination over the reals.** Quantifier elimination is a map sending each formula
$\varphi$ of the language of ordered rings to a formula $\operatorname{qe}(\varphi)$, subject to
two requirements: $\operatorname{qe}(\varphi)$ is quantifier free, and for every environment
$e : \mathbb{N} \to \mathbb{R}$ assigning a real number to each variable,
$\operatorname{qe}(\varphi)$ holds in $\mathbb{R}$ under $e$ if and only if $\varphi$ does.

The formula $\operatorname{qe}(\varphi)$ may mention additional variables, but only vacuously.

Source: Tarski, 'A Decision Method for Elementary Algebra and Geometry' (1951); Collins, 'Quantifier
elimination for real closed fields by cylindrical algebraic decomposition' (1975); Mahboubi,
'Programming and certifying a CAD algorithm in the Coq system' (2006); Cohen and Mahboubi, 'Formal
proofs in real algebraic geometry: from ordered fields to quantifier elimination' (2012). Via
leanprover/lean-eval@38361be, problem `rcf_quantifier_elimination`.
-/
public noncomputable def qe (φ : Formula) : Formula :=
  Classical.choose (represents φ)

/--
**Quantifier elimination yields quantifier-free formulas.** Let $\mathrm{qe}$ be the quantifier
elimination map on formulas. For every formula $\varphi$, the formula $\mathrm{qe}(\varphi)$ is
quantifier free.

Source: Tarski, 'A Decision Method for Elementary Algebra and Geometry' (1951); Collins,
'Quantifier elimination for real closed fields by cylindrical algebraic decomposition' (1975);
Mahboubi, 'Programming and certifying a CAD algorithm in the Coq system' (2006); Cohen and Mahboubi,
'Formal proofs in real algebraic geometry: from ordered fields to quantifier elimination' (2012).
Via leanprover/lean-eval@38361be, problem `rcf_quantifier_elimination`.
-/
public theorem isQF_qe (φ : Formula) : (qe φ).IsQF :=
  (Classical.choose_spec (represents φ)).1

/--
**Quantifier elimination preserves truth.** Let $\mathrm{qe}$ be the quantifier elimination map
on formulas. For every formula $\varphi$ and every environment $e : \mathbb{N} \to \mathbb{R}$,
the formula $\mathrm{qe}(\varphi)$ holds in $\mathbb{R}$ under $e$ if and only if $\varphi$ holds
in $\mathbb{R}$ under $e$.

Together with the statement that $\mathrm{qe}(\varphi)$ is always quantifier free, this is
Tarski's quantifier elimination theorem, stated for $\mathbb{R}$.

Source: Tarski, 'A Decision Method for Elementary Algebra and Geometry' (1951); Collins,
'Quantifier elimination for real closed fields by cylindrical algebraic decomposition' (1975);
Mahboubi, 'Programming and certifying a CAD algorithm in the Coq system' (2006); Cohen and Mahboubi,
'Formal proofs in real algebraic geometry: from ordered fields to quantifier elimination' (2012).
Via leanprover/lean-eval@38361be, problem `rcf_quantifier_elimination`.
-/
public theorem holds_qe (φ : Formula) (env : Nat → ℝ) :
    (qe φ).Holds env ↔ φ.Holds env :=
  (Classical.choose_spec (represents φ)).2 env

end ProgramVerification.RealClosedFieldQE
end MathlibExt.TheoryOfComputation.RealClosedFieldQEWanted
