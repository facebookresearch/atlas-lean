/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import MathlibExt.Logic.PolynomialTermination

/-!
# Tests for linear and polynomial termination definitions

Covers degenerate encodings (empty signatures, empty rule lists, malformed token lists, variable
left-hand sides, fresh right-hand-side variables), postfix round-trips preserving argument order,
consistency of linear and polynomial interpretations over `ℕ`, negative integer coefficients such
as $2x^2 - x + 1$, rejection of $2x^2 - 3x + 2$ by `PolynomialInterpretationNat.strict_mono`,
concrete $\delta$-monotone polynomial interpretations over `ℚ` and `ℝ` including $x^2 - x + 1$
(and $x^2 - x + 3$ orienting `g(x) → s(x)`) at step $\delta = 2$ which satisfy the $\delta$-step
condition without ordinary weak monotonicity, and rejection of a non-terminating loop rule `c → c`.
-/

@[expose] public section

namespace MathlibExtTest.Logic.PolynomialTermination

open FirstOrder FirstOrder.Language MathlibExt.Logic.PolynomialTermination

-- Empty signature and empty rule list: valid, and linearly/polynomially terminating over `ℕ`,
-- `ℚ`, and `ℝ`.
private def emptyTRS : EncodedTRS := ⟨[], []⟩

private theorem emptyTRS_ruleSet : emptyTRS.ruleSet = ∅ := by
  ext p
  change p ∈ ([] : List _) ↔ p ∈ (∅ : Set _)
  simp

example : emptyTRS.IsValid := by
  refine ⟨rfl, fun l r h => ?_⟩
  rw [emptyTRS_ruleSet] at h
  exact absurd h (Set.notMem_empty _)

example : LinearTerminatingNat emptyTRS.ruleSet := by
  refine ⟨⟨fun _ => 0, fun _ _ => 1, fun _ _ => le_rfl⟩, fun l r h => ?_⟩
  rw [emptyTRS_ruleSet] at h
  exact absurd h (Set.notMem_empty _)

example : PolyTerminatingNat emptyTRS.ruleSet := by
  refine ⟨⟨fun _ => 0, fun f => Fin.elim0 f.1, fun f => Fin.elim0 f.1⟩, fun l r h => ?_⟩
  rw [emptyTRS_ruleSet] at h
  exact absurd h (Set.notMem_empty _)

example : PolyTerminatingOver ℚ emptyTRS.ruleSet := by
  refine ⟨⟨1, one_pos, fun _ => 0, fun f => Fin.elim0 f.1, fun f => Fin.elim0 f.1⟩,
    fun l r h => ?_⟩
  rw [emptyTRS_ruleSet] at h
  exact absurd h (Set.notMem_empty _)

example : PolyTerminatingOver ℝ emptyTRS.ruleSet := by
  refine ⟨⟨1, one_pos, fun _ => 0, fun f => Fin.elim0 f.1, fun f => Fin.elim0 f.1⟩,
    fun l r h => ?_⟩
  rw [emptyTRS_ruleSet] at h
  exact absurd h (Set.notMem_empty _)

-- Malformed encodings are rejected by `decodeTerm` and `EncodedTRS.IsValid`.
example : decodeTerm [0, 2] [] = none := rfl
example : decodeTerm [0, 2] [.inr 2] = none := rfl
example : decodeTerm [0, 2] [.inl 0, .inr 1] = none := rfl
example : decodeTerm [0, 2] [.inl 0, .inl 1] = none := rfl

example : ¬ (⟨[], [([.inr 0], [.inr 0])]⟩ : EncodedTRS).IsValid := by
  intro h
  simp [EncodedTRS.IsValid, EncodedTRS.decodeRules, decodeTerm, decodeTermStep] at h

-- A rule with a variable left-hand side (`x → x`) is invalid.
example : ¬ (⟨[], [([.inl 0], [.inl 0])]⟩ : EncodedTRS).IsValid := by
  intro h
  have hmem : (Term.var 0, Term.var 0) ∈
      (⟨[], [([.inl 0], [.inl 0])]⟩ : EncodedTRS).ruleSet := by
    simp [EncodedTRS.ruleSet, EncodedTRS.decodeRules, decodeTerm, decodeTermStep]
  exact (h.2 _ _ hmem).1 0 rfl

-- Helper nullary term `c` over signature `[0]`.
private def cTerm : (sigLanguage [0]).Term ℕ :=
  Term.func (⟨⟨0, by decide⟩, rfl⟩ : (sigLanguage [0]).Functions 0) Fin.elim0

private theorem decodeTerm_cTerm : decodeTerm [0] [.inr 0] = some cTerm := by
  have h : encodeTerm cTerm = [.inr 0] := rfl
  rw [← h]
  exact decodeTerm_encodeTerm cTerm

-- A rule introducing a new variable on the right-hand side (`c → x`) is invalid.
example : ¬ (⟨[0], [([.inr 0], [.inl 0])]⟩ : EncodedTRS).IsValid := by
  intro h
  have hr : decodeTerm [0] [.inl 0] = some (Term.var (L := sigLanguage [0]) 0) := rfl
  have hrules : (⟨[0], [([.inr 0], [.inl 0])]⟩ : EncodedTRS).decodeRules =
      some [(cTerm, Term.var 0)] := by
    simp [EncodedTRS.decodeRules, decodeTerm_cTerm, hr]
  have hmem : (cTerm, Term.var 0) ∈ (⟨[0], [([.inr 0], [.inl 0])]⟩ : EncodedTRS).ruleSet := by
    rw [EncodedTRS.ruleSet, hrules]
    exact List.mem_singleton_self _
  have hsub := (h.2 _ _ hmem).2
  have h0 : (0 : ℕ) ∈ (Term.var (L := sigLanguage [0]) 0).varFinset := by simp
  have hcontr := hsub h0
  simp [cTerm, Term.varFinset] at hcontr

-- Postfix round-trip preserves argument order for a binary symbol `a(x₀, x₁)`.
example :
    let arities : List ℕ := [0, 2]
    let f : (sigLanguage arities).Functions 2 := ⟨⟨1, by decide⟩, rfl⟩
    let t : (sigLanguage arities).Term ℕ := Term.func f ![Term.var 0, Term.var 1]
    encodeTerm t = [.inl 0, .inl 1, .inr 1] ∧ decodeTerm arities (encodeTerm t) = some t := by
  refine ⟨rfl, decodeTerm_encodeTerm _⟩

-- A one-rule TRS `s(x) → x` over a single unary symbol is valid, linearly terminating over `ℕ`,
-- and polynomially terminating over `ℕ`, `ℚ`, and `ℝ`.
private def predTRS : EncodedTRS := ⟨[1], [([.inl 0, .inr 0], [.inl 0])]⟩

private def sSym : (sigLanguage [1]).Functions 1 := ⟨⟨0, by decide⟩, rfl⟩

private def sxTerm : predTRS.language.Term ℕ := Term.func sSym ![Term.var 0]

private theorem decodeTerm_sxTerm : decodeTerm [1] [.inl 0, .inr 0] = some sxTerm := by
  have h : encodeTerm sxTerm = [.inl 0, .inr 0] := rfl
  rw [← h]
  exact decodeTerm_encodeTerm sxTerm

private theorem predTRS_decodeRules :
    predTRS.decodeRules = some [(sxTerm, Term.var 0)] := by
  have hr : decodeTerm [1] [.inl 0] = some (Term.var (L := predTRS.language) 0) := rfl
  simp [predTRS, EncodedTRS.decodeRules, decodeTerm_sxTerm, hr]

private theorem predTRS_ruleSet :
    predTRS.ruleSet = ({(sxTerm, Term.var 0)} : Set (predTRS.language.Term ℕ × _)) := by
  ext p
  rw [EncodedTRS.ruleSet, predTRS_decodeRules]
  exact List.mem_singleton

example : predTRS.IsValid ∧ predTRS.rules.length = 1 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · simp [predTRS_decodeRules]
  · intro l r h
    rw [predTRS_ruleSet] at h
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
    refine ⟨fun x hx => by simp [sxTerm] at hx, ?_⟩
    intro v hv
    simp [sxTerm, Term.varFinset] at hv ⊢
    exact hv

-- Linear witness: `s_ℕ(x) = 1 + x` orients `s(x) → x`.
example : LinearTerminatingNat predTRS.ruleSet := by
  refine ⟨⟨fun _ => 1, fun _ _ => 1, fun _ _ => le_rfl⟩, ?_⟩
  intro l r h α
  rw [predTRS_ruleSet] at h
  rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
  simp [LinearInterpretationNat.evalTerm, sxTerm]

-- Every linear interpretation over `ℕ` embeds into a polynomial interpretation over `ℕ` with
-- identical term evaluation.
private noncomputable def linearToPoly {L : FirstOrder.Language.{0, 0}}
    (I : LinearInterpretationNat L) : PolynomialInterpretationNat L where
  poly f := MvPolynomial.C (I.const f : ℤ) + ∑ i, MvPolynomial.C (I.coeff f i : ℤ) * MvPolynomial.X i
  well_defined f x := by
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact add_nonneg (Int.natCast_nonneg _)
      (Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  strict_mono f x i b hlt := by
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hsum : ∑ j, (I.coeff f j : ℤ) * (Function.update x i b j : ℤ) <
        ∑ j, (I.coeff f j : ℤ) * (x j : ℤ) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_of_lt hlt)) (Int.natCast_nonneg _)
        · simp [Function.update_of_ne hji]
      · simp only [Function.update_self]
        have hpos : (0 : ℤ) < (I.coeff f i : ℤ) := Int.natCast_pos.mpr (I.coeff_pos f i)
        exact mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt) hpos
    linarith

example {L : FirstOrder.Language.{0, 0}} (I : LinearInterpretationNat L) (α : ℕ → ℕ)
    (t : L.Term ℕ) : (linearToPoly I).evalTerm α t = (I.evalTerm α t : ℤ) := by
  induction t using FirstOrder.Language.Term.rec with
  | var x => rfl
  | func f ts ih =>
    have hfun : (fun i => (linearToPoly I).evalTerm α (ts i)) =
        fun i => (I.evalTerm α (ts i) : ℤ) := funext ih
    rw [PolynomialInterpretationNat.evalTerm, hfun, LinearInterpretationNat.evalTerm]
    simp [linearToPoly]

-- Helper showing only arity `1` exists in `sigLanguage [1]`.
private theorem arity_eq_one {k : ℕ} (f : (sigLanguage [1]).Functions k) :
    k = 1 ∧ f.1 = ⟨0, by decide⟩ := by
  rcases f with ⟨⟨s, hs⟩, hEq⟩
  have hs0 : s = 0 := Nat.lt_one_iff.mp hs
  subst hs0
  exact ⟨hEq.symm, rfl⟩

-- A negative-coefficient polynomial `f_ℕ(x) = 2x² - x + 1` is permissible over `ℕ` (compare
-- Neurauter and Middeldorp, §4.1, p. 9) and orients `s(x) → x`.
example : PolyTerminatingNat predTRS.ruleSet := by
  let poly : ∀ {k : ℕ}, (sigLanguage [1]).Functions k → MvPolynomial (Fin k) ℤ := fun {k} f =>
    match k, f with
    | 1, _ => 2 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1
    | 0, f => absurd (arity_eq_one f).1 (by omega)
    | _ + 2, f => absurd (arity_eq_one f).1 (by omega)
  have hwd : ∀ {k : ℕ} (f : (sigLanguage [1]).Functions k) (x : Fin k → ℕ),
      0 ≤ MvPolynomial.eval (fun i => (x i : ℤ)) (poly f) := by
    intro k f x
    obtain ⟨rfl, _⟩ := arity_eq_one f
    simp only [poly, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat, map_one]
    have hx : (0 : ℤ) ≤ (x 0 : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hmono : ∀ {k : ℕ} (f : (sigLanguage [1]).Functions k) (x : Fin k → ℕ) (i : Fin k) (b : ℕ),
      b < x i →
      MvPolynomial.eval (fun j => (Function.update x i b j : ℤ)) (poly f) <
        MvPolynomial.eval (fun j => (x j : ℤ)) (poly f) := by
    intro k f x i b hlt
    obtain ⟨rfl, _⟩ := arity_eq_one f
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    simp only [poly, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat, map_one,
      Function.update_self]
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg _
    have hltZ : (b : ℤ) < (x 0 : ℤ) := Int.ofNat_lt.mpr hlt
    nlinarith
  refine ⟨⟨poly, hwd, hmono⟩, ?_⟩
  intro l r h α
  rw [predTRS_ruleSet] at h
  rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
  simp only [PolynomialInterpretationNat.evalTerm, sxTerm, sSym, poly, map_add, map_sub, map_mul,
    map_pow, MvPolynomial.eval_X, map_ofNat, map_one, Matrix.cons_val_zero]
  have hα : (0 : ℤ) ≤ (α 0 : ℤ) := Int.natCast_nonneg _
  nlinarith

-- The quadratic `2x² - 3x + 2` is nonneg on `ℕ`, yet fails `PolynomialInterpretationNat.strict_mono`
-- (since `f(1) = 1 < 2 = f(0)`): directly tests the strict-monotonicity field over `ℕ`.
example : ¬ ∃ I : PolynomialInterpretationNat (sigLanguage [1]),
    I.poly sSym = 2 * MvPolynomial.X 0 ^ 2 - 3 * MvPolynomial.X 0 + 2 := by
  rintro ⟨I, hpoly⟩
  have hmono := I.strict_mono sSym (fun _ => 1) 0 0 (by decide)
  rw [hpoly] at hmono
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat,
    Function.update_self] at hmono
  norm_num at hmono

-- A concrete `δ`-monotone interpretation that is NOT ordinarily weakly monotone: `x² - x + 1` on
-- the nonnegative half-line with step `δ = 2` satisfies `PolynomialInterpretationOver` over both
-- `ℚ` and `ℝ`, even though `0 ≤ 1/2` and `f(1/2) = 3/4 < 1 = f(0)`. Pairing `g(x) = x² - x + 3`
-- with `s(x) = x² - x + 1` also orients the valid one-rule TRS `g(x) → s(x)`.
private def stepTwoTRS : EncodedTRS := ⟨[1, 1], [([.inl 0, .inr 1], [.inl 0, .inr 0])]⟩

private def sSym₂ : (sigLanguage [1, 1]).Functions 1 := ⟨⟨0, by decide⟩, rfl⟩
private def gSym₂ : (sigLanguage [1, 1]).Functions 1 := ⟨⟨1, by decide⟩, rfl⟩

private def sxTerm₂ : stepTwoTRS.language.Term ℕ := Term.func sSym₂ ![Term.var 0]
private def gxTerm₂ : stepTwoTRS.language.Term ℕ := Term.func gSym₂ ![Term.var 0]

private theorem decodeTerm_sxTerm₂ : decodeTerm [1, 1] [.inl 0, .inr 0] = some sxTerm₂ := by
  have h : encodeTerm sxTerm₂ = [.inl 0, .inr 0] := rfl
  rw [← h]
  exact decodeTerm_encodeTerm sxTerm₂

private theorem decodeTerm_gxTerm₂ : decodeTerm [1, 1] [.inl 0, .inr 1] = some gxTerm₂ := by
  have h : encodeTerm gxTerm₂ = [.inl 0, .inr 1] := rfl
  rw [← h]
  exact decodeTerm_encodeTerm gxTerm₂

private theorem stepTwoTRS_ruleSet :
    stepTwoTRS.ruleSet = ({(gxTerm₂, sxTerm₂)} : Set (stepTwoTRS.language.Term ℕ × _)) := by
  ext p
  have hrules : stepTwoTRS.decodeRules = some [(gxTerm₂, sxTerm₂)] := by
    simp [stepTwoTRS, EncodedTRS.decodeRules, decodeTerm_gxTerm₂, decodeTerm_sxTerm₂]
  rw [EncodedTRS.ruleSet, hrules]
  exact List.mem_singleton

private theorem arity_eq_one_two {k : ℕ} (f : (sigLanguage [1, 1]).Functions k) :
    k = 1 := by
  rcases f with ⟨⟨s, hs⟩, hEq⟩
  simp only [List.length_cons, List.length_nil] at hs
  have hcases : s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl <;> exact hEq.symm

example : stepTwoTRS.IsValid ∧ stepTwoTRS.rules.length = 1 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · simp [stepTwoTRS, EncodedTRS.decodeRules, decodeTerm_gxTerm₂, decodeTerm_sxTerm₂]
  · intro l r h
    rw [stepTwoTRS_ruleSet] at h
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
    refine ⟨fun x hx => by simp [gxTerm₂] at hx, ?_⟩
    intro v hv
    simp [gxTerm₂, sxTerm₂, Term.varFinset] at hv ⊢
    exact hv

example : ∃ I : PolynomialInterpretationOver ℚ (sigLanguage [1, 1]),
    I.delta = 2 ∧
    I.poly sSym₂ = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1 ∧
    MvPolynomial.eval (fun _ => (1 / 2 : ℚ)) (I.poly sSym₂) <
      MvPolynomial.eval (fun _ => (0 : ℚ)) (I.poly sSym₂) ∧
    I.Compatible stepTwoTRS.ruleSet := by
  let poly : ∀ {k : ℕ}, (sigLanguage [1, 1]).Functions k → MvPolynomial (Fin k) ℚ := fun {k} f =>
    match k, f with
    | 1, ⟨⟨0, _⟩, _⟩ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1
    | 1, ⟨⟨1, _⟩, _⟩ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 3
    | 1, ⟨⟨_ + 2, hs⟩, _⟩ => absurd hs (by simp)
    | 0, f => absurd (arity_eq_one_two f) (by omega)
    | _ + 2, f => absurd (arity_eq_one_two f) (by omega)
  let I : PolynomialInterpretationOver ℚ (sigLanguage [1, 1]) :=
    { delta := 2
      delta_pos := by norm_num
      poly := poly
      well_defined := fun {k} f x _ => by
        obtain rfl := arity_eq_one_two f
        rcases f with ⟨⟨s, hs⟩, hEq⟩
        simp only [List.length_cons, List.length_nil] at hs
        have hcases : s = 0 ∨ s = 1 := by omega
        rcases hcases with rfl | rfl
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one]
          nlinarith [sq_nonneg (x 0 - 1 / 2)]
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_ofNat]
          nlinarith [sq_nonneg (x 0 - 1 / 2)]
      strict_mono := fun {k} f x i b _ hb hδ => by
        obtain rfl := arity_eq_one_two f
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi0
        rcases f with ⟨⟨s, hs⟩, hEq⟩
        simp only [List.length_cons, List.length_nil] at hs
        have hcases : s = 0 ∨ s = 1 := by omega
        rcases hcases with rfl | rfl
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one,
            Function.update_self]
          nlinarith
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_ofNat,
            Function.update_self]
          nlinarith }
  refine ⟨I, rfl, rfl, ?_, ?_⟩
  · simp only [I, poly, sSym₂, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one]
    norm_num
  · intro l r h α _
    rw [stepTwoTRS_ruleSet] at h
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
    simp only [I, PolynomialInterpretationOver.evalTerm, gxTerm₂, sxTerm₂, gSym₂, sSym₂, poly,
      map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one, map_ofNat, Matrix.cons_val_zero]
    linarith

example : ∃ I : PolynomialInterpretationOver ℝ (sigLanguage [1, 1]),
    I.delta = 2 ∧
    I.poly sSym₂ = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1 ∧
    MvPolynomial.eval (fun _ => (1 / 2 : ℝ)) (I.poly sSym₂) <
      MvPolynomial.eval (fun _ => (0 : ℝ)) (I.poly sSym₂) ∧
    I.Compatible stepTwoTRS.ruleSet := by
  let poly : ∀ {k : ℕ}, (sigLanguage [1, 1]).Functions k → MvPolynomial (Fin k) ℝ := fun {k} f =>
    match k, f with
    | 1, ⟨⟨0, _⟩, _⟩ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1
    | 1, ⟨⟨1, _⟩, _⟩ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 3
    | 1, ⟨⟨_ + 2, hs⟩, _⟩ => absurd hs (by simp)
    | 0, f => absurd (arity_eq_one_two f) (by omega)
    | _ + 2, f => absurd (arity_eq_one_two f) (by omega)
  let I : PolynomialInterpretationOver ℝ (sigLanguage [1, 1]) :=
    { delta := 2
      delta_pos := by norm_num
      poly := poly
      well_defined := fun {k} f x _ => by
        obtain rfl := arity_eq_one_two f
        rcases f with ⟨⟨s, hs⟩, hEq⟩
        simp only [List.length_cons, List.length_nil] at hs
        have hcases : s = 0 ∨ s = 1 := by omega
        rcases hcases with rfl | rfl
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one]
          nlinarith [sq_nonneg (x 0 - 1 / 2)]
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_ofNat]
          nlinarith [sq_nonneg (x 0 - 1 / 2)]
      strict_mono := fun {k} f x i b _ hb hδ => by
        obtain rfl := arity_eq_one_two f
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi0
        rcases f with ⟨⟨s, hs⟩, hEq⟩
        simp only [List.length_cons, List.length_nil] at hs
        have hcases : s = 0 ∨ s = 1 := by omega
        rcases hcases with rfl | rfl
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one,
            Function.update_self]
          nlinarith
        · simp only [poly, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_ofNat,
            Function.update_self]
          nlinarith }
  refine ⟨I, rfl, rfl, ?_, ?_⟩
  · simp only [I, poly, sSym₂, map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one]
    norm_num
  · intro l r h α _
    rw [stepTwoTRS_ruleSet] at h
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
    simp only [I, PolynomialInterpretationOver.evalTerm, gxTerm₂, sxTerm₂, gSym₂, sSym₂, poly,
      map_add, map_sub, map_pow, MvPolynomial.eval_X, map_one, map_ofNat, Matrix.cons_val_zero]
    linarith

-- Concrete `δ`-monotone witnesses over `ℚ` and `ℝ` (`δ = 1`, `s_D(x) = x + 1`).
example : PolyTerminatingOver ℚ predTRS.ruleSet := by
  let poly : ∀ {k : ℕ}, (sigLanguage [1]).Functions k → MvPolynomial (Fin k) ℚ := fun {k} f =>
    match k, f with
    | 1, _ => MvPolynomial.X 0 + 1
    | 0, f => absurd (arity_eq_one f).1 (by omega)
    | _ + 2, f => absurd (arity_eq_one f).1 (by omega)
  refine ⟨⟨1, one_pos, poly, ?_, ?_⟩, ?_⟩
  · intro k f x hx
    obtain ⟨rfl, _⟩ := arity_eq_one f
    simp only [poly, map_add, MvPolynomial.eval_X, map_one]
    linarith [hx 0]
  · intro k f x i b _ _ hδ
    obtain ⟨rfl, _⟩ := arity_eq_one f
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    simp only [poly, map_add, MvPolynomial.eval_X, map_one, Function.update_self]
    linarith
  · intro l r h α _
    rw [predTRS_ruleSet] at h
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
    simp only [PolynomialInterpretationOver.evalTerm, sxTerm, sSym, poly, map_add,
      MvPolynomial.eval_X, map_one, Matrix.cons_val_zero]
    linarith

example : PolyTerminatingOver ℝ predTRS.ruleSet := by
  let poly : ∀ {k : ℕ}, (sigLanguage [1]).Functions k → MvPolynomial (Fin k) ℝ := fun {k} f =>
    match k, f with
    | 1, _ => MvPolynomial.X 0 + 1
    | 0, f => absurd (arity_eq_one f).1 (by omega)
    | _ + 2, f => absurd (arity_eq_one f).1 (by omega)
  refine ⟨⟨1, one_pos, poly, ?_, ?_⟩, ?_⟩
  · intro k f x hx
    obtain ⟨rfl, _⟩ := arity_eq_one f
    simp only [poly, map_add, MvPolynomial.eval_X, map_one]
    linarith [hx 0]
  · intro k f x i b _ _ hδ
    obtain ⟨rfl, _⟩ := arity_eq_one f
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    simp only [poly, map_add, MvPolynomial.eval_X, map_one, Function.update_self]
    linarith
  · intro l r h α _
    rw [predTRS_ruleSet] at h
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩
    simp only [PolynomialInterpretationOver.evalTerm, sxTerm, sSym, poly, map_add,
      MvPolynomial.eval_X, map_one, Matrix.cons_val_zero]
    linarith

-- A trivial non-terminating rule `c → c` admits no linear or polynomial interpretation.
private def loopTRS : EncodedTRS := ⟨[0], [([.inr 0], [.inr 0])]⟩

private theorem loopTRS_decodeRules :
    loopTRS.decodeRules = some [(cTerm, cTerm)] := by
  simp [loopTRS, EncodedTRS.decodeRules, decodeTerm_cTerm]

example : ¬ LinearTerminatingNat loopTRS.ruleSet := by
  rintro ⟨I, hI⟩
  have hmem : (cTerm, cTerm) ∈ loopTRS.ruleSet := by
    rw [EncodedTRS.ruleSet, loopTRS_decodeRules]
    exact List.mem_singleton_self _
  exact lt_irrefl _ (hI _ _ hmem fun _ => 0)

example : ¬ PolyTerminatingOver ℝ loopTRS.ruleSet := by
  rintro ⟨I, hI⟩
  have hmem : (cTerm, cTerm) ∈ loopTRS.ruleSet := by
    rw [EncodedTRS.ruleSet, loopTRS_decodeRules]
    exact List.mem_singleton_self _
  have hle := hI _ _ hmem (fun _ => 0) (fun _ => le_rfl)
  linarith [I.delta_pos]

end MathlibExtTest.Logic.PolynomialTermination
