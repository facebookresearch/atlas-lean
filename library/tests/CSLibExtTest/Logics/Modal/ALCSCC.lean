/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCSCC
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the description logic ALCSCC

* A QFBAPA assignment with universe `Fin 3`, the set variable `x` assigned `{0, 1}` and the integer
  variable `n` assigned `2` solves `|x| = n` and `2 ∣ |x|`, and complements are taken in the
  universe: `|¬x| = 1`.
* In every finitely branching interpretation, $\mathrm{succ}(0 < |r \cap C|)$ holds at $d$ exactly
  when some $r$-successor of $d$ is in $C$: the existential restriction $\exists r.C$.
* In a two-element interpretation with one edge from `true` to `false` and the concept name `A`
  true only at `false`, $\mathrm{succ}(r \subseteq \emptyset)$ holds exactly at `false`, and
  $\mathrm{succ}(A \subseteq r)$ holds everywhere, because a concept is read among the successors
  of the element.
* The empty TBox is consistent, and $\{\neg(A \sqcap \neg A) \sqsubseteq A \sqcap \neg A\}$ is not.
* The edge relation of that interpretation is transitive, so the $\mathcal{SSCC}$ TBox with the
  axiom $\mathrm{trans}(r)$ is consistent; a two-cycle is not transitive.
* Over the concrete domain $(\mathbb N, <)$, the feature role $<(f, \mathit{next}\,f)$ relates $d$
  to $e$ iff $f(d) < f(e)$, and relates nothing where $f$ is undefined.
* $(\mathbb N, <)$ is JD: $\neg(x < y) \wedge \neg(y < x)$ defines equality.
* In $\mathcal{ALCSCC}^{++}(\mathcal D)$ over $(\mathbb N, <)$, in a two-element interpretation with
  no role edges and $f(\mathtt{false}) = 0$, $f(\mathtt{true}) = 1$, the sat-restriction
  $\mathrm{sat}(|{<}(f, \mathit{next}\,f)| = 1)$ on the feature role holds exactly at `false`, and
  the TBox with the inclusion of the concept name, true at `false`, in that sat-restriction is
  consistent.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALCSCC
open Cslib.Logic.Modal.ALCSCCPlusPlusWanted (SetTerm SetTerm.eval)
open FirstOrder FirstOrder.Language

namespace ALCSCCTest

/-! ### QFBAPA -/

-- The universe `Fin 3`, the set variable `x` (unit) assigned `{0, 1}`, `n` assigned `2`.
private abbrev σ : QFBAPA.Assignment Unit Unit where
  Univ := Fin 3
  finite_univ := inferInstance
  set _ := {0, 1}
  int _ := 2

-- `|x|` and `n` as Presburger expressions `0 + 1 · |x|` and `0 + 1 · n`.
private abbrev cardX : QFBAPA.PresburgerExpr Unit Unit := .addTerm (.const 0) 1 (.card (.var ()))
private abbrev intN : QFBAPA.PresburgerExpr Unit Unit := .addTerm (.const 0) 1 (.intVar ())

/-- The assignment solves `|x| = n` and `2 ∣ |x|`. -/
example : (QFBAPA.Formula.and (.atom (.intEq cardX intN)) (.atom (.dvd 2 cardX))).IsSolution σ := by
  simp only [QFBAPA.Formula.IsSolution, QFBAPA.Constraint.IsSolution, QFBAPA.PresburgerExpr.eval,
    QFBAPA.PresburgerAtom.eval, SetTerm.eval]
  rw [Set.ncard_pair (by decide)]
  norm_num

/-- Complements are taken in the universe: the complement of `x` has one element. -/
example : (QFBAPA.Constraint.intEq (.addTerm (.const 0) 1 (.card (.compl (.var ()))))
    (.const 1) : QFBAPA.Constraint Unit Unit).IsSolution σ := by
  simp only [QFBAPA.Constraint.IsSolution, QFBAPA.PresburgerExpr.eval, QFBAPA.PresburgerAtom.eval,
    SetTerm.eval]
  have : ({0, 1} : Set (Fin 3))ᶜ = {2} := by
    ext i
    fin_cases i <;> simp
  change (0 : ℤ) + 1 * (({0, 1} : Set (Fin 3))ᶜ.ncard : ℤ) = 1
  rw [this, Set.ncard_singleton]
  norm_num

/-! ### Semantics -/

/-- In every finitely branching interpretation, $\mathrm{succ}(0 < |r \cap C|)$ is the
existential restriction $\exists r.C$. -/
example (I : Interpretation Unit Unit) (C : Concept Unit Unit) (d : I.base.Domain) :
    d ∈ (semantics Unit Unit).extension I
      (.succ (.lt (.const 0) (.addTerm (.const 0) 1 (.card (.inter (.var (.inl ()))
        (.var (.inr C))))))) ↔
      ∃ e, I.base.modal.toFrame.diagonal () d e ∧ e ∈ (semantics Unit Unit).extension I C := by
  rw [(semantics Unit Unit).succ_extension]
  have := (I.localAssignment ((semantics Unit Unit).extension I) d).finite_univ
  simp only [Set.mem_ofPred_eq, QFBAPA.Constraint.IsSolution, QFBAPA.PresburgerExpr.eval,
    QFBAPA.PresburgerAtom.eval, SetTerm.eval, Nat.cast_zero, Nat.cast_one, one_mul, zero_add,
    Nat.cast_pos]
  rw [Set.ncard_pos (Set.toFinite _)]
  constructor
  · rintro ⟨e, he₁, he₂⟩
    exact ⟨e.1, he₁, he₂⟩
  · rintro ⟨e, he₁, he₂⟩
    exact ⟨⟨e, (), he₁⟩, he₁, he₂⟩

-- The interpretation with domain `Bool`, one role whose edges are given by `edge`, and the concept
-- name true where `mark` holds.
private abbrev ofEdges (edge : Bool → Bool → Prop) (mark : Bool → Prop) :
    Interpretation Unit Unit :=
  ⟨⟨Bool, ⟨true⟩, ⟨⟨fun _ x ys => edge x (ys ⟨⟩)⟩, fun x _ => mark x⟩, Empty.elim⟩,
    fun _ => Set.toFinite _⟩

-- One edge, from `true` to `false`, and the concept name true only at `false`.
private abbrev arrow : Interpretation Unit Unit :=
  ofEdges (fun x y => x = true ∧ y = false) (· = false)

/-- $\mathrm{succ}(r \subseteq \emptyset)$, having no successor, holds exactly at `false`. -/
example : (semantics Unit Unit).extension arrow (.succ (.subset (.var (.inl ())) .empty)) =
    {false} := by
  rw [(semantics Unit Unit).succ_extension]
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, QFBAPA.Constraint.IsSolution, SetTerm.eval]
  constructor
  · intro h
    cases d
    · rfl
    · exact absurd (@h ⟨false, (), rfl, rfl⟩ ⟨rfl, rfl⟩) (Set.notMem_empty _)
  · rintro rfl e he
    exact absurd he.1 Bool.noConfusion

/-- $\mathrm{succ}(A \subseteq r)$ holds everywhere, since $\sigma_d(A) = A^{\mathcal I} \cap
\mathrm{ars}^{\mathcal I}(d)$ only counts successors of $d$. -/
example : (semantics Unit Unit).extension arrow
    (.succ (.subset (.var (.inr (.name ()))) (.var (.inl ())))) = Set.univ := by
  rw [(semantics Unit Unit).succ_extension]
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, QFBAPA.Constraint.IsSolution, SetTerm.eval]
  rintro ⟨e, r, he⟩ -
  exact he

/-! ### TBoxes -/

/-- The empty TBox is consistent. -/
example : TBox.Consistent ([] : TBox Unit Unit) := ⟨arrow, by simp⟩

/-- The TBox $\{\neg(A \sqcap \neg A) \sqsubseteq A \sqcap \neg A\}$ is inconsistent, since the
domain of an interpretation is nonempty. -/
example : ¬ TBox.Consistent
    [(⟨.not (.and (.name ()) (.not (.name ()))), .and (.name ()) (.not (.name ()))⟩ :
      Inclusion Unit Unit)] := by
  rintro ⟨I, hI⟩
  obtain ⟨d⟩ := I.base.nonempty_domain
  have h := hI _ List.mem_cons_self (by
    rw [(semantics Unit Unit).not_extension, (semantics Unit Unit).and_extension,
      (semantics Unit Unit).not_extension]
    exact fun h => h.2 h.1 : d ∈ _)
  rw [(semantics Unit Unit).and_extension, (semantics Unit Unit).not_extension] at h
  exact h.2 h.1

/-- The edge relation of the two-element interpretation is transitive, so the $\mathcal{SSCC}$
TBox with no inclusions and the axiom $\mathrm{trans}(r)$ is consistent. -/
example : (⟨[], [()]⟩ : SSCCTBox Unit Unit).Consistent := by
  refine ⟨arrow, by simp, fun r _ => ⟨fun a b c hab hbc => ?_⟩⟩
  simp only [Cslib.Frame.diagonal] at hab hbc
  exact absurd hbc.1 (by simp [hab.2])

-- Two elements, each the only successor of the other.
private abbrev cycle : Interpretation Unit Unit := ofEdges (fun x y => y = !x) (fun _ => True)

/-- A two-cycle between `false` and `true` is not transitive. -/
example : ¬ cycle.SatisfiesTrans () := by
  rintro ⟨h⟩
  have := h false true false rfl rfl
  simp [Cslib.Frame.diagonal] at this

/-! ### Feature roles and JD -/

-- The concrete domain `(ℕ, <)`: one binary predicate.
private abbrev natLt : ConcreteDomain where
  Carrier := ℕ
  Pred k := PLift (k = 2)
  interp {k} h v := v ⟨0, by have := h.down; omega⟩ < v ⟨1, by have := h.down; omega⟩

-- The feature role `<(f, next f)` for the single feature name.
private abbrev ltNext : FeatureRole natLt Unit := ⟨2, ⟨rfl⟩, ![.here (), .next ()]⟩

/-- For a total feature $f$, $<(f, \mathit{next}\,f)$ relates $d$ to $e$ iff $f(d) < f(e)$. -/
private theorem relates_ltNext_iff {Δ : Type} (f : Δ → ℕ) (d e : Δ) :
    ltNext.Relates (fun _ x => Part.some (f x)) d e ↔ f d < f e := by
  constructor
  · rintro ⟨v, hv, hlt⟩
    have h0 : v 0 = f d := Part.mem_some_iff.1 (hv 0)
    have h1 : v 1 = f e := Part.mem_some_iff.1 (hv 1)
    change v 0 < v 1 at hlt
    rwa [h0, h1] at hlt
  · intro h
    refine ⟨![f d, f e], fun i => ?_, h⟩
    fin_cases i <;> exact Part.mem_some _

/-- Where the feature is undefined, the feature role relates nothing. -/
example (d e : ℕ) : ¬ ltNext.Relates (fun _ _ => Part.none) d e := by
  rintro ⟨v, hv, -⟩
  exact Part.notMem_none _ (hv 0)

-- The predicate symbol `<` and the formula `¬(x < y) ∧ ¬(y < x)`.
private abbrev ltRel : natLt.signature.Relations 2 := ⟨rfl⟩
private abbrev eqFormula : natLt.signature.Formula (Fin 2) :=
  (ltRel.formula₂ (.var 0) (.var 1)).not ⊓ (ltRel.formula₂ (.var 1) (.var 0)).not

/-- $(\mathbb N, <)$ is JD: the quantifier-free, equality-free formula
$\neg(x < y) \wedge \neg(y < x)$ defines equality. -/
example : natLt.IsJD := by
  refine ⟨eqFormula, ?_, ?_, fun a b => ?_⟩
  · exact .imp (.imp (.imp (.of_isAtomic (.rel _ _)) .falsum)
      (.imp (.imp (.of_isAtomic (.rel _ _)) .falsum) .falsum)) .falsum
  · exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩
  · simp only [eqFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂,
      Term.realize_var]
    have key : ∀ m n : ℕ, ¬ m < n ∧ ¬ n < m ↔ m = n := fun m n => by omega
    exact key a b

/-! ### $\mathcal{ALCSCC}^{++}(\mathcal D)$ -/

-- Two elements, no role edges, the concept name true at `false`, and the feature `f` with
-- `f(false) = 0` and `f(true) = 1`.
private abbrev featureModel : ALCSCCPlusPlusD.Interpretation natLt Unit Unit Unit :=
  ⟨⟨⟨Bool, ⟨true⟩, ⟨⟨fun _ _ _ => False⟩, fun x _ => x = false⟩, Empty.elim⟩,
    inferInstanceAs (Finite Bool)⟩, fun _ x => Part.some x.toNat⟩

-- The sat-restriction `sat(|<(f, next f)| = 1)` on the feature role.
private abbrev satOneLarger : ALCSCCPlusPlusD.Concept natLt Unit Unit Unit :=
  .sat (.atom (.intEq (.card (.var (.inl (.forward (.inr ltNext))))) (.constant 1)))

-- The elements to which `<(f, next f)` relates `d`: those with a larger value of `f`.
private theorem relates_featureModel (d : Bool) :
    {e : Bool | ltNext.Relates featureModel.feature d e} = {e | d.toNat < e.toNat} :=
  Set.ext fun e => relates_ltNext_iff Bool.toNat d e

private theorem extension_satOneLarger : featureModel.extension satOneLarger = {false} := by
  ext d
  change (({e : Bool | ltNext.Relates featureModel.feature d e}.ncard : ℕ) : ℤ) = 1 ↔ d = false
  rw [relates_featureModel]
  cases d
  · have h : {e : Bool | false.toNat < e.toNat} = {true} := by
      ext e
      cases e <;> simp
    rw [h, Set.ncard_singleton]
    simp
  · have h : {e : Bool | true.toNat < e.toNat} = ∅ := by
      ext e
      cases e <;> simp
    rw [h, Set.ncard_empty]
    simp

/-- In $\mathcal{ALCSCC}^{++}(\mathcal D)$, the sat-restriction $\mathrm{sat}(|R| = 1)$ on the
feature role $R = {<}(f, \mathit{next}\,f)$ holds exactly at `false`, the only element with an
element of larger $f$-value. -/
example : featureModel.extension satOneLarger = {false} := extension_satOneLarger

/-- The TBox $\{A \sqsubseteq \mathrm{sat}(|{<}(f, \mathit{next}\,f)| = 1)\}$ is consistent. -/
example : ALCSCCPlusPlusD.TBox.Consistent
    [(⟨.alc (.atom ()), satOneLarger⟩ : ALCSCCPlusPlusD.Inclusion natLt Unit Unit Unit)] := by
  refine ⟨featureModel, fun ax hax => ?_⟩
  rw [List.mem_singleton] at hax
  subst hax
  rw [extension_satOneLarger]
  intro d hd
  have hA : featureModel.extension (.alc (.atom ())) = {false} := by
    unfold ALCSCCPlusPlusD.Interpretation.extension
    rw [(ALCSCCPlusPlusWanted.semanticsOfSignature _ _ false).alc_extension]
    ext x
    exact Iff.rfl
  rw [hA] at hd
  exact hd

end ALCSCCTest
