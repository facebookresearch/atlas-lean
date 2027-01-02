/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Encoding

/-!
# Effective existential atomicity

An existential Scott family covers all finite tuples and distinguishes automorphism orbits.
Effectiveness concerns the codes of the formulas in one such family. The structure itself
need only be countable.

We code the free and witness positions separately, before binding the witnesses. This keeps
the order of the positions and allows unused variables. For realization we use
`Formula.iExs` to close the witness block.
-/

@[expose] public section

namespace FirstOrder.Language

/-- A parameter-free existential formula with an ordered list of free positions and an
ordered list of witness positions. The two lists are disjoint, and each has distinct
variables. The matrix may use constants of `L`. -/
structure ExistentialFormula (L : Language) where
  /-- Number of free positions, possibly zero. -/
  arity : ℕ
  /-- Number of existentially quantified positions, possibly zero. -/
  witnesses : ℕ
  /-- The left summand indexes free variables and the right summand indexes witnesses. -/
  matrix : L.Formula (Fin arity ⊕ Fin witnesses)
  /-- The matrix has no quantifiers. -/
  qf : matrix.IsQF

variable {L : Language}

/-- Closing the witness block gives an existential formula in the sense of
`BoundedFormula.IsExistential`. -/
theorem ExistentialFormula.isExistential (p : L.ExistentialFormula) :
    (p.matrix.iExs (Fin p.witnesses)).IsExistential := by
  have close {n : ℕ} {φ : L.BoundedFormula (Fin p.arity) n} (h : φ.IsExistential) :
      φ.exs.IsExistential := by
    induction n with
    | zero => exact h
    | succ n ih => exact ih h.ex
  exact close (p.qf.relabel _).isExistential

/-- An existential Scott family for an `L`-structure covers every finite tuple by a member
of the same arity, including the empty tuple and tuples with repeated entries. Any two tuples
satisfying the same member are carried to one another coordinatewise by an automorphism.

Source: A. Montalbán, Computable Structure Theory: Within the Arithmetic, Perspectives in Logic,
Cambridge University Press (2021), doi:10.1017/9781108525749; Part 1 draft compiled June 25,
2019, Definitions III.2–III.3, p. 36 (not read; unverified). -/
def IsExistentialScottFamily (S : Set L.ExistentialFormula) (M : Type*) [L.Structure M] : Prop :=
  (∀ n, ∀ a : Fin n → M, ∃ m, ∃ θ : L.Formula (Fin n ⊕ Fin m), ∃ h : θ.IsQF,
    ⟨n, m, θ, h⟩ ∈ S ∧ (θ.iExs (Fin m)).Realize a) ∧
  ∀ p ∈ S, ∀ a b : Fin p.arity → M,
    (p.matrix.iExs (Fin p.witnesses)).Realize a →
    (p.matrix.iExs (Fin p.witnesses)).Realize b →
    ∃ g : M ≃[L] M, ∀ i, g (a i) = b i

/-- If two tuples have witnesses for the same member of an existential Scott family,
then they have equal entries at exactly the same pairs of positions. -/
theorem IsExistentialScottFamily.eq_iff_eq {S : Set L.ExistentialFormula} {M : Type*}
    [L.Structure M] (h : IsExistentialScottFamily S M) {p : L.ExistentialFormula} (hp : p ∈ S)
    {a b : Fin p.arity → M} {u v : Fin p.witnesses → M}
    (ha : p.matrix.Realize (Sum.elim a u)) (hb : p.matrix.Realize (Sum.elim b v))
    (i j : Fin p.arity) : a i = a j ↔ b i = b j := by
  obtain ⟨g, hg⟩ := h.2 p hp a b (Formula.realize_iExs.mpr ⟨u, ha⟩)
    (Formula.realize_iExs.mpr ⟨v, hb⟩)
  rw [← hg i, ← hg j, g.injective.eq_iff]

variable [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]

/-- An injective reference code for an existential formula over a language with numbered
function and relation symbols. It records both arities and the matrix using
`Term.encoding` and `BoundedFormula.encoding`. -/
def ExistentialFormula.syntaxCode : L.ExistentialFormula ↪ ℕ :=
  letI encTerm (α : Type) [Encodable α] : Encodable (L.Term α) :=
    Encodable.ofLeftInjection Term.encoding.encode Term.encoding.decode Term.encoding.decode_encode
  letI encFormula (α : Type) [Encodable α] : Encodable (Σ k, L.BoundedFormula α k) :=
    Encodable.ofLeftInjection BoundedFormula.encoding.encode BoundedFormula.encoding.decode
      BoundedFormula.encoding.decode_encode
  let pack (p : L.ExistentialFormula) : Σ n m k, L.BoundedFormula (Fin n ⊕ Fin m) k :=
    ⟨p.arity, p.witnesses, 0, p.matrix⟩
  { toFun := fun p => Encodable.encode (pack p)
    inj' := by
      rintro ⟨n, m, φ, hφ⟩ ⟨n', m', ψ, hψ⟩ h
      have he := Encodable.encode_injective h
      simp only [pack] at he
      cases he
      rfl }

/-- An effective presentation of the symbols and existential syntax of `L`. Each symbol
code has a computable arity check. The chosen numbering of formulas is computable from
the reference syntax codes. -/
structure ExistentialPresentation (L : Language) [Encodable (Σ n, L.Functions n)]
    [Encodable (Σ n, L.Relations n)] where
  /-- Return the arity of a function symbol, or `none` on an invalid code. -/
  functionArity : Computable fun i =>
    (Encodable.decode₂ (Σ n, L.Functions n) i).map Sigma.fst
  /-- Return the arity of a relation symbol, or `none` on an invalid code. -/
  relationArity : Computable fun i =>
    (Encodable.decode₂ (Σ n, L.Relations n) i).map Sigma.fst
  /-- The fixed numbering of formulas with their ordered positions. -/
  code : L.ExistentialFormula ↪ ℕ
  /-- A single algorithm translates the reference code of every formula to its number. -/
  effective : ∃ f : ℕ → ℕ, Computable f ∧ ∀ p, f (ExistentialFormula.syntaxCode p) = code p

/-- A countable structure in a fixed effective presentation is effectively existentially
atomic if it has a parameter-free existential Scott family whose set of codes is computably
enumerable. Countability restricts the class of structures under consideration. Neither a
numbering of the domain nor a decision procedure for truth or orbits is required.

Source: A. Montalbán, Computable Structure Theory: Within the Arithmetic, Perspectives in Logic,
Cambridge University Press (2021), doi:10.1017/9781108525749; Part 1 draft compiled June 25,
2019, Definitions III.2–III.3, p. 36 (not read; unverified). -/
def IsEffectivelyExistentiallyAtomic (P : L.ExistentialPresentation)
    (M : Type*) [L.Structure M] [_countable : Countable M] : Prop :=
  ∃ S : Set L.ExistentialFormula, REPred (· ∈ P.code '' S) ∧ IsExistentialScottFamily S M

end FirstOrder.Language
