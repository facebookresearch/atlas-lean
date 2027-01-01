/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.MultivariateQuadratic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# MQ over a finite field: definitions

Fix a finite field `F` of order `q`. INSTANCE: positive integers `n` and `m`, quadratic
polynomials `p₁, …, pₘ` over `F` in the variables `x₁, …, xₙ` (total degree at most two,
constant and linear polynomials included) and a target `y ∈ Fᵐ`. QUESTION: is there `x ∈ Fⁿ`
with `pₖ(x) = yₖ` for every `k`? This is the decision predicate of main's
`MultivariateQuadratic.multivariateQuadratic`, the MQ problem over `F`, whose sizes `n` and `m`
are positive.

The variables are `x₀, …, x_{n-1}` (indices `Fin n`) and each polynomial is read as an element of
`MvPolynomial (Fin n) F`. A polynomial is given as a list of terms `(a, t)`: the coefficient is
the field element with index `a < q`, and `t` is a list of at most two variable indices below
`n`, so `[]` gives a constant term, `[j]` a term `c·x_j`, and `[j, k]` a term `c·x_j·x_k`
(`j = k` allowed). These give exactly the polynomials of total degree at most two. The target is
a list of `m` indices of field elements. Field elements are indexed by a fixed bijection
`Fintype.equivFin F` between `F` and `{0, …, q − 1}`; for a fixed finite field the choice of
bijection changes an encoding only symbol by symbol.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979, Appendix A7.2, Problem AN9 (not read; unverified).
* J. Patarin and L. Goubin, "Trapdoor one-way permutations and multivariate polynomials",
  *ICICS 1997*, LNCS 1334, Springer, 1997, Section 2, doi:10.1007/BFb0028491 (not read;
  unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultivariateQuadraticOverFiniteField

universe u

/-- **An instance of MQ.** The number `n` of variables, the polynomials `p₁, …, pₘ` (each a list
of terms `(a, t)`, with coefficient index `a` and variable-index list `t`), and the target, a list
of indices of field elements. -/
abbrev MQInstance := ℕ × List (List (ℕ × List ℕ)) × List ℕ

/-- **Field element of an index.** The element of `F` with index `a` under the bijection
`Fintype.equivFin F` between `F` and `{0, …, q − 1}`, and `0` for `a ≥ q` (which `WellFormed`
excludes). -/
noncomputable def elt (F : Type u) [Field F] [Fintype F] (a : ℕ) : F :=
  if h : a < Fintype.card F then (Fintype.equivFin F).symm ⟨a, h⟩ else 0

/-- **Variable of an index.** The variable `x_j` in `MvPolynomial (Fin n) F`, and `0` for an
index `j ≥ n` (which `WellFormed` excludes). -/
noncomputable def var (F : Type u) [Field F] (n j : ℕ) : MvPolynomial (Fin n) F :=
  if h : j < n then MvPolynomial.X ⟨j, h⟩ else 0

/-- **Term of a coefficient and an index list.** The term `c · x_{j₁} ⋯ x_{jᵣ}`, where `c` is the
field element with index `a` and `[j₁, …, jᵣ]` is the index list; the empty list gives `c`. -/
noncomputable def term (F : Type u) [Field F] [Fintype F] (n : ℕ) (t : ℕ × List ℕ) :
    MvPolynomial (Fin n) F :=
  MvPolynomial.C (elt F t.1) * (t.2.map (var F n)).prod

/-- **Polynomial of a list of terms.** The sum of the given terms. -/
noncomputable def poly (F : Type u) [Field F] [Fintype F] (n : ℕ) (p : List (ℕ × List ℕ)) :
    MvPolynomial (Fin n) F :=
  (p.map (term F n)).sum

/-- **Well-formed instance.** The number `n` of variables and the number `m` of polynomials are
positive, the target has `m` entries, every coefficient index and every target index is less
than `q = |F|`, and every term has at most two variable indices, each less than `n`. -/
def WellFormed (F : Type u) [Fintype F] (i : MQInstance) : Prop :=
  0 < i.1 ∧ 0 < i.2.1.length ∧ i.2.2.length = i.2.1.length ∧
    (∀ p ∈ i.2.1, ∀ t ∈ p, t.1 < Fintype.card F ∧ t.2.length ≤ 2 ∧ ∀ j ∈ t.2, j < i.1) ∧
    ∀ a ∈ i.2.2, a < Fintype.card F

/-- **Solvability.** The polynomials of the instance form a quadratic map `P : Fⁿ → Fᵐ` of
main's MQ problem `MultivariateQuadratic.multivariateQuadratic` over `F`, and its decision
predicate holds for `P` and the target `y`, that is, `P(x) = y` for some `x ∈ Fⁿ`. -/
def MQFeasible (F : Type u) [Field F] [Fintype F] (i : MQInstance) : Prop :=
  ∃ (hn : 0 < i.1) (hm : 0 < i.2.1.length)
    (P : MultivariateQuadratic.QuadraticMap F i.1 i.2.1.length),
    (∀ k, P.val k = poly F i.1 (i.2.1.get k)) ∧
      (MultivariateQuadratic.multivariateQuadratic F i.1 i.2.1.length hn hm).val.1.1 P
        (fun k => elt F (i.2.2.getD k 0))

open Classical in
/-- **MQ over `F` as a decision problem over bitstrings.** A bitstring is accepted exactly when it
decodes to a well-formed solvable instance. -/
noncomputable def mqDec (F : Type u) [Field F] [Fintype F] :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MQInstance) x with
  | some i => decide (WellFormed F i ∧ MQFeasible F i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MultivariateQuadraticOverFiniteField
