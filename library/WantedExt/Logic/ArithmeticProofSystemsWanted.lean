/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.ArithmeticProofSystems
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs

set_option autoImplicit false

/-!
# Arithmetic proof systems for polynomial identities: soundness, completeness and simulation

For formulas $F, G$, $\mathbb P_f(\mathbb F)$ proves $F = G$ if and only if
$\widehat F = \widehat G$; for circuits $F, G$, $\mathbb P_c(\mathbb F)$ proves $F = G$ if and only
if $\widehat F = \widehat G$. Moreover $\mathbb P_c(\mathbb F)$ and extended
$\mathbb P_f(\mathbb F)$ polynomially simulate each other on equations between formulas, and a
$\mathbb P_c(\mathbb F)$ proof with $k$ lines of an equation between circuits of size at most $s$
yields a $\mathbb P_c(\mathbb F)$ proof of size $\mathrm{poly}(s, k)$.

The polynomials in the bounds have natural-number coefficients, and each bound limits a size
from above.

In the bound on the size of $\mathbb P_c(\mathbb F)$ proofs in terms of their lines, the
hypotheses that $F$ and $G$ are circuits come from the source. They are redundant: a
$\mathbb P_c(\mathbb F)$ proof of $F = G$ already makes $F$ and $G$ circuits, since each of its
lines is an equation between circuits and $F = G$ is its last line.

## References

* Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities", *SIAM Journal
  on Computing*, 2015 (conference version STOC 2012), https://doi.org/10.1137/130917788;
  numbering as in arXiv:1112.6265v2 (Section 1.1, definitions of the systems, Proposition 1,
  Proposition 2 and Remark 3).
-/

@[expose] public section

namespace Cslib.Logic.ArithmeticProofSystems

universe u v

/-- **Soundness and completeness of $\mathbb P_f(\mathbb F)$.** For every field $\mathbb F$, every
type $V$ of variables and all formulas $F, G$ over $\mathbb F$ with variables in $V$,
$\mathbb P_f(\mathbb F)$ proves $F = G$ if and only if $\widehat F = \widehat G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1,
Proposition 1). -/
public theorem_wanted pfProves_iff_poly_eq {𝔽 : Type u} [Field 𝔽] {V : Type v}
    (F G : PreCircuit 𝔽 V) (hF : F.IsFormula) (hG : G.IsFormula) :
    PfProves F G ↔ F.poly = G.poly

/-- **Soundness and completeness of $\mathbb P_c(\mathbb F)$.** For every field $\mathbb F$, every
type $V$ of variables and all circuits $F, G$ over $\mathbb F$ with variables in $V$,
$\mathbb P_c(\mathbb F)$ proves $F = G$ if and only if $\widehat F = \widehat G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1,
Proposition 1). -/
public theorem_wanted pcProves_iff_poly_eq {𝔽 : Type u} [Field 𝔽] {V : Type v}
    (F G : PreCircuit 𝔽 V) (hF : F.IsCircuit) (hG : G.IsCircuit) :
    PcProves F G ↔ F.poly = G.poly

/-- **$\mathbb P_c(\mathbb F)$ and extended $\mathbb P_f(\mathbb F)$ simulate each other.** For
every field $\mathbb F$ and every type $V$ of variables there is a polynomial $p$ with
natural-number coefficients such that, for all formulas $F, G$ over $\mathbb F$ with variables
in $V$, every $\mathbb P_c(\mathbb F)$ proof of $F = G$ of size $s$ yields an extended
$\mathbb P_f(\mathbb F)$ proof of $F = G$ of size at most $p(s)$, and every extended
$\mathbb P_f(\mathbb F)$ proof of $F = G$ of size $s$ yields a $\mathbb P_c(\mathbb F)$ proof of
$F = G$ of size at most $p(s)$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1,
Proposition 2(i), p. 6). The source does not prove it. Reading its size bounds as upper bounds,
by a polynomial with natural-number coefficients for each field and type of variables, is
derived here. -/
public theorem_wanted exists_poly_pc_extPf_simulation (𝔽 : Type u) [Field 𝔽] (V : Type v) :
    ∃ p : Polynomial ℕ, ∀ F G : PreCircuit 𝔽 V, F.IsFormula → G.IsFormula →
      (∀ π : List (Equation 𝔽 V), IsPcProofOf π F G →
        ∃ π' : List (Equation 𝔽 (V ⊕ ℕ)), IsExtPfProofOf π' F G ∧
          proofSize π' ≤ p.eval (proofSize π)) ∧
      ∀ π' : List (Equation 𝔽 (V ⊕ ℕ)), IsExtPfProofOf π' F G →
        ∃ π : List (Equation 𝔽 V), IsPcProofOf π F G ∧ proofSize π ≤ p.eval (proofSize π')

/-- **Size of $\mathbb P_c(\mathbb F)$ proofs in terms of their lines.** For every field
$\mathbb F$ and every type $V$ of variables there is a polynomial $q$ in two variables with
natural-number coefficients such that, for every $s \in \mathbb N$ and all circuits $F, G$ of
size at most $s$, every $\mathbb P_c(\mathbb F)$ proof of $F = G$ with $k$ lines yields a
$\mathbb P_c(\mathbb F)$ proof of $F = G$ of size at most $q(s, k)$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1,
Proposition 2(ii), p. 7), including its hypotheses that $F$ and $G$ are circuits. The source
does not prove it. Reading its size bounds as upper bounds, by a polynomial with natural-number
coefficients for each field and type of variables, is derived here. -/
public theorem_wanted exists_poly_pc_proofSize_le (𝔽 : Type u) [Field 𝔽] (V : Type v) :
    ∃ q : MvPolynomial (Fin 2) ℕ, ∀ (s : ℕ) (F G : PreCircuit 𝔽 V) (_hF : F.IsCircuit)
      (_hG : G.IsCircuit), F.size ≤ s → G.size ≤ s →
      ∀ π : List (Equation 𝔽 V), IsPcProofOf π F G →
        ∃ π' : List (Equation 𝔽 V), IsPcProofOf π' F G ∧
          proofSize π' ≤ MvPolynomial.eval ![s, numLines π] q

end Cslib.Logic.ArithmeticProofSystems
