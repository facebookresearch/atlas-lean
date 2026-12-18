# Gödel–Kalmár–Schütte class without equality

Satisfiability is decidable for relational first-order sentences without equality whose prefix has existential quantifiers, exactly two universal quantifiers and then existential quantifiers; such satisfiable sentences have finite models.

**Theorem (Gödel, 1933; Kalmár, 1933; Schütte, 1934).** Let $\varphi = \exists x_1 \cdots \exists x_m \, \forall y_1 \forall y_2 \, \exists z_1 \cdots \exists z_n \, \psi$ be a sentence over a finite relational vocabulary without equality, constants or function symbols, where $\psi$ is quantifier-free. Then $\varphi$ is satisfiable if and only if it has a finite model, of size bounded by a computable function of $|\varphi|$. Hence satisfiability of the Gödel–Kalmár–Schütte class $\exists^* \forall^2 \exists^*$ without equality is decidable. (By a theorem of Goldfarb, the same prefix class with equality has an undecidable satisfiability problem, so the restriction to equality-free sentences cannot be dropped.)

## Expansion

Gödel's proof constructs, from an arbitrary model, a finite model whose elements are labelled by combinatorial types: after Skolemization the inner existentials become binary Skolem functions of the two universal variables, and a counting argument shows that one can choose, for each pair of elements, witnesses among a large but finite set of copies so that all instances of the matrix are satisfied without conflicts; the absence of equality allows duplicating elements freely. Goldfarb's undecidability theorem for the class with identity is a separate result (a reduction from an undecidable tiling-type problem using equality to force functional behaviour) and is not used in this proof.

Key unstated prerequisites needed before this node is ready for formalization:

- Skolemization of the inner existential quantifiers into binary functions
- Gödel's probabilistic-style counting argument for consistent witness choices

## Depends on

None.

## Proof depends on

- [Skolemization preserves satisfiability](../skolemization-preserves-satisfiability.md)

## Sources

- K. Gödel, "Zum Entscheidungsproblem des logischen Funktionenkalküls", Monatshefte für Mathematik und Physik 40 (1933), 433–443, [doi:10.1007/BF01708881](https://doi.org/10.1007/BF01708881) (main theorem, the equality-free class).
- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", Journal of Symbolic Logic 49(4) (1984), 1237–1252, [doi:10.2307/2274274](https://doi.org/10.2307/2274274) (undecidability of the class with equality).
