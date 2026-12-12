# Riis: a complexity gap for tree-like resolution

Riis proved a gap theorem for tree-like resolution: propositional translations of a first-order sentence without finite models are either easy or exponentially hard, depending on whether the sentence has an infinite model.

**Theorem (Riis, 2001).** Let $\psi$ be a first-order sentence over a finite relational vocabulary that has no finite model, and for $n \ge 1$ let $\psi_n$ be its standard propositional translation: after Skolemizing $\psi$ into a universal sentence, $\psi_n$ has a variable for every ground relational atom and every ground atom of the graph of a Skolem function over the universe $[n]$, with clauses expressing the ground instances of the universal matrix and the totality of each Skolem function, so that $\psi_n$ is satisfiable exactly when $\psi$ has a model with universe $[n]$. If $\psi$ has no infinite model, then $\psi_n$ has tree-like resolution refutations of size $n^{O(1)}$; if $\psi$ has an infinite model, then every tree-like resolution refutation of $\psi_n$ has size $2^{\Omega(n)}$.

## Expansion

If $\psi$ has no model at all, compactness gives a finite proof of $\neg\psi$ in first-order logic, which translates uniformly into polynomial-size tree-like refutations. If $\psi$ has an infinite model, a Prover–Delayer game for tree-like resolution is used: the Delayer answers queries consistently with a partial embedding into an infinite model, and by a compactness argument can keep the partial assignment consistent for a linear number of rounds while scoring a point per query, which lower bounds tree-like size.

Key unstated prerequisites needed before this node is ready for formalization:

- Propositional translations of first-order sentences over finite universes.
- The Prover–Delayer game characterization of tree-like resolution size.

## Depends on

None.

## Proof depends on

- [Ben-Sasson–Impagliazzo–Wigderson: near-optimal separation of tree-like and general resolution](../../resolution-separations-and-supercritical-tradeoffs/biw-tree-vs-dag.md)

## Sources

- S. Riis, "A complexity gap for tree resolution", Computational Complexity 10(3) (2001), 179–209, [doi:10.1007/s00037-001-8194-y](https://doi.org/10.1007/s00037-001-8194-y) (main theorem, stated in the abstract and Section 1).
