# The patch blueprint of a set of punctured tiles

From a set of punctured tiles with finite local complexity and two positive integers $K$ and $L$, the patch blueprint has as states the patches of radius $K\rho$ about the origin of the punctured tilings, as generators the moves from a patch to one of its nearby tiles, and as relations the pairs of words of combined length at most $L$ that have the same displacement and, if neither word is empty, the same initial state.

Let $\mathcal{P}$ be a set of [punctured tiles](punctured-tiles-and-finite-local-complexity.md) of $\mathbb{R}^d$ with finite local complexity such that $\Omega(\mathcal{P}) \ne \varnothing$, let $\rho = \inf\{ r > 0 : p \subseteq B_r \text{ for all } p \in \mathcal{P} \}$, and let $K$ and $L$ be positive integers.

- **States.** $M = \{ T \sqcap B_{K\rho} : T \in \Omega_\circ(\mathcal{P}) \}$, the patches of radius $K\rho$ of punctured tilings; it is finite by finite local complexity.
- **Generators.** $S = \{ (m, v) \in M \times \mathbb{R}^d : 0 < \|v\| \le 3\rho \text{ and } v = \mathrm{pos}(t) \text{ for a tile } t \text{ of } m \}$. A generator $s = (m, v)$ has initial state $\mathfrak{i}(s) = m$, *valuation* $\mathrm{val}(s) = v$ and possible final states

    $$
    \mathfrak{t}(s) = \{ m' \in M : m' + \mathrm{val}(s) \text{ matches } m \text{ in } B_{K\rho}(0) \cap B_{K\rho}(\mathrm{val}(s)) \}.
    $$

    The valuation extends to words by $\mathrm{val}(\varepsilon) = 0$ and $\mathrm{val}(s_1 \cdots s_n) = \sum_{i=1}^n \mathrm{val}(s_i)$.
- **Relations.** $R = \{ (w, w') \in S^* \times S^* : |w| + |w'| \le L,\ \mathrm{val}(w) = \mathrm{val}(w'), \text{ and } \mathfrak{i}(w) = \mathfrak{i}(w') \text{ when both words are nonempty} \}$, a finite set. The empty word has no initial state; it is related to every word of length at most $L$ with valuation $0$.

The *patch blueprint* of $\mathcal{P}$ is the finitely presented [blueprint](blueprints-and-their-models.md) $\Gamma(\mathcal{P}, K, L) = (M, S, \mathfrak{i}, \mathfrak{t}, R)$ (Definition 6.2 of the source).

## Depends on

- [Punctured tiles, their tilings and finite local complexity](punctured-tiles-and-finite-local-complexity.md)
- [Blueprints, their models and model graphs](blueprints-and-their-models.md)

## Proof depends on

None.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Section 6.2 (A blueprint for punctured geometric tilings), the states, generators, valuation and relations defined there, and Definition 6.2.
