# The patch blueprint of a set of punctured tiles

From a set of punctured tiles with finite local complexity and two positive integers $K$ and $L$, the patch blueprint has as states the patches of radius $K\rho$ about the origin of the punctured tilings, as generators the moves from a patch to one of its nearby tiles, and as relations the pairs of short words with the same initial state and the same displacement.

Let $\mathcal{P}$ be a set of [punctured tiles](punctured-tiles-and-finite-local-complexity.md) of $\mathbb{R}^d$ with finite local complexity such that $\Omega(\mathcal{P}) \ne \varnothing$, let $\rho = \inf\{ r > 0 : p \subseteq B_r \text{ for all } p \in \mathcal{P} \}$, and let $K$ and $L$ be positive integers.

- **States.** $M = \{ T \sqcap B_{K\rho} : T \in \Omega_\circ(\mathcal{P}) \}$, the patches of radius $K\rho$ of punctured tilings; it is finite by finite local complexity.
- **Generators.** $S = \{ (m, v) \in M \times \mathbb{R}^d : 0 < \|v\| \le 3\rho \text{ and } v = \mathrm{pos}(t) \text{ for a tile } t \text{ of } m \}$. A generator $s = (m, v)$ has initial state $\mathfrak{i}(s) = m$, *valuation* $\mathrm{val}(s) = v$ and possible final states

    $$
    \mathfrak{t}(s) = \{ m' \in M : m' + \mathrm{val}(s) \text{ matches } m \text{ in } B_{K\rho}(0) \cap B_{K\rho}(\mathrm{val}(s)) \}.
    $$

    The valuation extends to words by $\mathrm{val}(\varepsilon) = 0$ and $\mathrm{val}(s_1 \cdots s_n) = \sum_{i=1}^n \mathrm{val}(s_i)$.
- **Relations.** $R = \{ (w, w') \in S^* \times S^* : |w| + |w'| \le L,\ \mathfrak{i}(w) = \mathfrak{i}(w') \text{ and } \mathrm{val}(w) = \mathrm{val}(w') \}$, a finite set. The source defines initial states only for nonempty words and leaves $\mathfrak{i}(\varepsilon)$ undefined; the condition $\mathfrak{i}(w) = \mathfrak{i}(w')$ is read as applying only when both words are nonempty, so $R$ also contains $(w, \varepsilon)$ and $(\varepsilon, w)$ whenever $|w| \le L$ and $\mathrm{val}(w) = 0$. Under the other reading, that both words must be nonempty, the empty word would be equivalent to no other word, its vertex would have no incoming edge, and no model graph would be strongly connected, while the source's arguments identify words of equal valuation, the empty word included.

The *patch blueprint* of $\mathcal{P}$ is the finitely presented [blueprint](blueprints-and-their-models.md) $\Gamma(\mathcal{P}, K, L) = (M, S, \mathfrak{i}, \mathfrak{t}, R)$ (Definition 6.2 of the source).

The source writes the condition on generators as $v = \mathrm{pos}(t)$ for some $t \in M$; it is read here as a tile $t$ of the patch $m$, the tile the generator moves to. It states the definition without the hypothesis $\Omega(\mathcal{P}) \ne \varnothing$; without it $M$ can be empty, while a blueprint has a nonempty set of states. The bound $3\rho$ on the valuations, rather than the $2\rho$ that reaches every adjacent tile, leaves room to follow a segment through the tiles (Lemma 6.4).

## Depends on

- [Punctured tiles, their tilings and finite local complexity](punctured-tiles-and-finite-local-complexity.md)
- [Blueprints, their models and model graphs](blueprints-and-their-models.md)

## Proof depends on

None.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Section 6.2 (A blueprint for punctured geometric tilings), the states, generators, valuation and relations defined there, and Definition 6.2.
