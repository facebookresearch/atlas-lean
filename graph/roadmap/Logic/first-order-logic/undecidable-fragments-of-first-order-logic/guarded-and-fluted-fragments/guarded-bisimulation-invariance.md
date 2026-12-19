# Guarded formulas are invariant under guarded bisimulation

Every formula of the guarded fragment has the same truth value at guarded bisimilar tuples of relational structures; in particular, guarded sentences cannot distinguish guarded bisimilar structures.

**Corollary (Grädel and Otto).** Let $\sigma$ be a purely relational signature with equality, let $\mathfrak A$ and $\mathfrak B$ be $\sigma$-structures with nonempty universes, let $k \ge 0$, and let $\varphi(x_1, \dots, x_k)$ be a formula of the [guarded fragment](guarded-fragment.md) $\mathrm{GF}$ over $\sigma$ whose free variables are among the distinct variables $x_1, \dots, x_k$. For any tuples $\mathbf a = (a_1, \dots, a_k) \in A^k$ and $\mathbf b = (b_1, \dots, b_k) \in B^k$ such that $\mathfrak A, \mathbf a$ and $\mathfrak B, \mathbf b$ are [guarded bisimilar](guarded-bisimulation.md) ($\mathfrak A, \mathbf a \sim_{\mathrm g} \mathfrak B, \mathbf b$),

$$
\mathfrak A, \mathbf a \models \varphi \quad\text{if and only if}\quad \mathfrak B, \mathbf b \models \varphi ,
$$

where $\mathfrak A, \mathbf a \models \varphi$ denotes satisfaction of $\varphi$ in $\mathfrak A$ under any variable assignment sending $x_j$ to $a_j$ for each $1 \le j \le k$ (and likewise for $\mathfrak B, \mathbf b \models \varphi$). In particular, for every sentence $\varphi$ of $\mathrm{GF}$ (the case $k = 0$), if $\mathfrak A \sim_{\mathrm g} \mathfrak B$, then $\mathfrak A \models \varphi$ if and only if $\mathfrak B \models \varphi$.

## Remarks

The statement is Corollary 1.13 of Grädel and Otto (Section 1.3.3, p. 14), for the guarded fragment $\mathrm{GF}$ (Section 1.3.1, Definition 1.10, p. 12) and guarded bisimulation equivalence $\sim_{\mathrm g}$ (Section 1.3.2, Definition 1.11 and footnote 2, pp. 13–14). In Grädel and Otto, Definition 1.10 (p. 12) takes any atomic formula containing the listed variables as a guard, equalities included (footnote 1 on p. 12 adds $z = z$ for a single variable), matching the guards of the [guarded fragment](guarded-fragment.md) page, which assumes nonempty universes.

The source's claims beyond the statement above. Grädel and Otto obtain Corollary 1.13 from Theorem 1.12 (the guarded Ehrenfeucht–Fraïssé and Karp theorems: over finite relational vocabularies, $\mathfrak A, \mathbf a \sim^\ell_{\mathrm g} \mathfrak B, \mathbf b$ if and only if $\mathfrak A, \mathbf a \equiv^\ell_{\mathrm{GF}} \mathfrak B, \mathbf b$ for every $\ell \in \mathbb N$, and without restricting vocabulary size, $\mathfrak A, \mathbf a \sim_{\mathrm g} \mathfrak B, \mathbf b$ if and only if $\mathfrak A, \mathbf a \equiv^\infty_{\mathrm{GF}} \mathfrak B, \mathbf b$, Section 1.3.2, p. 14), and state Theorem 1.14 (attributing it to H. Andréka, J. van Benthem and I. Németi, *Modal languages and bounded fragments of predicate logic*, *J. Philos. Logic* 27 (1998), pp. 217–274 (not read; unverified)): a first-order formula $\varphi(\mathbf x)$ over a relational vocabulary is invariant under guarded bisimulation if and only if it is logically equivalent to a formula of $\mathrm{GF}$ (Section 1.3.3, p. 14; References, p. 30).

## Depends on

- [Guarded fragment of first-order logic](guarded-fragment.md)
- [Guarded bisimulation](guarded-bisimulation.md)

## Proof depends on

None.

## Sources

- E. Grädel and M. Otto, "The Freedoms of (Guarded) Bisimulation", in A. Baltag and S. Smets (eds.), *Johan van Benthem on Logic and Information Dynamics*, Outstanding Contributions to Logic 5, Springer International Publishing Switzerland, 2014, Chapter 1, pp. 3–31, [doi:10.1007/978-3-319-06025-5_1](https://doi.org/10.1007/978-3-319-06025-5_1); read in the author's copy at <https://logic.rwth-aachen.de/pub/graedel/FreedomBisimulation.pdf>, whose published page numbers are used: Section 1.3.1, Definitions 1.9 and 1.10 and footnote 1, p. 12, Section 1.3.2, Definition 1.11, footnote 2 and Theorem 1.12, pp. 13–14, Section 1.3.3, Corollary 1.13 and Theorem 1.14, p. 14, and References, p. 30.
