# A choice function resolves a VASS exactly when its choices are language-maximal

A rule that picks transitions on the fly builds accepting runs on all accepted words exactly when each pick keeps every continuation that some other pick would have kept.

**Theorem.** Let $\mathcal{A}$ be an $\varepsilon$-free [vector addition system with states](history-deterministic-vector-addition-systems.md), in either semantics, and for a configuration $c$ write $L(c)$ for the set of words read by accepting runs from $c$. For a letter $a$ let $\mathrm{Post}_a(c)$ be the finite set of configurations reached from $c$ by one transition reading $a$. Let $r$ be a resolver of $\mathcal{A}$, in the sense of the definition: a function that maps each finite run and next letter $a$ to a transition reading $a$ that can be taken from the end of the run, whenever one can be taken, and to no transition otherwise. Call the choices of $r$ *language-maximal* if, whenever $r$ extends a run that it builds from $(q_0, \mathbf{0})$ and that ends in $c$ by a transition reading $a$ that leads to $c'$, every word in $L(d)$ for some $d \in \mathrm{Post}_a(c)$ lies in $L(c')$. Then $r$ builds an accepting run from $(q_0, \mathbf{0})$ on every word of $L(\mathcal{A})$ if and only if all its choices are language-maximal. Consequently a history-deterministic $\varepsilon$-free VASS has such a resolver whose choice depends only on the last configuration of the run and the next letter.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for the two directions of the characterization and for the positional resolvers, each proved for resolvers that may return no transition.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 2, p. 4 (runs, languages of configurations and resolvers), and Appendix A, p. 18 (the sets $\mathrm{Post}_a(s, v)$, language-maximal choices, Proposition 21 with its proof, and the remark after it that resolvers can be taken positional). The source supplies the result for resolvers that always return a transition; its extension to the resolvers of the definition page, which return no transition when none reading the letter can be taken, is derived here.
