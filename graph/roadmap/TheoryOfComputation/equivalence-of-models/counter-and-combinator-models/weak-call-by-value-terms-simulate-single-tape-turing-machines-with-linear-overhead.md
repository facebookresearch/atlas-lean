# Turing machines are simulated by weak call-by-value terms with linear overhead

Let $\mathcal M$ be a machine in the model of [single-tape Turing machines of Dal Lago and Accattoli](single-tape-turing-machines-in-the-model-of-dal-lago-and-accattoli.md) that computes $f : \Sigma^* \to \Sigma^*$ in time $T$ and space $S$, in the sense fixed there. There is a closed term $\overline{\mathcal M}$ of the [weak call-by-value λ-calculus](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) such that for every $x \in \Sigma^*$:

1. $\overline{\mathcal M}\,\ulcorner x \urcorner \succ^* \ulcorner f(x) \urcorner$;
2. $\|\overline{\mathcal M}\,\ulcorner x \urcorner\|_S \in O(|x| + S(|x|))$;
3. $\|\overline{\mathcal M}\,\ulcorner x \urcorner\|_T \in O(|x| + T(|x|))$.

Here $\ulcorner \cdot \urcorner$ is Scott's encoding of strings over $\Sigma = \{a_1, \dots, a_n\}$, given by $\ulcorner \varepsilon \urcorner = \lambda x_1 \dots \lambda x_n . \lambda y . y$ and $\ulcorner a_i r \urcorner = \lambda x_1 \dots \lambda x_n . \lambda y . x_i\, \ulcorner r \urcorner$ and written with de Bruijn indices, and items 2 and 3 hold for all sufficiently long $x$, with constant factors that depend on $\mathcal M$ but not on $x$.

## Expansion

A good expansion adds, from a settling source, pages for what the proof of Theorem 23 takes from Dal Lago and Accattoli's encoding of these machines into the deterministic λ-calculus, through Theorem 5.5 of their note: the deterministic λ-calculus and the uniqueness of its steps; the encodings of symbols, strings and configurations; prepending a symbol in constant time; the conversions between the encodings over $\Sigma$ and over $\Sigma_\Box$; building the initial configuration; extracting the output; simulating one transition and whole executions. It also adds pages for the three facts that Forster, Kunze and Roth state about that construction (p. 13): on its closed terms, its steps are steps of the weak call-by-value λ-calculus; writing its terms with de Bruijn indices causes no overhead; and its space overhead with respect to $\|\cdot\|_S$ is a constant factor.

## Depends on

- [Single-tape Turing machines in the model of Dal Lago and Accattoli](single-tape-turing-machines-in-the-model-of-dal-lago-and-accattoli.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The term lies in Dal Lago and Accattoli's deterministic λ-calculus, on whose terms every weak evaluation strategy gives the same reduction (Forster, Kunze and Roth, p. 13).

## Sources

- Y. Forster, F. Kunze and M. Roth, *The Weak Call-By-Value λ-Calculus is Reasonable for Both Time and Space*, [arXiv:1902.07515v1](https://arxiv.org/abs/1902.07515v1), 2019: Theorem 23 with its proof, and the paragraphs of Section 5 before it (p. 13). Published in Proc. ACM Program. Lang. 4 (POPL), Article 27, 2020; numbering and pages were checked in arXiv v1 only.
- U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic Lambda-Calculus*, [arXiv:1711.10078v1](https://arxiv.org/abs/1711.10078v1), 2017: the construction named in the Expansion (Sections 2–5, pp. 2–15) and Theorem 5.5 (p. 15), whose term the proof of Theorem 23 takes. The source is an unrefereed preprint.
