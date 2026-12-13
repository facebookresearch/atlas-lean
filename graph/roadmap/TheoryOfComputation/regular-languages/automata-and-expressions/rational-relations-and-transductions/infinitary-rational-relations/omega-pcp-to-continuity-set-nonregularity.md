# From regular-language ω-PCP to nonregularity of continuity sets

There is a total computable injective map $\Theta:\mathbb N\to\mathbb N$ such that $\Theta(e)$ always codes a functional Büchi transducer. The code $e$ represents an instance of the [infinite Post correspondence problem in a regular ω-language](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md) with a solution if and only if the partial ω-rational function coded by $\Theta(e)$ has a **nonregular** continuity set. Here continuity is relative to its domain, and regular means accepted by a Büchi automaton. A code that does not represent an instance is on the regular side.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Infinite PCP in a regular ω-language](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Relative continuity in the prefix topology](../continuous-at-subtype-iff-prefix.md)
- [Regular languages over a finite alphabet are context-free](../../../../context-free-languages/grammars-and-pushdown-automata/is-context-free.md)
- [Intersection of a context-free language with a regular language](../../../../context-free-languages/closure-and-pumping/closure-properties-of-context-free-languages/inf-is-regular.md)
- [Context-free languages are closed under letter maps](../../../../context-free-languages/closure-and-pumping/closure-properties-of-context-free-languages/map.md)
- [Closure of context-free languages under union](../../../../context-free-languages/closure-and-pumping/closure-properties-of-context-free-languages/add.md)
- [Finite languages are context-free](../../../../context-free-languages/closure-and-pumping/closure-properties-of-context-free-languages/of-finite.md)
- [The language $a^n b^n c^n$ is not context-free](../../../../context-free-languages/closure-and-pumping/non-closure-of-context-free-languages/anbncn-lang-not-is-context-free.md)

## Proof outline

Use two disjoint alphabets: three new letters for a nonempty finite prefix, and the index and control letters for the infinite tail. The control projection of the tail selects between two output rules according to whether its letter $a$ occurs infinitely often. These alternatives are both dense in the control-word space, with the index projection held fixed. In addition to the corresponding output for the infinite index word, each rule produces its own output for the finite prefix. Use fresh output letters $c,d$ for that prefix so that the finite outputs and infinite outputs must agree separately. The prefix uses the fixed domino lists $(c^2,d,d)$ and $(c,c,d^2)$, while the tail uses the input instance. The relative continuity set is therefore $T\cdot R$, with $T$ the renamed nonempty finite solutions of the fixed instance and $R$ the tails whose index projection solves the input instance. If $R$ is empty, the continuity set is empty and regular.

For a nonempty $R$, fix one $y\in R$. If $T\cdot R$ were Büchi-recognizable, its section $\{u\in D^+:uy\in T\cdot R\}$, where $D=\{d_1,d_2,d_3\}$ is the prefix alphabet, would be a regular finite-word language: use the Büchi automaton's transitions on $D$ and make final exactly those states from which it has an accepting run on $y$. The alphabets are disjoint, so the section is exactly $T$. But on the regular slice $d_1^+d_2^+d_3^+$, a word $d_1^id_2^jd_3^k$ gives outputs $c^{2i}d^{j+k}$ and $c^{i+j}d^{2k}$, which agree precisely when $i=j=k$. The part of $T$ in this slice is exactly $\{d_1^id_2^id_3^i:i\ge1\}$. This language is not context-free: renaming its three letters to $a,b,c$ and adjoining the empty word gives $\{a^nb^nc^n:n\ge0\}$, which is not context-free. If $T$ were regular it would be context-free, as would its intersection with the regular slice, a contradiction. The argument does not require the displayed families in the paper to exhaust all finite solutions; concatenating solutions can give others.

For totality on all codes, use an empty-domain transducer if $e$ is not a valid instance code, which is decidable. In both cases add enough unreachable states that the exponent of $2$ in the number of states is exactly $e+1$. The output code then determines $e$, and the padding leaves the accepted relation unchanged.

## Sources

- O. Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7):1481–1497 (2012), [DOI](https://doi.org/10.1142/S0129054112400606). Locators in [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1): proofs of Theorems 4.6 and 4.9, especially the finite prefix construction and its injective coding.
