# Straight-line satisfiability is EXPSPACE-hard with functional transducers

Satisfiability is already EXPSPACE-hard when every transducer in the straight-line constraint realizes a partial function. A partial function has at most one output per input and need not be defined on every input; the input constraint still allows concatenation and NFA membership tests.

For a fixed deterministic Turing machine $M$ working in space $2^{cn}$ on inputs of length $n$ (for a fixed constant $c$), the lower-bound construction reduces acceptance of $w$ to satisfiability of an explicitly written straight-line constraint $\varphi_w$ in polynomial time. Polynomial padding covers space bounds of the form $2^{p(n)}$ for any fixed polynomial $p$. It chooses a word $x$ for a proposed sequence of configurations from the input to an accepting one, with each tape address encoded in binary and each configuration separated from the next by a delimiter. A polynomial list of regular tests on $x$ checks the binary address progression and the initial and final configurations, not the succession of configurations itself.

To check succession, the construction first uses concatenation and deletion transductions to group the consecutive address triples into six residue classes of their center addresses, so triples grouped together in each copy do not overlap. Repeated doubling and alternate-block deletion then separate the triples within those classes until each retained track contains the same address neighborhood from every configuration in order. There are exponentially many tracks in the resulting word, but only polynomially many straight-line assignments and explicitly written transducer states. A finite automaton checks the local transition rule between successive configurations for each retained track, restarting its check at the track delimiters. Acceptance of all tests is equivalent to an accepting computation of $M$ on $w$. The deletion transductions used by this reduction are functional; the lower bound does not rely on choosing different output words for the same input.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [Rational relations and transducers](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.3 and appendix “Proof of the lower bound of Theorem 5” (binary-addressed configurations, copy and deletion construction, and local tests).
- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, “Decision procedures for path feasibility of string-manipulating programs with complex operations”, POPL 2019, Article 49, doi:[10.1145/3290362](https://doi.org/10.1145/3290362), [full version arXiv:1811.03167v1](https://arxiv.org/abs/1811.03167v1): Section 5.1, paragraph after Proposition 5.4 (the Lin–Barceló reduction uses only functional transducers).
