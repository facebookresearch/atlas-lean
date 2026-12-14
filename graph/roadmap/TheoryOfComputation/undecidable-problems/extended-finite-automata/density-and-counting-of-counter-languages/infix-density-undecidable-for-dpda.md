# Density is undecidable for deterministic pushdown languages

It is undecidable whether every word over the alphabet is an infix of a word accepted by a given deterministic pushdown automaton.

**Theorem.** It is undecidable, given a [deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md) accepting $L \subseteq \Sigma^*$, whether $L$ is [infix-dense](prefix-suffix-and-infix-dense-languages.md).

The deterministic automaton needs an unrestricted pushdown: for reversal-bounded nondeterministic pushdown automata infix-density is decidable.

The reduction is from the halting problem. The source fixes a unary language that is recursively enumerable but not decidable, a deterministic Turing machine $Z$ accepting it that accepts an input exactly when it halts on it, and an input $a^d$; it builds a [witness language](the-pushdown-witness-language.md) over an alphabet made of the states and worktape letters of $Z$, a separator and three further letters, for which its proof proposes a [deterministic pushdown automaton](pushdown-witness-for-infix-density.md), a construction with steps still open here; the source further claims, with the converse still open here, that this language is [infix-dense exactly when every word shaped like a halting computation of $Z$ on $a^d$ has a wrong step](infixes-of-the-pushdown-witness.md), which is exactly when [$Z$ does not halt on $a^d$](faulty-histories-and-halting.md).

## Depends on

- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A deterministic pushdown automaton for the infix-density witness](pushdown-witness-for-infix-density.md)
- [Infixes of the pushdown witness language](infixes-of-the-pushdown-witness.md)
- [Faulty histories and halting](faulty-histories-and-halting.md)

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 (infix-density of $\mathrm{DPDA}$ languages) in Section 3 with its proof, and Proposition 10 (decidability of infix-density for reversal-bounded $\mathrm{NPDA}$ languages) in the same section.
