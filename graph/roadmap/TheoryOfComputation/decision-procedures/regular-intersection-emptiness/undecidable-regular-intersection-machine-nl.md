# Regular intersection emptiness for the NL machine language is undecidable

No algorithm decides, given a deterministic finite automaton $A$, whether $L(A)\cap L_{\mathrm{NL}}\ne\varnothing$, where $L_{\mathrm{NL}}$ is the machine language for NL.

For a machine $M$ with input alphabet $\Sigma$, Wolf uses the regular language of words $\langle M\rangle\diamond x\diamond a^n$ with $x\in\Sigma^*$ and $n\ge 0$. This is the candidate language of the reduction, not a convention for membership of a word with an empty unary field in the filter.

## Depends on

- [The machine language for NL](machine-filter-nl.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonemptiness for encoded nondeterministic Turing machines](nonemptiness-of-an-encoded-machine-language.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Computing an encoded DFA from a regular expression](effective-regular-expression-to-encoded-dfa.md)

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, Theorem 1 and its proof (p. 3).
