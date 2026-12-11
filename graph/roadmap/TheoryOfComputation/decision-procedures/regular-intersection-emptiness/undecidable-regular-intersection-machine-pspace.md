# Regular intersection emptiness for the PSPACE machine language is undecidable

No algorithm decides, given a deterministic finite automaton $A$, whether $L(A)\cap L_{\mathrm{PSPACE}}\ne\varnothing$, where $L_{\mathrm{PSPACE}}$ is the machine language for PSPACE.

For a machine $M$ with input alphabet $\Sigma$, Wolf uses the regular language of words $\langle M\rangle\diamond x\diamond a^n$ with $x\in\Sigma^*$ and $n\ge 0$. It meets $L_{\mathrm{PSPACE}}$ if and only if $M$ accepts some input word.

## Depends on

- [The machine language for PSPACE](machine-filter-pspace.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonemptiness of the language of an encoded Turing machine is undecidable](nonemptiness-of-an-encoded-machine-language.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Kleene's theorem](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, Theorem 1 and its proof (p. 3).
