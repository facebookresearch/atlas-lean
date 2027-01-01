# Universality of non-guessing two-support nominal automata

Let $\mathbb A$ be a countably infinite set of equality atoms. Consider nondeterministic nominal automata over $\Sigma=\Sigma_0\times\mathbb A$, where $\Sigma_0$ is a finite nonempty set of tags fixed by all permutations of the atoms. Each state has least support of size at most two. The automata are non-guessing: initial states have empty support, and on reading a letter with atom $a$, a transition from $q$ to $q'$ satisfies $\mathrm{supp}(q')\subseteq\mathrm{supp}(q)\cup\{a\}$.

There is no algorithm that, given a finite representation of such an automaton $\mathcal A$ including its alphabet, decides whether $\mathcal L(\mathcal A)=\Sigma^*$. Universality includes acceptance of the empty word. In particular, universality is undecidable for nondeterministic non-guessing nominal automata over nonempty orbit-finite alphabets without the bound on state supports.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Least finite support of an element](../../../../ComputerScience/programming-language-semantics/nominal-sets/supp.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): undecidability of halting from zero counters.
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md): the instruction format.
- [Checking equality of successive counter lists without guessing](checking-equality-of-successive-counter-lists-without-guessing.md)
- [Deterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md): checking the sequence of tags.
- [Multi-stack decidable predicates are exactly the computable predicates](../../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

The reduction for states supported by at most two atoms is derived here. The reference below gives context, not a verified original proof of undecidability.

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; in the numbering of arXiv:1910.11666v7, Proposition 5.3 and its proof (not read; unverified), which uses the undecidability of universality and credits it to Bojańczyk.
