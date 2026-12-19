# Universality of register automata reduces to register transducer synthesis

From a nondeterministic register automaton over finite data words one can compute a nondeterministic register automaton specification that the identity realizes if the automaton is universal, and that no register transducer realizes otherwise.

Specifications, register transducers and realizability are as in [register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md); $\mathrm{DW}_f$ is the set of finite data words and $\mathrm{DW}$ the set of infinite ones.

**Lemma (Exibard, Filiot and Reynier).** Given a nondeterministic register automaton $A$ over finite data words, one can compute a specification $S$ defined by a nondeterministic register automaton such that:

1. if $L(A) = \mathrm{DW}_f$, then $S$ is realized by the identity on data words, which a register transducer with one register implements;
2. if $L(A) \neq \mathrm{DW}_f$, then no register transducer realizes $S$.

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof sketch

Let $S = S_1 \cup S_2 \cup T$, where $S_1$ consists of the pairs $(w\#(\sigma_1, d_1)(\sigma_2, d_2)u, w\#(\sigma_2, d_1)(\sigma_1, d_2)u)$ with $w \in \mathrm{DW}_f$, $S_2$ of the pairs $(w\#u, w\#u)$ with $w \in L(A)$, and $T$ is the identity on words outside $\mathrm{DW}_f\#\mathrm{DW}$. Each part is definable by a nondeterministic register automaton, and these are closed under union. If $A$ is universal, the identity is contained in $S$ and has total domain. If $w \notin L(A)$, a realizer must map $w\#(\sigma_1, d_1)(\sigma_2, d_2)u$ to $w\#(\sigma_2, d_1)(\sigma_1, d_2)u$, so it outputs the second label after reading only the first, which fails when $\sigma_1 \neq \sigma_2$.

## Sources

- Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:[10.23638/LMCS-17(1:22)2021](https://doi.org/10.23638/LMCS-17(1:22)2021); numbering of arXiv:1905.03538v5 ([arXiv](https://arxiv.org/abs/1905.03538v5)): Section 3.1, Theorem 3.1 with its proof and the remark before Theorem 3.2.
