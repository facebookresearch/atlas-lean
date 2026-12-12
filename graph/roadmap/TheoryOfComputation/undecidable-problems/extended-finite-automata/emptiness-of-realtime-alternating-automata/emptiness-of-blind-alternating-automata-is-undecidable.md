# Emptiness of blind alternating finite automata is undecidable

No algorithm decides, given a [blind alternating finite automaton](blind-alternating-finite-automata.md), whether some input
is accepted with some certificate.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The [emptiness
problem](is-empty.md) for blind alternating finite automata is undecidable: no algorithm decides,
given a BAFA $B$, whether there are an input $w$ and a certificate $c$ such that $B$
[accepts $w$ with certificate $c$](accepts-with-certificate.md) (Theorem 3.7).

The input alphabet is part of the instance; the reduction uses inputs over $\{0, 1, \kappa\}$
with a separator $\kappa$.

The reduction is from the halting problem for single-tape Turing machines, a halting
configuration playing the part of the accepting last configuration. From a machine $M$ and an
input $x$, let $C_0, \dots, C_n \in \{0,1\}^*$ be the configurations of the computation of
$M$ on $x$, with $C_0$ initial and $C_n$ accepting, which exist exactly when $M$ accepts $x$.
The automaton $B$ accepts only the input $\kappa\kappa C_0 \kappa\kappa C_1 \kappa\kappa
\cdots \kappa\kappa C_n \kappa\kappa$, with the certificate $C_0 \kappa C_1 \kappa \cdots
\kappa C_n$; the doubled separators on the input leave room for the certificate to lag behind
it. At the start $B$ splits universally into two branches. The first checks, block by block,
that the input and the certificate list the same words, with $C_0$ hard-wired in the states.
The second, reading the certificate one block behind the input, checks that each input block
is a legal successor of the previous certificate block — the local changes one step of $M$ can
make are finitely many windows, which the states can hold — and that the last block is
accepting. An input that is not of that form is refuted on one of the branches whatever the
certificate is, so the language of $B$ is nonempty exactly when $M$ accepts $x$.

The comparison of input and certificate in the first branch is the technique of the BAFA for
[the copy language](blind-alternating-automata-recognize-the-copy-language.md).

## Depends on

- [Blind alternating finite automata](blind-alternating-finite-automata.md)
- [Emptiness of a BAFA](is-empty.md)
- [BAFA acceptance with a certificate](accepts-with-certificate.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Informally uses

- [Blind alternating automata recognize the copy language](blind-alternating-automata-recognize-the-copy-language.md)

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Theorem 3.7 and its proof, with Corollary 3.4 for the comparison technique it reuses.
