# Standpoint structures

Let $\langle \mathbf P, \mathbf C, \mathbf S\rangle$ be a signature of [first-order standpoint logic](first-order-standpoint-logic.md). A *(first-order) standpoint structure* for it is a tuple $\mathfrak M = \langle \Delta, \Pi, \sigma, \gamma\rangle$ where

- $\Delta$ is a nonempty set, the *domain* of $\mathfrak M$;
- $\Pi$ is a nonempty set, whose elements are the *precisifications* or *worlds* of $\mathfrak M$;
- $\sigma$ maps each standpoint symbol $s \in \mathbf S$ to a set $\sigma(s) \subseteq \Pi$, with $\sigma(*) = \Pi$ for the universal standpoint $*$;
- $\gamma$ maps each precisification $\pi \in \Pi$ to an ordinary first-order structure $\gamma(\pi)$ over the domain $\Delta$, which interprets each predicate $P \in \mathbf P$ of arity $k$ as a relation $P^{\gamma(\pi)} \subseteq \Delta^k$ and each constant $a \in \mathbf C$ as an element $a^{\gamma(\pi)} \in \Delta$,

such that the constants are rigid: $a^{\gamma(\pi_1)} = a^{\gamma(\pi_2)}$ for all $\pi_1, \pi_2 \in \Pi$ and every $a \in \mathbf C$.

## Depends on

- [Formulae of first-order standpoint logic](first-order-standpoint-logic.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 2.1, Definition 2, p. 367.
