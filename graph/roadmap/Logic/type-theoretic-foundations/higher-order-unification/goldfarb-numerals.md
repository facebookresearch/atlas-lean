# Goldfarb numerals and the equation that characterises them

This page defines the Goldfarb numerals, the terms of order two that represent the natural numbers, and gives an equation whose solutions behave as these numerals.

Let $a : \alpha$ and $g : \alpha \to \alpha \to \alpha$ be constants and put $S := g\, a$. The *Goldfarb numeral* of $n \in \mathbb N$ is the closed term $[\![n]\!] := \lambda x.\, S^n x$ of type $\alpha \to \alpha$, which is of order two in the sense of [higher-order unification](higher-order-unification-and-its-order.md).

Let $s$ be a $\beta$-normal term of type $\alpha \to \alpha$ in some context, and let $a', b$ be variables of type $\alpha$ not free in $s$. Then

$$
\lambda a' b.\, s\, (S\, a') \equiv_\beta \lambda a' b.\, S\, (s\, a')
$$

holds if and only if there is $n \in \mathbb N$ such that $s[\rho]\, t \equiv_\beta S^n t$ for every renaming $\rho$ of variables and every term $t$ of type $\alpha$. Moreover such an $n$ is computable from $s$.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

None.

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 5, the Goldfarb numerals and Lemma 5.1, Lemmas 5.3 and 5.4 (computing $n$), and Lemma 5.21 with the relation $s \approx [\![n]\!]$ defined before it.
