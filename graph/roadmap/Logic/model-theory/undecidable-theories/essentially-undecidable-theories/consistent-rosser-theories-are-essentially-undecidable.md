# Consistent Rosser theories are essentially undecidable

In any logic with the cut rule, a consistent theory that strongly separates every pair of disjoint recursively enumerable sets by $\Sigma_1$-formulas is essentially undecidable.

Let $\mathfrak L$ be a logic over the arithmetical language in the sense of Section 2 of the source, with numerals $\overline n$ and $\Sigma_1$-formulas, whose consequence relation satisfies the cut rule. A theory $T$ is *Rosser* in $\mathfrak L$ if for each pair of disjoint recursively enumerable sets $A, B \subseteq \mathbb N$ there is a recursive sequence of $\Sigma_1$-formulas $\varphi_n$ that strongly separates $A$ from $B$: $n \in A$ implies $T \vdash_{\mathfrak L} \varphi_n$, and $n \in B$ implies $T \vdash_{\mathfrak L} \neg\varphi_n$. A theory is *consistent* if it proves no $\Sigma_1$-formula together with its negation, and *essentially undecidable* if it is consistent and every consistent theory extending it is undecidable.

**Theorem (Rosser; Badia, Cintula, Hájek and Tedder).** Every $\mathfrak L$-consistent Rosser theory is essentially undecidable in $\mathfrak L$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [There are recursively inseparable recursively enumerable sets](recursively-inseparable-re-sets-exist.md)

## Proof sketch

Take disjoint recursively enumerable sets $A, B$ that no recursive set separates, and $\Sigma_1$-formulas $\varphi_n$ strongly separating them in $T$. For a consistent theory $S$ extending $T$, the set $X = \{n \mid S \vdash \varphi_n\}$ contains $A$ by the cut rule and is disjoint from $B$ by consistency of $S$; if $S$ were decidable, $X$ would be recursive.

## Sources

- G. Badia, P. Cintula, P. Hájek and A. Tedder, "How Much Propositional Logic Suffices for Rosser's Essential Undecidability Theorem?", *The Review of Symbolic Logic* 15(2):487–504, 2022 (published online 2020), <https://doi.org/10.1017/S175502032000012X>; numbers from arXiv:2006.12275v1, <https://arxiv.org/abs/2006.12275v1>: Section 2, Definitions 2.2 and 2.4 and Theorem 2.5 with its proof.
