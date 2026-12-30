# Interpreting a model of a finitely axiomatized essentially undecidable theory gives hereditary undecidability

**Setting.** Let $\mathcal L_1$ and $\mathcal L_2$ be finite first-order languages. As on the page on [essentially undecidable theories](essentially-undecidable-theory.md), a theory in a language is a set of its
sentences, and it is undecidable when the set of codes of its theorems is not decidable; sentences are coded by natural numbers in such a way that the usual
syntactic operations on formulas are computable. An $\mathcal L_2$-theory $T_2$ is *hereditarily undecidable* if every $\mathcal L_2$-theory $T \subseteq T_2$ is undecidable.

An $\mathcal L_1$-structure $M_1$ is *interpretable without parameters* in an $\mathcal L_2$-structure $M_2$ if, for some $n \ge 1$, there are a set $D \subseteq M_2^n$ and a
surjective map $\pi : D \to M_1$ such that the following relations are definable in $M_2$ by $\mathcal L_2$-formulas without parameters:

- the set $D$ and the relation $\pi(a) = \pi(b)$ on $D$;
- for every $k$-ary relation symbol $R$ of $\mathcal L_1$, the relation $R^{M_1}(\pi(a_1), \dots, \pi(a_k))$ on $D$;
- for every $k$-ary function symbol $f$ of $\mathcal L_1$, $k \ge 0$, the relation $f^{M_1}(\pi(a_1), \dots, \pi(a_k)) = \pi(b)$ on $D$, constant symbols being
  the function symbols with $k = 0$.

**Theorem.** Let $T_1$ be an [essentially undecidable](essentially-undecidable-theory.md) $\mathcal L_1$-theory with the same theorems as some finite set of $\mathcal L_1$-sentences, and let
$T_2$ be an $\mathcal L_2$-theory. If some model of $T_1$ is interpretable without parameters in some model of $T_2$, then $T_2$ is hereditarily undecidable.

## Expansion

A good expansion states:

- the computable translation of $\mathcal L_1$-sentences into $\mathcal L_2$-sentences given by the defining formulas of an interpretation, and the finite list of
  $\mathcal L_2$-sentences saying that these formulas define an $\mathcal L_1$-structure;
- in every model of this list, the translation of a sentence holds exactly when the sentence holds in the $\mathcal L_1$-structure defined there;
- a decidable theory contained in $T_2$ would give a consistent decidable extension of $T_1$.

## Depends on

- [Essentially undecidable theory](essentially-undecidable-theory.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

The theorem is derived here, for the notion of interpretation stated above. Earlier statements:

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73, arXiv:2210.12729v4, Theorem 1.6, where it is used without proof (not read; unverified).
- Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, "Elementary theories", *Russian Mathematical Surveys* 20(4) (1965), 35–105, pp. 87–89 (not read; unverified).
