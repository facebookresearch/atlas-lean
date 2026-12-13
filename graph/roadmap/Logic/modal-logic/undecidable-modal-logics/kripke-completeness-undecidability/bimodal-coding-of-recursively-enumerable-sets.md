# A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set

Let $\mathcal L_2$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1, 2\}$, write $\mathbf K_2$ for $\mathbf K_{\{1, 2\}}$, and write $\mathbf K_2 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_2$. For every recursively enumerable set $C$ of positive integers there are a formula $\beta \in \mathcal L_2$ and a computable sequence $\alpha_1, \alpha_2, \ldots$ of formulas of $\mathcal L_2$ such that:

1. for every positive integer $n$, $n \in C$ if and only if $\alpha_n$ is a thesis of $\mathbf K_2 \oplus \{\beta\}$;
2. for every [connected](connected-general-frame.md), [refined](refined-general-frame.md) [general frame](general-frames-for-polymodal-logics.md) $(\mathbf W, P)$ for $\mathbf K_2$ on which $\beta$ is valid, and every positive integer $n$, $\alpha_n$ is valid on $(\mathbf W, P)$ or $\neg\alpha_n$ is valid on $(\mathbf W, P)$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a sequence of formulas is *computable* when a multi-stack machine, in the sense of [decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), computes the code of its $n$-th formula from $n$.

## Remarks

The source states: "LEMMA. If $C$ is a recursively enumerable set, then there is a formula $\beta$ of $K_2$ and a recursive sequence $\alpha_1, \alpha_2, \ldots$ of formulas of $K_2$ such that (\*) and (\*\*) hold." (Thomason, p. 343), where (\*) is "$(\forall n)(n \in C \Leftrightarrow K_m(\beta) \vdash \alpha_n)$" and (\*\*) is the condition that "if $(W, P)$ is any connected, refined, general frame for $K_m$ and $(W, P) \models \beta$ then, for each $n$, $(W, P) \models \alpha_n$ or $(W, P) \models \neg\alpha_n$" (p. 343), here with $m = 2$; "If $S = \{1, \ldots, m\}$ we write $\mathrm{Fla}_m$ and $K_m$ for $\mathrm{Fla}_S$ and $K_S$ respectively." (p. 343).

The source states: "A set $C \subseteq N$ is *recursively enumerable* if there is an effective procedure for generating the members of $C$ (not necessarily in any particular order) and *recursive* if there is an effective procedure for determining of an arbitrary number whether or not it is a member of $C$." (p. 342), with "$N = \{1, 2, \ldots\}$" (p. 341), and "We identify formulas with natural numbers via a suitable Gödel numbering of $\mathrm{Fla}_N$." (p. 343).

The page adds the coding of formulas and the readings of "recursively enumerable" and of a recursive sequence through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)
- [Connected general frame](connected-general-frame.md)
- [Refined general frame](refined-general-frame.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)

## Expansion

The source proves the lemma (pp. 343–344) from two constructions of its reference [7], S. K. Thomason, "Reduction of tense logic to modal logic II", *Theoria* 41 (1975), 154–169, which was not read. First, by Section 4 of [7], for each recursively enumerable set $C$ some $m$, some $\beta \in \mathcal L_m$ and some computable sequence of formulas of $\mathcal L_m$ satisfy condition 1, and, the source states, "examination of this construction reveals" condition 2 (p. 343). Second, "the reduction procedure of [7], Section 2" gives $\beta' \in \mathcal L_1$ and a computable sequence $\alpha'_1, \alpha'_2, \ldots$ in $\mathcal L_1$ satisfying condition 1 such that, on every connected, refined general frame for $\mathbf K_{\{1\}}$ on which $\beta'$ is valid, all valuations give $\alpha'_n$ the same value (p. 343). The source then takes for $\beta$ the conjunction of $\beta'$, $\Box_2 p \to \Box_1 p$ and the S5 axioms for $\Box_2$, and $\alpha_n = \Box_2\alpha'_n$, shows that $\mathbf K_2 \oplus \{\beta\}$ is a conservative extension of $\mathbf K_{\{1\}} \oplus \{\beta'\}$ by giving a general frame for $\mathbf K_{\{1\}}$ on which $\beta'$ is valid the relation $\prec_2 = W \times W$, and obtains condition 2 because $\prec_2 = W \times W$ on every connected, refined general frame on which $\beta$ is valid (pp. 343–344). A good expansion gives the two results of [7] pages of their own and links them.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (the set $N$), p. 342 (recursion-theoretic notions), p. 343 (Gödel numbering, the notation $K_m$, conditions (\*) and (\*\*) and the Lemma), and pp. 343–344 (its proof).
