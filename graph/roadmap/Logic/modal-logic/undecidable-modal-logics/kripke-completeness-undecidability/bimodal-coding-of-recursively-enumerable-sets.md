# A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set

Let $\mathcal L_2$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1, 2\}$, write $\mathbf K_2$ for $\mathbf K_{\{1, 2\}}$, and write $\mathbf K_2 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_2$. For every recursively enumerable set $C$ of positive integers there are a formula $\beta \in \mathcal L_2$ and a computable sequence $\alpha_1, \alpha_2, \ldots$ in $\mathcal L_2$ with the following two properties:

1. for every positive integer $n$, $n \in C$ if and only if $\alpha_n$ is a thesis of $\mathbf K_2 \oplus \{\beta\}$;
2. for every [connected](connected-general-frame.md), [refined](refined-general-frame.md) [general frame](general-frames-for-polymodal-logics.md) $(\mathbf W, P)$ for $\mathbf K_2$ on which $\beta$ is valid, and every positive integer $n$, $\alpha_n$ is valid on $(\mathbf W, P)$ or $\neg\alpha_n$ is valid on $(\mathbf W, P)$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a sequence of formulas is *computable* when a multi-stack machine, in the sense of [decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), computes the code of its $n$-th formula from $n$.

## Remarks

The source's claims beyond the statement above. The source reads recursion-theoretic notions informally: a set of positive integers is recursively enumerable when some effective procedure lists its members, in any order, and recursive when some effective procedure decides membership in it (Thomason, p. 342). Its positive integers form the set $N = \{1, 2, \ldots\}$ (p. 341), and it identifies formulas with natural numbers through a Gödel numbering that it leaves unspecified (p. 343).

The page adds the coding of formulas and the readings of recursive enumerability and of computable sequences through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)
- [Connected general frame](connected-general-frame.md)
- [Refined general frame](refined-general-frame.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)

## Expansion

The source proves the lemma (pp. 343–344) from two constructions of its reference [7], S. K. Thomason, *Reduction of tense logic to modal logic II*, *Theoria* 41 (1975), 154–169, which was not read. First, Section 4 of [7] gives, for each recursively enumerable set $C$, some $m$, some $\beta \in \mathcal L_m$ and some computable sequence of formulas of $\mathcal L_m$ that satisfy condition 1, and the source says that inspecting that construction shows condition 2 as well (p. 343). Second, the reduction procedure of Section 2 of [7] yields $\beta' \in \mathcal L_1$ and a computable sequence $\alpha'_1, \alpha'_2, \ldots$ in $\mathcal L_1$ satisfying condition 1 such that, on every connected, refined general frame for $\mathbf K_{\{1\}}$ on which $\beta'$ is valid, all valuations give $\alpha'_n$ the same value (p. 343). The source then forms $\beta$ by conjoining $\beta'$, $\Box_2 p \to \Box_1 p$ and the S5 axioms for $\Box_2$, sets $\alpha_n = \Box_2\alpha'_n$, shows that $\mathbf K_2 \oplus \{\beta\}$ is a conservative extension of $\mathbf K_{\{1\}} \oplus \{\beta'\}$ by giving a general frame for $\mathbf K_{\{1\}}$ on which $\beta'$ is valid the relation $\prec_2 = W \times W$, and obtains condition 2 since every connected, refined general frame that validates $\beta$ has $\prec_2 = W \times W$ (pp. 343–344). A good expansion gives the two results of [7] pages of their own and links them.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (the set $N$), p. 342 (recursion-theoretic notions), p. 343 (Gödel numbering, the notation $K_m$, conditions (\*) and (\*\*) and the Lemma), and pp. 343–344 (its proof).
