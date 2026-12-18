# Under the coding conditions, n ∈ C exactly when β ∧ ¬αₙ axiomatizes an inconsistent logic

Let $\mathcal L_2$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1, 2\}$, write $\mathbf K_2$ for $\mathbf K_{\{1, 2\}}$, and write $\mathbf K_2 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_2$. Let $C$ be a recursively enumerable set of positive integers, $\beta \in \mathcal L_2$, and $\alpha_1, \alpha_2, \ldots$ a computable sequence in $\mathcal L_2$ with the following two properties:

1. for every positive integer $n$, $n \in C$ if and only if $\alpha_n$ is a thesis of $\mathbf K_2 \oplus \{\beta\}$;
2. for every [connected](connected-general-frame.md), [refined](refined-general-frame.md) [general frame](general-frames-for-polymodal-logics.md) $(\mathbf W, P)$ for $\mathbf K_2$ on which $\beta$ is valid, and every positive integer $n$, $\alpha_n$ is valid on $(\mathbf W, P)$ or $\neg\alpha_n$ is valid on $(\mathbf W, P)$.

Then for every positive integer $n$, $n \in C$ if and only if $\mathbf K_2 \oplus \{\beta \wedge \neg\alpha_n\}$ is inconsistent, that is, equal to $\mathcal L_2$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a sequence of formulas is *computable* when a multi-stack machine, in the sense of [decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), computes the code of its $n$-th formula from $n$.

## Remarks

The source's claims beyond the statement above. The source draws this conclusion in its proof of part (a) of the Theorem, arguing as follows (Thomason, p. 344). If $n \in C$, then $\alpha_n$ is a thesis of $\mathbf K_2 \oplus \{\beta\}$, so $\mathbf K_2 \oplus \{\beta \wedge \neg\alpha_n\}$ is inconsistent. If $n \notin C$, some connected, refined general frame validates $\beta$ but not $\alpha_n$; by condition 2 it then validates $\beta \wedge \neg\alpha_n$, so $\mathbf K_2 \oplus \{\beta \wedge \neg\alpha_n\}$ is consistent. Conditions 1 and 2 are the source's (\*) and (\*\*) for $m = 2$ (p. 343), which the lemma provides: [a bimodal axiom and a computable sequence of formulas that code a recursively enumerable set](bimodal-coding-of-recursively-enumerable-sets.md).

The page adds the coding of formulas and the readings of recursive enumerability and of computable sequences through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)
- [Connected general frame](connected-general-frame.md)
- [Refined general frame](refined-general-frame.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Connected, refined general frames determine a finitely axiomatized normal polymodal logic](connected-refined-frames-determine-the-logic.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 343 (the sets $A_m$ and conditions (\*) and (\*\*)) and p. 344 (the argument in the proof of part (a) of the Theorem).
