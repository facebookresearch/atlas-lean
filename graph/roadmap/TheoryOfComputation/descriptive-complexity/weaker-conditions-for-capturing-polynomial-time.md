# Weaker conditions for capturing polynomial time

Let $\mathcal L$ be a [logic](logics-and-capturing-polynomial-time.md), that is, satisfy (L1) and (L2). Besides the condition (C2) on a logic that captures PTIME, the following conditions on the evaluation of $\mathcal L$-sentences are considered, for every finite relational vocabulary $\tau$:

- (C2') there is a computable function that associates with every $\mathcal L$-sentence $\varphi\in\mathcal L[\tau]$ an algorithm $M$ such that $M$ decides the query $Q_\varphi$ in polynomial time (without an explicit polynomial clock);
- (C2'') every Boolean query definable in $\mathcal L$ is decidable in polynomial time (without computing an evaluating algorithm from the sentence).

## Depends on

- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)

## Proof depends on

None.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: section "Logics capturing PTIME" (the conditions (C2') and (C2'')).
