# Weaker conditions for capturing polynomial time

Let $\mathcal L$ be a [logic](logics-and-capturing-polynomial-time.md), that is, satisfy (L1) and (L2). Besides the condition (C2) on a logic that captures PTIME, the following conditions on the evaluation of $\mathcal L$-sentences are considered, for every finite relational vocabulary $\tau$:

- (C2') there is a computable function that associates with every $\mathcal L$-sentence $\varphi\in\mathcal L[\tau]$ an algorithm $M$ such that $M$ decides the query $Q_\varphi$ in polynomial time (without an explicit polynomial clock);
- (C2'') every Boolean query definable in $\mathcal L$ is decidable in polynomial time (without computing an evaluating algorithm from the sentence).

## Remarks

The source's claims beyond the statement above, all in the section "Logics capturing PTIME" (Grohe). On Chandra and Harel's question: "This question is equivalent to Chandra and Harel’s question for a recursive enumeration of all PTIME queries, except that condition (C2) needs to be replaced by the following slight modification:", followed there by the condition (C2'). On the converse: "Obviously, (C2) implies (C2’); it is an open question whether the converse also holds (in the presence of (L1), (L2), and (C1))." On the condition (C2''): "Note that, at least for the database application mentioned above, condition (C2”) is too weak: It is not enough to know that a query given to the database system can be answered efficiently by some algorithm, the system also needs to be able to to find such an algorithm. This is what condition (C2’) guarantees."

## Depends on

- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)

## Proof depends on

None.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: section "Logics capturing PTIME" (the conditions (C2') and (C2'')).
