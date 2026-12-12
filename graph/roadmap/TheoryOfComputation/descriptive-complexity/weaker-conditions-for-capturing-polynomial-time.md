# Weaker conditions for capturing polynomial time

Let $\mathcal L$ be a [logic](logics-and-capturing-polynomial-time.md), that is, satisfy (L1) and (L2). Besides the condition (C2) on a logic that captures PTIME, the following conditions on the evaluation of $\mathcal L$-sentences are considered, for every vocabulary $\tau$:

- (C2') there is a computable function that associates with every $\mathcal L$-sentence $\varphi\in\mathcal L[\tau]$ an algorithm $M$ such that $M$ decides the query $Q_\varphi$ in polynomial time (without an explicit polynomial clock);
- (C2'') every Boolean query definable in $\mathcal L$ is decidable in polynomial time (without computing an evaluating algorithm from the sentence).

Obviously (C2) implies (C2'). In the presence of (L1), (L2) and (C1), Grohe (LICS 2008, author copy) states that it is an open question whether (C2') implies (C2); this page does not certify its present status. Chandra and Harel's question for a recursive enumeration of the PTIME queries is equivalent to Gurevich's question whether some logic captures PTIME, except that (C2) is replaced by (C2'). The condition (C2'') is too weak for the database application of the question, since it does not give the system a way to find an efficient algorithm for a given query.

*Capturing on a class.* Let $\mathcal C$ be a class of structures closed under isomorphism. A logic $\mathcal L$ *captures PTIME on $\mathcal C$* if for every vocabulary $\tau$:

- (C1)$_{\mathcal C}$ for every Boolean query $Q$ decidable in PTIME there is an $\mathcal L$-sentence $\varphi$ such that for all structures $\mathfrak A\in\mathcal C$, $\mathfrak A\models\varphi$ iff $\mathfrak A\in Q$; and
- (C2)$_{\mathcal C}$ there is a computable function that associates with every $\mathcal L$-sentence $\varphi\in\mathcal L[\tau]$ a polynomial $p(X)$ and an algorithm $M$ that, given a $\tau$-structure $\mathfrak A\in\mathcal C$, decides whether $\mathfrak A\models_{\mathcal L}\varphi$ in time $p(|\mathfrak A|)$.

If $\mathcal C$ is decidable in PTIME, (C1)$_{\mathcal C}$ is equivalent to the simpler condition that every Boolean query $Q\subseteq\mathcal C$ decidable in PTIME is definable in $\mathcal L$.

## Depends on

- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)

## Proof depends on

None.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: sections "Logics capturing PTIME" (the conditions (C2'), (C2''), the remark that (C2) implies (C2'), that the converse is open, and the relation to Chandra and Harel's question) and "Capturing PTIME on classes of structures" (the conditions (C1)$_{\mathcal C}$ and (C2)$_{\mathcal C}$).
