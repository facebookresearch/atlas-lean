# Recognizability of a toppling at the origin

There is a Turing machine that, given a periodic configuration of integer chip counts on $\mathbb Z^3$ by its periods and one period box, together with a finite list of added chips, halts exactly when the origin topples at least once. Thus the yes-instances of vertex prediction are recursively enumerable. The machine need not return a negative answer when the origin never topples.

## Proof sketch

Cairns simulates the sandpile and stops upon seeing the origin topple. Number the vertices and inspect them in the order $1,2,1,3,2,1,\ldots$, toppling the current vertex only if it is unstable. This gives a legal sequence (only unstable vertices topple) that is complete (no unstable vertex waits forever). By Lemmas 1–2, every legal complete sequence has the same number $N(0)$ of topplings at the origin, and no legal sequence topples it more often. Thus seeing the origin in some legal sequence is equivalent to $N(0)\ge 1$.

## Depends on

- [Finite data for a periodic-plus-finite sandpile](periodic-plus-finite-sandpile.md)
- [Vertex prediction](vertex-prediction.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The abelian property for legal complete sandpile sequences](sandpile-abelian-property-wanted.md)

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §1.1, Lemmas 1–2 (proved in Appendix A.1, Lemmas 6–7, including the inspection order), §1.6 and the open-problem paragraph after Theorem 4 in §7 (direct simulation of vertex prediction).
