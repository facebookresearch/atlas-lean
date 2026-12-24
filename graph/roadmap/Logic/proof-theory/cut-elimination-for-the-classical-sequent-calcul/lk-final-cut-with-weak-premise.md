# Removing a final LK cut with a premise proved using only weak rules

Let an LK proof $P$ end in a cut with premise proofs $Q$ and $R$. If $\lVert Q\rVert=0$ or $\lVert R\rVert=0$, then the endsequent of $P$ has a proof obtained by applying only exchange, contraction, and weakening, either to the conclusion of one of $Q$ and $R$ or to an atomic initial sequent. The sequence of added rule applications may be empty. In particular, the replacement introduces no new cuts and has fewer strong inferences than $P$.

## Depends on

- [The first-order sequent calculus LK](first-order-lk.md)
- [The number of strong inferences in an LK proof](lk-strong-inference-count.md)

## Proof depends on

None.

## Sources

- S. R. Buss, “An Introduction to Proof Theory,” in Handbook of Proof Theory, ed. S. R. Buss, Elsevier (1998), Chapter I, proof of Lemma 2.4.2.2, p. 41, first case ($\lVert R\rVert=0$; the case $\lVert Q\rVert=0$ is symmetric). https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf
