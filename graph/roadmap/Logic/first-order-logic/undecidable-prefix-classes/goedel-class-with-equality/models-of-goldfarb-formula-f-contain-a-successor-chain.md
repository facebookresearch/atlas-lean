# Every model of Goldfarb's formula F contains a successor chain from a unique zero

Let $\mathfrak A$ be a model of [Goldfarb's formula $F$](goldfarb-formula-f.md). Then there are pairwise distinct elements $\mathbf 0, \mathbf 1, \mathbf 2, \ldots$ of $\mathfrak A$, one for each natural number, such that for every natural number $p$, writing $\mathbf p$ for the element indexed by $p$ and $\mathbf{p - 1}$ for the element indexed by $p - 1$ when $p > 0$:

- (A) $\mathbf 0$ is the only element $c$ of $\mathfrak A$ with $Zc$;
- (B) if $p = 0$, no element $c$ of $\mathfrak A$ satisfies $S\mathbf p c$, and if $p > 0$, then $\mathbf{p - 1}$ is the only element $c$ of $\mathfrak A$ with $S\mathbf p c$;
- (C) if $p > 0$, every element $c$ of $\mathfrak A$ with $Sc\,\mathbf{p - 1}$ equals $\mathbf p$;
- (D) for $\delta = 1, 2$ and each element $c$ of $\mathfrak A$ with $P_\delta c\,\mathbf p$, every element $b$ of $\mathfrak A$ with $P_\delta cb$ equals $\mathbf p$.

## Remarks

Goldfarb finds these elements in the proof of his Lemma 2 (§2, pp. 1240–1241), which states that $F$ has no finite models: the proof obtains $\mathbf 0$ from clauses (1) and (2), assumes (A)–(D) for all $p \leq k$, derives them for $p = k + 1$ through Sublemmas 1–4, and concludes by induction that $\mathfrak A$ contains an infinite sequence of distinct elements (pp. 1240–1241). The page reads Goldfarb's integers $p$ as natural numbers.

The source's claims beyond the statement above. Goldfarb obtains unsolvability from this lemma: every model of $F$ contains elements forming an $\omega$-sequence along which $S$ behaves as the successor relation (p. 1241).

## Depends on

- [Goldfarb's formula F with a zero and a successor relation](goldfarb-formula-f.md)

## Proof depends on

None.

## Sources

- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", *The Journal of Symbolic Logic* 49(4):1237–1252, 1984, doi:[10.2307/2274274](https://doi.org/10.2307/2274274), read in the copy in Harvard University's DASH repository (a scan of the published article, with its page numbers): §2, Lemma 2 and its proof with Sublemmas 1–4, pp. 1240–1241.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: the Number Representation Lemma for NUM, Lemma 4.3.5, p. 163, and Lemma 4.3.10 with its proof, pp. 167–171.
