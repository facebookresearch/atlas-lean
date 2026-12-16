# Goldfarb's formula F holds in its intended interpretation over the natural numbers

Let $\pi : \mathbb N \times \mathbb N \to \mathbb N$ be a bijection, and say that $b \in \mathbb N$ represents the pair $(p, q)$ when $b = \pi(p, q)$. Interpret the relation symbols of [Goldfarb's formula $F$](goldfarb-formula-f.md) over the universe $\mathbb N$ as follows: for all $m, n \in \mathbb N$, $Zm$ holds if and only if $m = 0$, and $Smn$ holds if and only if $m = n + 1$; and for every $b \in \mathbb N$, with $b = \pi(p, q)$, and every $c \in \mathbb N$,

- $P_1bc$ holds if and only if $c = p$, and $P_2bc$ if and only if $c = q$;
- $Qbc$ holds if and only if $c = q + 1$;
- $Nbc$ holds if and only if $c = \pi(p + 1, q)$;
- $R_1bc$ holds if and only if $c = \pi(q + 1, r)$ for some $r \in \mathbb N$, and $R_2bc$ if and only if $c = \pi(r, q + 1)$ for some $r \in \mathbb N$.

Then this structure is a model of $F$.

## Remarks

Goldfarb's Lemma 1 (§2, p. 1240) states that $F$ is satisfiable, and its proof uses this structure, for an arbitrary bijective pairing function $\pi : \mathbf N^2 \to \mathbf N$: the numbers $0, 1, 2, \ldots$ play the elements $\mathbf 0, \mathbf 1, \mathbf 2, \ldots$, the number $k$ represents $\langle p, q\rangle$ when $k = \pi(p, q)$, and the letters are interpreted as sketched earlier in the section. That sketch takes $Z$ as being zero and $S$ as the successor relation, and says, for an element $b$ that represents $\langle p, q\rangle$, to which elements $b$ bears $P_1$, $P_2$, $Q$, $N$, $R_1$ and $R_2$ (pp. 1239–1240). The page reads the sketch as listing exactly the pairs in each relation.

## Depends on

- [Goldfarb's formula F with a zero and a successor relation](goldfarb-formula-f.md)

## Proof depends on

None.

## Sources

- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", *The Journal of Symbolic Logic* 49(4):1237–1252, 1984, doi:[10.2307/2274274](https://doi.org/10.2307/2274274), read in the copy in Harvard University's DASH repository (a scan of the published article, with its page numbers): §2, Lemma 1 and its proof, p. 1240.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: the intended interpretation of NUM, p. 164, and Exercise 4.3.9, p. 167, which asks the reader to check that it satisfies NUM.
