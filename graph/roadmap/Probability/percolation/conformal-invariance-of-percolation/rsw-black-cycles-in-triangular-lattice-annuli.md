# Russo–Seymour–Welsh bound for black cycles in annuli of the triangular lattice

**Theorem (Russo–Seymour–Welsh).** Consider [critical site percolation on the triangular lattice](critical-site-percolation-triangular-lattice.md) $\mathbb T=\mathbb Z+e^{i\pi/3}\mathbb Z$: each vertex is black with probability $1/2$ and white otherwise, independently, under the law $\mathbb P$. For $m\ge0$ let $\Lambda_m$ be the set of vertices at graph distance at most $m$ from $0$ in $\mathbb T$, and for $n\ge1$ let $A_n=\Lambda_{3n}\setminus\Lambda_{n-1}$. Let $O_n$ be the event that $A_n$ contains a cycle of $\mathbb T$, all of whose vertices are black, such that $0$ lies in the bounded component of the complement in $\mathbb R^2$ of the cycle drawn as a closed polygon. There is $\sigma>0$ such that $\mathbb P(O_n)>\sigma$ for every $n\ge1$. As $\mathbb P$ is unchanged when the two colours are exchanged, the same bound holds for white cycles.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)

## Proof depends on

- [FKG inequality for increasing events](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality-events.md), for the crossings of six rectangles.

## Remarks

The source's claims beyond the statement above. For an integer $a$ and an integer multiple $b$ of $\sqrt3/2$, let $H_{a,b}$ be the event that a black path crosses the subgraph induced by the vertices in $[0,a]\times[0,b]$ from left to right. The proof shows $\mathbb P(H_{2a,b})\ge\frac14\mathbb P(H_{a,b})^2$ (Lemma 5.20, by an argument of Smirnov) and $\mathbb P(H_{a,a\sqrt3})\ge\frac12$ (Lemma 5.22), so that $\mathbb P(H_{8n,n\sqrt3})$ is bounded below uniformly in $n$; six translated and rotated copies of that rectangle, each crossed lengthwise by a black path, give a black cycle in $A_n$ around $0$, and the FKG inequality bounds the probability of all six crossings from below (proof of Theorem 5.23, p. 107, and Figure 5.9, p. 108). The source also uses the bound for white cycles (proof of Lemma 5.40, p. 120).

## Expansion

This node is still to be broken down. A good expansion follows the source at the locators below and states and links:

- Lemma 5.20, which passes from crossings of a rectangle to crossings of one of twice the length, with the highest black crossing and the independence of the sites beneath it (Smirnov's reflection argument);
- Lemma 5.22, the bound $\frac12$ for one shape of rectangle, with the planar dichotomy that it uses: a rhombus has either a black crossing from left to right or a white one from top to bottom, and never both;
- the planar fact that black crossings of the six rectangles of Figure 5.9 (p. 108) contain a black cycle around $0$ in $A_n$.

## Sources

- G. Grimmett, *Probability on Graphs: Random Processes on Graphs and Lattices*, 2nd edition, Cambridge University Press, 2018, author's copy at <https://www.statslab.cam.ac.uk/~grg1000/books/pgs2e-draft.pdf>, whose page numbers are used: §5.5, Lemmas 5.20 and 5.22 and Theorem 5.23 (pp. 105–107), stated for site percolation on the triangular lattice with density 1/2; the source credits the method to Russo and to Seymour and Welsh.
