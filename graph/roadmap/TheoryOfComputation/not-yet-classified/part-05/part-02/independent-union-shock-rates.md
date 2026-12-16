# Log containment probabilities recover all independent union-shock rates

For a natural number $n$, write $[n]$ for the set of its $n$ coordinates. Let $h$ assign a
positive real number to every subset of $[n]$, with $h([n])=1$. There is a real table $r$ on
the subsets of $[n]$ such that $\sum_{T\subseteq S}r(T)=\log h(S)-\log h(\varnothing)$ for
every $S\subseteq[n]$.
It vanishes at the empty label. It is nonnegative exactly when the containment table can
be obtained by activating each nonempty label $T$ independently with probability
$1-\exp(-r(T))$ and taking the union. The rates in any such representation are unique.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 1.9(b), p. 36, asks for uniqueness of the multilinear representation of a bit table. The separate log-containment inversion that recognizes unions of independent subset shocks and identifies each activation probability is proved here.
