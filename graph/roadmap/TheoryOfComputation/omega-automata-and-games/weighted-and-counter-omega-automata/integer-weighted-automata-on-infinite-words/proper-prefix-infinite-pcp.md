# Proper-prefix infinite Post correspondence problem

Let $A$ and $B$ be finite alphabets, possibly empty, and let $g, h : A^* \to B^*$ be morphisms of free monoids (a letter may be mapped to the empty word $\varepsilon$). For finite words $u, v \in B^*$, write $u < v$ when $u$ is a proper (strict) prefix of $v$, meaning that $v = ux$ for some nonempty word $x \in B^+$ (equivalently, $u$ is a prefix of $v$ and $u \neq v$).

An infinite word $w \in A^\omega$ is a *proper-prefix infinite solution* of $(g, h)$ if for every nonempty finite prefix $p$ of $w$, either $h(p) < g(p)$ or $g(p) < h(p)$. The *proper-prefix infinite Post correspondence problem* ($\omega\mathrm{PCP}$) asks, given finite alphabets $A$ and $B$ and free-monoid morphisms $g, h : A^* \to B^*$, whether $(g, h)$ has a proper-prefix infinite solution.

## Depends on

- [The infinite Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md)

## Proof depends on

None.

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 2, pp. 3 and 5, equation (1) (using the strict-prefix reading $u \le v$ and $u \neq v$ matching the proof of Lemma 1 on pp. 10–13; on non-erasing morphisms this coincides with the nonempty proper prefix of p. 3).
- Reino Niskanen, *Reachability games and related matrix and word problems*, PhD thesis, University of Liverpool, February 2018, doi:[10.17638/03018108](https://doi.org/10.17638/03018108), [PDF](https://livrepository.liverpool.ac.uk/3018108/1/201052026_Feb2018.pdf): Section 2.1, pp. 15 and 18, equation (2.1).
