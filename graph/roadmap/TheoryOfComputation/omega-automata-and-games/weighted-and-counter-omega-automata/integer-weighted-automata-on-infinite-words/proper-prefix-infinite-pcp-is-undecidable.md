# The proper-prefix infinite Post correspondence problem is undecidable

No algorithm decides, given finite alphabets $A$ and $B$ and non-erasing free-monoid morphisms $g, h : A^* \to B^*$, whether $(g, h)$ has a proper-prefix infinite solution.

Precisely, the [proper-prefix infinite Post correspondence problem](proper-prefix-infinite-pcp.md) is undecidable: the predicate that a pair of non-erasing morphisms $g, h : A^* \to B^*$ on finite alphabets has an infinite word $w \in A^\omega$ such that $h(p) < g(p)$ or $g(p) < h(p)$ for every nonempty finite prefix $p$ of $w$ is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Halava, Harju, Niskanen and Potapov (Section 2, pp. 5–6) note that the problem remains undecidable for domain alphabets with $|A| \ge 9$, referring to Halava and Harju (*RAIRO - Theoretical Informatics and Applications* 40(4), 2006, Lemma 2 and Corollary 2, pp. 555–556; proper-prefix property checked in Niskanen, 2018, Section 2.5, Lemma 2.9, p. 32), and for domain alphabets with $|A| \ge 8$, referring to Dong and Liu (*RAIRO - Theoretical Informatics and Applications* 46(3), 2012, Theorem 1.3, Corollary 1.4 and Section 2(iii), pp. 454 and 457).

## Depends on

- [Proper-prefix infinite Post correspondence problem](proper-prefix-infinite-pcp.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The infinite Post correspondence problem is undecidable for instances of size 9](../../../undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem-is-unde.md)

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 2, pp. 5–6.
- Vesa Halava and Tero Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO - Theoretical Informatics and Applications* 40(4), 2006, pp. 551–557, doi:[10.1051/ita:2006039](https://doi.org/10.1051/ita:2006039), [Numdam PDF](https://www.numdam.org/article/ITA_2006__40_4_551_0.pdf): Lemma 2 and Corollary 2, pp. 555–556.
- Jing Dong and Qinghui Liu, "Undecidability of infinite Post correspondence problem for instances of size 8", *RAIRO - Theoretical Informatics and Applications* 46(3), 2012, pp. 451–457, doi:[10.1051/ita/2012015](https://doi.org/10.1051/ita/2012015), [Numdam PDF](https://www.numdam.org/item/10.1051/ita/2012015.pdf): Theorem 1.3, Corollary 1.4 and Section 2(iii), pp. 454 and 457.
- Reino Niskanen, *Reachability games and related matrix and word problems*, PhD thesis, University of Liverpool, February 2018, doi:[10.17638/03018108](https://doi.org/10.17638/03018108), [PDF](https://livrepository.liverpool.ac.uk/3018108/1/201052026_Feb2018.pdf): Section 2.1, p. 18, and Section 2.5, Lemma 2.9, p. 32.
