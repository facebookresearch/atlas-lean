# Diagonal enumeration of the quadrant grid

The diagonal enumeration $\mathrm{pair} : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ used to encode the grid is given by the recursion

$$
\begin{aligned}
\mathrm{pair}(0) &= (0,0),\\
\mathrm{pair}(n+1) &= (j+1,0) &&\text{if } \mathrm{pair}(n)=(0,j),\\
\mathrm{pair}(n+1) &= (i,j+1) &&\text{if } \mathrm{pair}(n)=(i+1,j).
\end{aligned}
$$

## Remarks

The source's claims beyond the statement above. Gabelaia et al. note that $\mathrm{pair}$ is a bijection and write $\# : \omega \times \omega \to \omega$ for its inverse (§5.1, p. 14, authors’ copy).

Kurucz calls the pairs $\langle 0,n\rangle$ the wall and, for $\mathrm{pair}(n)$ off the wall, takes $\mathrm{left}_n$ to be the $\#$ of the left neighbour of $\mathrm{pair}(n)$ (§3.4, p. 38, author’s copy).

Kurucz sets $\mathrm{plane}_n = \{\langle i,j\rangle \mid \#(i,j) \leq n\}$ for each $n < \omega$ (§3.4, p. 40, author’s copy).

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf): §5.1, pp. 14–15 (recursion, inverse, wall and left-neighbor indices; Fig. 2), and §5.3, pp. 21–22 (the regions $\mathrm{plane}_n$).
- A. Kurucz, “Combining modal logics”, *Handbook of Modal Logic*, Elsevier, 2007, pp. 869–924. Read in the [author's copy](https://kuag19.github.io/homepage/combi.pdf): §3.4, p. 38 (Fig. 6 and the enumeration) and p. 40 (initial regions).
