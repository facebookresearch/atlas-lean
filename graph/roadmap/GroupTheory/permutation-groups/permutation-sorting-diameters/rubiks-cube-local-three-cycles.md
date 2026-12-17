# Localized three-cycles on a Rubik’s cube cluster

For every integer $n\ge 2$ and any integers $1\le i,j\le\lfloor n/2\rfloor-1$, the cluster of $(i,j,0)$ admits a bijective labeling by $1,\ldots,24$ such that each of the following cycles is realizable in at most ten legal turns. The realizing sequence for each cycle fixes every exterior facelet position outside the cluster, regardless of the starting coloring.

$$\begin{array}{llllll}(1\,2\,12)&(4\,3\,10)&(2\,4\,11)&(3\,1\,9)&(5\,12\,8)&(20\,13\,19)\\(12\,20\,24)&(13\,5\,4)&(6\,11\,5)&(19\,14\,18)&(11\,19\,22)&(14\,6\,3)\\(7\,10\,6)&(18\,15\,17)&(10\,18\,21)&(15\,7\,1)&(8\,9\,7)&(17\,16\,20)\\(9\,17\,23)&(16\,8\,2)&(21\,22\,13)&(24\,23\,15)&(22\,24\,16)&(23\,21\,14)\end{array}$$

The cycle $(a\,b\,c)$ sends the cubie at $a$ to $b$, the one at $b$ to $c$, and the one at $c$ to $a$, fixing the other cubie positions in the cluster.

## Depends on

- [Quarter-turn model of the generalized Rubik’s cube](rubiks-cube-quarter-turn-model.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw, and A. Winslow, Algorithms for Solving Rubik’s Cubes, Algorithms — ESA 2011, LNCS 6942 (2011), doi:10.1007/978-3-642-23719-5_58; arXiv:1106.5736v1, Section 4, Lemma 8, Figure 8, and Table 1, pp. 15–18.
