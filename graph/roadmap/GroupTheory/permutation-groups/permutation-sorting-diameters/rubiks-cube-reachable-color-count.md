# Exponential count of reachable Rubik’s cube colorings

For every integer $n\ge 2$, let $R_n$ be the set of reachable exterior colorings of the $n\times n\times n$ quarter-turn cube. Colorings are distinguished by the colors at exterior facelet positions, not by labels on cubies. Then

$$|R_n|\ge\left(\frac{24!}{(4!)^6}\right)^{(\lfloor n/2\rfloor-1)^2}.$$

In particular, the natural logarithm of $|R_n|$ is $\Theta(n^2)$ as $n\to\infty$.

## Depends on

- [Quarter-turn model of the generalized Rubik’s cube](rubiks-cube-quarter-turn-model.md)

## Proof depends on

- [Even permutations can be realized within one interior cube cluster](rubiks-cube-local-even-permutations.md)

## Sources

- E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw, and A. Winslow, Algorithms for Solving Rubik’s Cubes, Algorithms — ESA 2011, LNCS 6942 (2011), doi:10.1007/978-3-642-23719-5_58; arXiv:1106.5736v1, Section 1, p. 3, and Section 4.2, proof of Theorem 4, p. 22.
