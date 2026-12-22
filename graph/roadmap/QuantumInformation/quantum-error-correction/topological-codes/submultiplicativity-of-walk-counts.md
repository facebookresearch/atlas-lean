# Submultiplicativity of walk counts

For integers $d\ge 1$ and $m,n\ge 0$, let $c_k(d)$ count self-avoiding walks of length $k$
from the origin in $\mathbb Z^d$. Then

$$
c_{m+n}(d)\le c_m(d)c_n(d).
$$

Cut a walk after step $m$ and translate the second piece so that it starts at the origin.
The two pieces determine the walk. For $m,n>0$ the product also counts incompatible
pairs, for instance when the first step of the second piece undoes the last step of
the first. If either length is zero, the inequality is an equality since $c_0(d)=1$.

## Depends on

- [Counting rooted self-avoiding walks](rooted-self-avoiding-walk-counts.md)

## Sources

- L. Avena, M. Heydenreich, F. den Hollander, E. Verbitskiy and W. van Zuijlen, [*Random Walks*](https://prob.math.leidenuniv.nl/lecturenotes/RandomWalks.pdf), lecture notes, February 2016, §4.1, p. 38, (4.2)–(4.3).
