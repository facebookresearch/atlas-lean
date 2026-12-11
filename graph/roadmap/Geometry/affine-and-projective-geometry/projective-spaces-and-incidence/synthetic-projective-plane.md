# Synthetic projective plane

A projective plane is a configuration of points and lines in which any two distinct points lie on a common line, any two distinct lines meet in a point, two points lie on at most one common line, no line contains every point, no point lies on every line, and some three points and three lines are in general position.

Let $P$ and $L$ be sets of points and lines with an incidence relation $p \in l$. The pair $(P, L)$ is a **projective plane** if:

1. for every line $l$ there is a point $p \notin l$, and for every point $p$ there is a line $l$ with $p \notin l$;
2. if $p_1, p_2 \in l_1$ and $p_1, p_2 \in l_2$, then $p_1 = p_2$ or $l_1 = l_2$;
3. any two distinct lines $l_1 \ne l_2$ have a point lying on both, and any two distinct points $p_1 \ne p_2$ lie on a common line;
4. there are points $p_1, p_2, p_3$ and lines $l_1, l_2, l_3$ with $p_1 \notin l_2$, $p_1 \notin l_3$, $p_2 \notin l_1$, $p_2 \in l_2$, $p_2 \in l_3$, $p_3 \notin l_1$, $p_3 \in l_2$ and $p_3 \notin l_3$.

## Sources

- R. Hartshorne, *Foundations of Projective Geometry*, W. A. Benjamin, 1967, Ch. 1, §1, pp. 4–7.
- H. S. M. Coxeter, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-6385-2), 2nd ed., Springer, 1987, Ch. 2, §2.1, pp. 13–15.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Configuration.ProjectivePlane` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Configuration.lean>.
