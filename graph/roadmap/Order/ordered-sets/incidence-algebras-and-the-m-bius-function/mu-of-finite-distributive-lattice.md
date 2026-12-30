# Möbius function of a finite distributive lattice

Let $L$ be a distributive lattice in which every closed interval is finite, and let
$x \le y$ in $L$. Write $A$ for the set of atoms of $[x,y]$: these are the elements
$a$ with $x < a \le y$ and no element strictly between $x$ and $a$. Put $k = |A|$.
The Möbius function $\mu$ of $L$ with values in any ring satisfies

$$\mu(x,y) = \begin{cases}
(-1)^k & \text{if } \bigvee A = y, \\
0 & \text{otherwise}.
\end{cases}$$

The join is taken in $[x,y]$, so the empty join is $x$. In particular, when $x=y$
there are no atoms and the formula gives $\mu(x,x)=1$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced Mathematics 49, Cambridge University Press, 2012, Chapter 3.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 2 (1964), 340–368.
