# The prism operator on singular chains

Let $f,g\colon X\to Y$ be continuous maps of topological spaces and let $F\colon X\times[0,1]\to Y$ be a homotopy with $F(x,0)=f(x)$ and $F(x,1)=g(x)$. Fix an object $A$ of a preadditive category with coproducts indexed by sets in the universe of the spaces. Write $C_*(-;A)$ for the [singular chain complex](../singular-chain-complex-functor.md) and $f_\#,g_\#$ for the chain maps induced by $f,g$.

The homotopy $F$ gives a chain homotopy from $f_\#$ to $g_\#$. Its components $h_n\colon C_n(X;A)\to C_{n+1}(Y;A)$ satisfy $\partial h+h\partial=f_\#-g_\#$. With the opposite sign convention, the prism operator $P_n=-h_n$ satisfies

$$
\partial_{n+1}^Y\circ P_n+P_{n-1}\circ\partial_n^X=(g_\#)_n-(f_\#)_n\qquad(n\ge 0).
$$

Here $\partial^X$ and $\partial^Y$ are the singular boundaries. In degree zero the second term is absent.
