# A reduced word in the base of an amalgam is empty

Let $C$ be a group and let $\varphi_i:C\to G_i$ be injective group
homomorphisms for $i$ in an arbitrary index set $I$. Write $P$ for their
amalgamated free product, $j_i:G_i\to P$ for the factor maps and
$b:C\to P$ for the base map, so $j_i\varphi_i=b$.

Consider a finite list $(i_1,g_1),\ldots,(i_m,g_m)$. For $1\le k\le m$ require
$i_k\in I$ and $g_k\in G_{i_k}\setminus\varphi_{i_k}(C)$. Require also
$i_k\ne i_{k+1}$ for $1\le k<m$. If

$$
j_{i_1}(g_1)\cdots j_{i_m}(g_m)\in b(C),
$$

then $m=0$. The empty product is the identity, including when $I$ is empty.

## Sources

- Mathlib, [`Monoid.PushoutI.Reduced.eq_empty_of_mem_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PushoutI.lean#L605-L641).
