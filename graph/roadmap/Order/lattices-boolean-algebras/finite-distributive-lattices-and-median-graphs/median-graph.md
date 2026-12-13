# Median graph

A median graph is a connected graph in which any three vertices have exactly one vertex lying on a shortest path between each two of them.

Let $\Gamma$ be a connected simple graph with distance $d$, the length of a shortest path. For vertices $a,b$ the *interval* $I(a,b)$ is the set of vertices $c$ with $d(a,c)+d(c,b)=d(a,b)$, that is the vertices on shortest $a$–$b$ paths. $\Gamma$ is a *median graph* if for any three vertices $a,b,c$, not necessarily distinct, the set

$$I(a,b)\cap I(b,c)\cap I(c,a)$$

has exactly one element, the *median* of $a,b,c$.

Trees, hypercubes $Q_d$ and the grid graphs $P_m\times P_n$ are median graphs; the cycle $C_6=v_0v_1\cdots v_5v_0$ is not, since $v_0,v_2,v_4$ have no median, and $K_{2,3}$ is not, since its three vertices of degree $2$ have two medians.

## Depends on

None.

## Proof depends on

None.

## Sources

- Martyn Mulder, *The structure of median graphs*, Discrete Mathematics 24 (1978), no. 2, 197–204. <https://doi.org/10.1016/0012-365x(78)90199-1>
