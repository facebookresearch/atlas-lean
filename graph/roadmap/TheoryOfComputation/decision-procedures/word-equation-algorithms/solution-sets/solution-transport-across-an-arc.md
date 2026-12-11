# Transporting solutions across an equation-graph arc

Write $V=(W,B,\mathcal X,\theta,\mu)$ and $V'=(W',B',\mathcal X',\theta',\mu')$ for the ends of an arc $V\xrightarrow{h}V'$. A solution at $V$ consists of a substitution $\sigma$ of its variables in the monoid on $B$ with the prescribed commutations, and a morphism $\alpha$ from that monoid to words on the initial constants. The substitution fixes $B$, respects the type and constraint data and solves $W=\bar W$; $\alpha$ fixes the initial constants and respects their constraint map.

The backward steps in §§2.5–2.6 start from a substitution $\sigma'$ at the target. For a compression arc with $W=h(W')$ the source variable values are $h\sigma'(X)$. For a substitution arc with $W'=\tau(W)$ they are $\sigma'\tau(X)$; the label $h$ on constants is then the identity.

In the other direction the **forward property** refers to an arc *and a particular source solution* $(\alpha,\sigma)$. It asks for a solution $(\alpha h,\sigma')$ at $V'$ satisfying

$$
\alpha\sigma(W)=\alpha h\sigma'(W').
$$

## Depends on

- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)

## Proof depends on

None.

## Expansion

Separate the two backward transport lemmas from the hypotheses for forward transport: matching the variable image to a substitution, typing a variable whose image is a power, factoring a solution through a compression map, and reducing the alphabet with empty type. The forward property is not asserted for every outgoing arc of a solved vertex.

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), Definitions 3–5, Lemmas 2–3 (§§2.5–2.6), Lemmas 4–7 (§2.8), and §3.7.
