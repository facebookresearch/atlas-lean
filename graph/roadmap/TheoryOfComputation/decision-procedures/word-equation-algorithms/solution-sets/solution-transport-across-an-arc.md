# Transporting solutions across an equation-graph arc

Write $V=(W,B,\mathcal X,\theta,\mu)$ and $V'=(W',B',\mathcal X',\theta',\mu')$ for the ends of an arc $V\xrightarrow{h}V'$. Let $A$ be the initial constants with constraint map $\mu_0$. At the source take a morphism $\alpha$ from the monoid on $B$ with its prescribed commutations to $A^*$: it respects involution, fixes $A$, and satisfies $\mu_0\alpha=\mu$ on that monoid.

A target $B'$-solution $\sigma'$ is an involution-respecting morphism from the target equation monoid to its constant monoid, fixing $B'$ and respecting the target constraints. It satisfies $\sigma'(W')=\sigma'(\overline{W'})$ and $\sigma'(X)\in p^*$ for each variable type $(X,p)\in\theta'$. With this target hypothesis the two backward steps are as follows:

- **Compression (Lemma 2).** Let the arc have type 1, 2 or 3 and $W=h(W')$, and let $\sigma'$ be a $B'$-solution at $V'$. Define $\sigma$ by fixing $B$ and taking $\sigma(X)=h(\sigma'(X))$ on variables. Then $(\alpha,\sigma)$ solves $V$, $(\alpha h,\sigma')$ solves $V'$, and $\alpha\sigma(W)=\alpha h\sigma'(W')$.
- **Substitution (Lemma 3).** Let the arc have type 4, 5 or 6, with unchanged constants $B'=B$, $W'=\tau(W)$ and identity label $h$ on the working constants. Let $\sigma'$ be a $B$-solution at $V'$. Define $\sigma$ by fixing $B$ and taking $\sigma(X)=\sigma'(\tau(X))$ on variables. Then $(\alpha,\sigma)$ solves $V$, $(\alpha,\sigma')$ solves $V'$, and $\alpha\sigma(W)=\alpha\sigma'(W')$.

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
