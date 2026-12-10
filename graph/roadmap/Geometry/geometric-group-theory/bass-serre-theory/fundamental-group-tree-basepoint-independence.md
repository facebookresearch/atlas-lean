# Independence of spanning tree and basepoint for the fundamental group of a graph of groups

For any graph of groups $(\mathcal{G}, Y)$, the canonical projection $F(\mathcal{G}, Y) \to \pi_1(\mathcal{G}, Y, T)$ restricts to a group isomorphism from $\pi_1(\mathcal{G}, Y, v_0)$ onto $\pi_1(\mathcal{G}, Y, T)$ for every basepoint $v_0 \in V(Y)$ and every spanning tree $T \subseteq Y$; hence the fundamental group is independent of both $v_0$ and $T$ up to isomorphism.

**Theorem (Serre, Ch. I, §5.1, Proposition 20).** Let $(\mathcal{G}, Y)$ be a graph of groups over a connected Serre graph $Y$, let $v_0 \in V(Y)$ be any vertex, and let $T \subseteq Y$ be any spanning tree of $Y$. Then the restriction of the quotient projection $p_T : F(\mathcal{G}, Y) \twoheadrightarrow \pi_1(\mathcal{G}, Y, T)$ to $\pi_1(\mathcal{G}, Y, v_0)$ is a group isomorphism:

$$
p_T|_{\pi_1(\mathcal{G}, Y, v_0)} : \pi_1(\mathcal{G}, Y, v_0) \xrightarrow{\;\sim\;} \pi_1(\mathcal{G}, Y, T).
$$

Consequently, for any two basepoints $v_0, v_1 \in V(Y)$ and any two spanning trees $T, T' \subseteq Y$, we have canonical isomorphisms

$$
\pi_1(\mathcal{G}, Y, v_0) \cong \pi_1(\mathcal{G}, Y, T) \cong \pi_1(\mathcal{G}, Y, T') \cong \pi_1(\mathcal{G}, Y, v_1).
$$

**Proof.** For each vertex $v \in V(Y)$, let $\gamma_v$ denote the unique reduced edge path in the spanning tree $T$ from $v_0$ to $v$, viewed as an element of $F(\mathcal{G}, Y)$. Define a homomorphism $q : F(\mathcal{G}, Y) \to \pi_1(\mathcal{G}, Y, v_0)$ on generators by $q(g) = \gamma_v g \gamma_v^{-1}$ for $g \in G_v$ and $q(e) = \gamma_{o(e)} e \gamma_{t(e)}^{-1}$ for $e \in E(Y)$. One checks directly that $q$ respects all defining relations of $F(\mathcal{G}, Y)$ ($q(\bar{e}) = q(e)^{-1}$ and $q(e) q(\alpha_e(a)) q(e)^{-1} = q(\alpha_{\bar{e}}(a))$) and sends every edge $e \in E(T)$ to $1$ (since $\gamma_{o(e)} e = \gamma_{t(e)}$ in $T$). Thus $q$ descends to a homomorphism $\bar{q} : \pi_1(\mathcal{G}, Y, T) \to \pi_1(\mathcal{G}, Y, v_0)$. On generators of $\pi_1(\mathcal{G}, Y, T)$, $p_T(\gamma_v) = 1$ gives $p_T \circ \bar{q} = \mathrm{id}$; on any closed $\mathcal{G}$-path $g_0 e_1 g_1 \cdots e_n g_n$ at $v_0$, the interior factors $\gamma_{v_i}^{-1} \gamma_{v_i}$ telescope and $\gamma_{v_0} = 1$, giving $\bar{q} \circ p_T = \mathrm{id}$ on $\pi_1(\mathcal{G}, Y, v_0)$.

## Depends on

- [Fundamental group of a graph of groups](fundamental-group-of-graph-of-groups.md)
- [Path group and reduced paths of a graph of groups](path-group-of-graph-of-groups.md)
- [Group isomorphism](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Fundamental group of a graph of groups](fundamental-group-of-graph-of-groups.md)
- [Path group and reduced paths of a graph of groups](path-group-of-graph-of-groups.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 5.1, Proposition 20.
