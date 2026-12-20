# Adelic Siegel set for a minimal parabolic subgroup

Let $G$ be a connected reductive group over $\mathbb Q$ and $\mathbb A$ the adele ring of $\mathbb Q$. For a connected reductive group $G'$ over a number field $F$, use this convention with $G=\operatorname{Res}_{F/\mathbb Q}G'$ the restriction of scalars and $G(\mathbb A)=G'(\mathbb A_F)$, where $\mathbb A_F$ is the adele ring of $F$.

Fix a minimal rational parabolic subgroup $P_0=M_0N_0$, with Levi factor $M_0$ and unipotent radical $N_0$. Fix a maximal compact subgroup $K=\prod_v K_v$ of $G(\mathbb A)$ with $G(\mathbb A)=P_0(\mathbb A)K$, where $v$ runs through the places of $\mathbb Q$ and $K_v$ is a subgroup of $G(\mathbb Q_v)$ over the completion at $v$. Let $A_0$ be the largest $\mathbb Q$-split torus in the centre of $M_0$. View the identity component $A_0(\mathbb R)^0$ inside $G(\mathbb A)$ with trivial finite components.

Write $X$ for the group of algebraic characters $M_0\to\mathbb G_m$ defined over $\mathbb Q$, with $\mathbb G_m$ the multiplicative group. Put $\mathfrak a_0=\operatorname{Hom}_{\mathbb Z}(X,\mathbb R)$. Use the logarithmic coordinate $H_0$ on the Levi factor given by

$$
H_0(m)(\chi)=\log |\chi(m)|_{\mathbb A},\qquad m\in M_0(\mathbb A),\quad\chi\in X,
$$

where the norm is the product of the normalized local absolute values. Put $M_0(\mathbb A)^1=\ker H_0$. Let $\Delta_0$ be the simple roots for the action of $A_0$ on the Lie algebra of $N_0$, viewed as linear forms on $\mathfrak a_0$ via restriction of characters to $A_0$.

For $T_1\in\mathfrak a_0$ and a compact subset $\omega\subseteq N_0(\mathbb A)M_0(\mathbb A)^1$, the **Siegel set** is

$$
\mathfrak S_G(T_1,\omega)=
\left\{p a u : p\in\omega,\ a\in A_0(\mathbb R)^0,\ u\in K,\ \beta(H_0(a)-T_1)>0\ \text{for every }\beta\in\Delta_0\right\}.
$$

The inequalities are strict. If $\Delta_0$ is empty, they impose no condition on $a$.

## Depends on

- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md) for the Levi decomposition and the choice of simple roots.
- [Ideles as units of the adele ring](../adeles-and-ideles/units-equiv.md) for the values of rational characters.
- [Adelic norm](../adeles-and-ideles/adelic-norm.md) for the absolute value of an idele.
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) for the character coordinates.
- [Topological group](../../../../Topology/topological-groups/topological-group.md) for the topology on the adelic points.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md) for $K$ and $\omega$.

## Sources

- James Arthur, [*An Introduction to the Trace Formula*](https://www.claymath.org/library/proceedings/cmip04c.pdf#page=50), in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Mathematics Proceedings **4** (2005), 1–263, §8, p. 37 (PDF p. 50), the definition just before Theorem 8.1.
- In the same chapter, §2, p. 11 gives the restriction of scalars convention; §3, pp. 15–16 gives the split centre, character space and norm-one kernel. See §4, pp. 22 and 24 for the Levi coordinates, the logarithm convention in the block diagonal example and the choice of $K$, and §5, (5.1) and pp. 24–25 for the roots and their interpretation as linear forms.
