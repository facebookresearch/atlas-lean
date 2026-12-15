# The Bernstein–Zelevinsky functors Φ⁻ and Φ⁺

Let $F$ be a non-archimedean local field and $n \ge 2$ an integer, with $G_k = \mathrm{GL}_k(F)$ and $G_0$ the trivial group, and let $P_n$ be the [mirabolic subgroup](mirabolic-subgroup-of-gl-n.md) of $G_n$. Embed $G_{n-1}$ in $P_n$ by $g \mapsto \begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix}$, and let $U_n$ be the subgroup of $P_n$ of matrices $(g_{ij})$ with $g_{ij} = \delta_{ij}$ for all $j < n$. Write $\mathrm{Alg}\, H$ for the category of [smooth representations](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md) of an $\ell$-group $H$. Embed $P_{n-1} \subseteq G_{n-1}$ in $P_n$ in the same way. Fix a nontrivial additive character $\psi$ of $F$, and let $\theta$ be the character of $U_n$ given by $\theta((u_{ij})) = \psi(u_{n-1,n})$; it is normalized by $P_{n-1}$. For [closed](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) [subgroups](../../../GroupTheory/group-basics/subgroup.md) $M$ and $U$ of an $\ell$-group $G$ such that $M$ normalizes $U$, $M \cap U = \{e\}$ and $MU$ is closed, and a character $\theta$ of $U$ normalized by $M$, write $\mathrm{mod}_U(m)$ for the modulus of the automorphism $u \mapsto m u m^{-1}$ of $U$. Then the localization $r_{U,\theta}(\pi)$ of a representation $(\pi, E)$ of $G$ is the [quotient](../../../Algebra/modules/quotient-module.md) of $E$ by the span of the vectors $\pi(u)\xi - \theta(u)\xi$ ($u \in U$, $\xi \in E$), on which $m \in M$ acts by $\mathrm{mod}_U^{-1/2}(m)\,\pi(m)$, and the compact induction $i_{U,\theta}(\rho)$ of a representation $(\rho, L)$ of $M$ is the representation of $G$ by right translations on the functions $f \colon G \to L$ that are invariant under right translation by some open subgroup, have [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) support modulo $MU$ and satisfy $f(umg) = \theta(u)\,\mathrm{mod}_U^{1/2}(m)\,\rho(m) f(g)$ for $u \in U$, $m \in M$, $g \in G$.

The [functors](../../../CategoryTheory/categories-and-functors/functor.md) $\Phi^- \colon \mathrm{Alg}\, P_n \to \mathrm{Alg}\, P_{n-1}$ and $\Phi^+ \colon \mathrm{Alg}\, P_{n-1} \to \mathrm{Alg}\, P_n$ are $\Phi^- = r_{U_n,\theta}$ and $\Phi^+ = i_{U_n,\theta}$, for $M = P_{n-1}$, $U = U_n$ and $G = P_n$.

## Depends on

- [Mirabolic subgroup of GLₙ](mirabolic-subgroup-of-gl-n.md)
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

None.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I", Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §1.7 (the modulus), §1.8 (the functors $r_{U,\theta}$ and $i_{U,\theta}$), §3.1 (the embedding, the subgroup $U_n$ and the character $\theta$), §3.2 (the functors $\Phi^-$ and $\Phi^+$).
