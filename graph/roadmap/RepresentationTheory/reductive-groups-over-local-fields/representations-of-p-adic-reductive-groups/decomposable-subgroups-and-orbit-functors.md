# Functors attached to an orbit

Let $G$ be an $\ell$-group, that is, a Hausdorff [topological group](../../../Topology/topological-groups/topological-group.md) in which the compact open subgroups form a base of neighbourhoods of the identity, with closed subgroups $P, M, U$ and $Q, N, V$, a locally constant character $\theta \colon U \to \mathbb{C}^\times$ and a locally constant character $\psi \colon V \to \mathbb{C}^\times$. Assume $MU = P$, $NV = Q$, $M \cap U = N \cap V = \{e\}$, $M$ normalises $U$ and $\theta$, and $N$ normalises $V$ and $\psi$. Assume $G$ is countable at infinity (a countable union of compact subsets) and $U, V$ are limits of compact subgroups (every compact subset lies in a compact subgroup). Let $X = P \backslash G$ with its quotient topology and the action $\delta(g)(Ph) = Phg^{-1}$ of $G$. Assume $Q$ has finitely many orbits on $X$. Fix a $Q$-orbit $Z \subset X$ and choose $w \in G$ with $Pw^{-1} \in Z$; write $w$ also for the inner automorphism $w(g) = wgw^{-1}$ of $G$. Write $w(\theta)$ for the character of $w(U)$ transported by $w$. Assume $w(P)$, $w(M)$ and $w(U)$ are [decomposable](decomposable-subgroup.md) with respect to $(N, V)$, and $w^{-1}(Q)$, $w^{-1}(N)$ and $w^{-1}(V)$ are decomposable with respect to $(M, U)$. If the characters $w(\theta)$ and $\psi$ do not agree on $w(U) \cap V$, put $\Phi_Z = 0$. Otherwise, put $M' = M \cap w^{-1}(N)$ and $N' = w(M') = w(M) \cap N$, and $V' = M \cap w^{-1}(V)$ with $\psi' = w^{-1}(\psi)|_{V'}$ where $w^{-1}(\psi)$ is the character of $w^{-1}(V)$ transported by $w^{-1}$, and $U' = N \cap w(U)$ with $\theta' = w(\theta)|_{U'}$. Let $r_{V',\psi'}$ be the [localization](twisted-localization-with-character.md) from smooth representations (representations on complex vector spaces in which every vector has an open stabilizer) of $M$ to smooth representations of $M'$, let $w$ also denote conjugation from smooth representations of $M'$ to smooth representations of $N'$, and let $i_{U',\theta'}$ be the [compact induction](normalized-compact-induction-with-character.md) from smooth representations of $N'$ to smooth representations of $N$. For a closed subgroup $H$ and an element $g$ normalizing $H$, let $\mathrm{mod}_H(g)$ be the positive number with $d(ghg^{-1}) = \mathrm{mod}_H(g)\,dh$ for a [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) $dh$ on $H$. Let $\varepsilon_1 = \mathrm{mod}_U^{1/2}\cdot\mathrm{mod}_{U \cap w^{-1}(Q)}^{-1/2}$, a character of $M'$, and $\varepsilon_2 = \mathrm{mod}_V^{1/2}\cdot\mathrm{mod}_{V \cap w(P)}^{-1/2}$, a character of $N'$, and put $\varepsilon = \varepsilon_1 \cdot w^{-1}(\varepsilon_2)$, a character of $M'$, where $w^{-1}(\varepsilon_2)$ is transported from $\varepsilon_2$ by $w^{-1}$, with characters viewed as twist functors. Then $\Phi_Z$ is the composite $i_{U',\theta'} \circ w \circ \varepsilon \circ r_{V',\psi'}$, also written $i_{U',\theta'} \circ \varepsilon_2 \circ w \circ \varepsilon_1 \circ r_{V',\psi'}$, a functor $\mathrm{Alg}\, M \to \mathrm{Alg}\, N$.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Decomposable subgroup with respect to a pair of subgroups](decomposable-subgroup.md)
- [Twisted localization at a character of a normalized subgroup](twisted-localization-with-character.md)
- [Normalized compact induction with a character of a normalized subgroup](normalized-compact-induction-with-character.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
## Proof depends on

None.

## Expansion

- Prove that $M'$ normalizes $V'$ and $\psi'$, that $M' \cap V' = \{e\}$ and that $M'V'$ is closed in $M$ (stated without proof in Bernstein–Zelevinsky 1977, §5.1, p. 460).
- Prove that $N'$ normalizes $U'$ and $\theta'$, that $N' \cap U' = \{e\}$ and that $N'U'$ is closed in $N$ (stated without proof in Bernstein–Zelevinsky 1977, §5.1, p. 460).

## Sources

- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I", Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §5.1, pp. 459–460 (conditions (1)–(4) and the functors $\Phi_Z$).
