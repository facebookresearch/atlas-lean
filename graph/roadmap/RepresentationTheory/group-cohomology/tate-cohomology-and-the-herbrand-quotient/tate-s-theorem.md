# Tate's theorem

Let $G$ be a finite group and $C$ a $G$-module such that, for every subgroup $H$ of $G$, including $H = G$,

- $H^1(H, C) = 0$, and
- $H^2(H, C)$ is a cyclic group of order $(H : 1)$.

Then, for every $r \in \mathbb{Z}$, there is an isomorphism of [Tate cohomology](tate-cohomology.md) groups

$$
\hat H^r(G, \mathbb{Z}) \xrightarrow{\ \sim\ } \hat H^{r+2}(G, C),
$$

where $\mathbb{Z}$ carries the trivial action, with the isomorphism determined solely by the generator $\gamma$ of
$H^2(G, C)$. It is constructed as follows. Let $\varphi$ be an inhomogeneous $2$-cocycle representing $\gamma$, and let $C(\varphi)$ be
the direct sum of $C$ and the free abelian group on symbols $x_\sigma$, $\sigma \in G \setminus \{1\}$, with $G$ acting
by its action on $C$ and by $\sigma x_\tau = x_{\sigma\tau} - x_\sigma + \varphi(\sigma, \tau)$, where $x_1$ stands
for $\varphi(1, 1)$. With $I_G$ the augmentation ideal of $\mathbb{Z}[G]$ and the map $C(\varphi) \to I_G$ that is
$0$ on $C$ and sends $x_\sigma$ to $\sigma - 1$, the sequences

$$
0 \to C \to C(\varphi) \to I_G \to 0, \qquad 0 \to I_G \to \mathbb{Z}[G] \to \mathbb{Z} \to 0
$$

are exact, $\hat H^r(G, C(\varphi)) = 0 = \hat H^r(G, \mathbb{Z}[G])$ for all $r$, and the isomorphism is the composite
of their connecting homomorphisms $\hat H^r(G, \mathbb{Z}) \to \hat H^{r+1}(G, I_G) \to \hat H^{r+2}(G, C)$.

## Depends on

- [Tate cohomology groups of a finite group](tate-cohomology.md), for $\hat H^r$ and for $H^1$, $H^2$ as $\hat H^1$,
  $\hat H^2$
- [The long exact Tate cohomology sequence of a finite group](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-tate-cohomology-sequence-of-a-finite-group.md),
  for the connecting homomorphisms

## Proof depends on

- [Vanishing of Tate cohomology from degrees one and two](vanishing-from-the-first-two-degrees.md), for
  $\hat H^r(H, C(\varphi)) = 0$ once $H^1$ and $H^2$ of $C(\varphi)$ vanish for every subgroup $H$
- [Tate cohomology of ℤ in degrees zero and one](tate-cohomology-of-z-in-degrees-zero-and-one.md), for
  $H^1(H, I_G) \cong \hat H^0(H, \mathbb{Z}) = \mathbb{Z}/(H : 1)\mathbb{Z}$ and $H^2(H, I_G) \cong H^1(H, \mathbb{Z}) = 0$
- [Induced modules are cohomologically trivial](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/induced-modules-are-cohomologically-trivial.md),
  for the vanishing of the Tate cohomology of $\mathbb{Z}[G]$ over every subgroup
- [Corestriction after restriction on Tate cohomology](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction-after-restriction-on-tate-cohomology.md),
  for the restriction of $\gamma$ generating $H^2(H, C)$ for every subgroup $H$

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Theorem 3.11 (Tate's theorem), p. 84, with its proof, pp. 84–85: the splitting module $C(\varphi)$, the
  exact sequences above, the vanishing of the cohomology of $C(\varphi)$ by Theorem 3.10, and the double boundary map
  of the spliced sequence (24).
