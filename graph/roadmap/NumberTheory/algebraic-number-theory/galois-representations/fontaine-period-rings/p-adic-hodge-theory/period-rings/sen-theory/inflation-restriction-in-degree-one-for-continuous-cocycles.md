# Inflation–restriction in degree one for continuous cocycles

Let $G$ be a topological group, $H$ a closed normal subgroup of $G$, and $M$ a topological group, written multiplicatively and not necessarily abelian, with a continuous action of $G$ by group automorphisms. Let $H^1_{\mathrm{cont}}(G, M)$ be the pointed set of continuous maps $a \colon G \to M$ with $a_{gg'} = a_g \, g(a_{g'})$, where $a$ and $a'$ are identified when $a'_g = m^{-1} a_g \, g(m)$ for some $m \in M$, and the distinguished point is the trivial cocycle. Then $M^H$ carries an action of $G/H$, and the sequence of pointed sets

$$1 \to H^1_{\mathrm{cont}}(G/H, M^H) \xrightarrow{\ \mathrm{Inf}\ } H^1_{\mathrm{cont}}(G, M) \xrightarrow{\ \mathrm{res}\ } H^1_{\mathrm{cont}}(H, M)$$

is exact. Here $\mathrm{Inf}$ sends $(a_{\bar g})$ to $g \mapsto a_{\bar g}$, and the sequence is exact also at the first term, so inflation has trivial kernel. For abelian $M$ it is an exact sequence of abelian groups. Examples: $M = \mathrm{GL}_d(C)$, with $G = G_K$ and $H = G_{K_\infty}$ or $H$ open in $G_{K_\infty}$; and $M = \hat K_\infty(\eta)$, with $G = \operatorname{Gal}(K_\infty/K)$ and $H = \operatorname{Gal}(K_\infty/K')$ for a finite Galois $K'/K$ inside $K_\infty$.

## Depends on

- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochains, here in the non-abelian form for $H^1$

## Proof depends on

This result has no prerequisites beyond the definitions: the proof is a direct manipulation of $1$-cocycles. A cocycle trivial on $H$ is cohomologous to one constant on the cosets of $H$ with values in $M^H$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.5, p. 44 (restriction and inflation for a closed normal subgroup of a topological group); Proposition 1.113 ((1.82)), p. 44, with its proof, p. 45; used in the proofs of Propositions 4.18 and 4.19, p. 98, and of Proposition 4.46, p. 106 (there with target $H^1(H_K, C(i))^{\Gamma_K}$).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1, p. 234 (the left exact sequence for $\mathrm{GL}_d$ and Serre's conventions for non-abelian $H^1$); proof of Theorem 14.3.4, p. 253 ("the usual proof of inflation-restriction in degree 1 works with continuous 1-cocycles to give a left exact sequence", for $\hat K_\infty(\eta)$).
