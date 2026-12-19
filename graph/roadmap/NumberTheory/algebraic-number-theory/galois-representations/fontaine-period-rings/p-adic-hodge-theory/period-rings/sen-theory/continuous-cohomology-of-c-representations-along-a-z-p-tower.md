# Vanishing over the tower and inflation isomorphisms for C-representations

Let $K$ be a $p$-adic field (a field of characteristic $0$ complete for a discrete valuation with perfect residue field of characteristic $p$), $C = C_K$ the completion of $\bar K$ with valuation $v$, $v(p) = 1$, and $K_\infty/K$ the splitting field of a character $\psi$ in Sen's situation, as on [Almost étale condition and twisted invertibility in Sen's situation](tate-sen-formalism-for-an-infinitely-ramified-character.md). The cyclotomic $\mathbb{Z}_p$-extension is one example. Let $H = G_{K_\infty}$. Let $W$ be a $C$-representation of $G_K$: a finite-dimensional $C$-vector space with the topology of $C^d$ and a continuous semilinear action of $G_K$. All cohomology is continuous cochain cohomology. Then $H^n_{\mathrm{cont}}(H, W) = 0$ for all $n \ge 1$. For $n = 0$ and $n = 1$, inflation $H^n_{\mathrm{cont}}(G_K/H, W^H) \to H^n_{\mathrm{cont}}(G_K, W)$ is an isomorphism, where $W^H$ is a $\hat K_\infty$-vector space with its action of $G_K/H = \operatorname{Gal}(K_\infty/K)$. In particular $H^n_{\mathrm{cont}}(H, C(i)) = 0$ for $n \ge 1$ and all $i \in \mathbb{Z}$.

## Depends on

- [Almost étale condition and twisted invertibility in Sen's situation](tate-sen-formalism-for-an-infinitely-ramified-character.md), for Sen's situation and $K_\infty$
- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochain cohomology

## Proof depends on

- [Almost étale condition and twisted invertibility in Sen's situation](tate-sen-formalism-for-an-infinitely-ramified-character.md), for axiom (TS1) (Brinon–Conrad, Lemma 14.1.3). It gives the averaging cochain $h(g_1, \dots, g_{n-1}) = (-1)^n\sum_{\tau} g_1\cdots g_{n-1}\tau(\alpha) f(g_1, \dots, g_{n-1}, \tau)$ of Lemma 14.3.1 (1), with $v(f - \partial h) \ge v(\partial f) - c_1$.
- the approximation of a continuous cochain on $H$, uniformly to any order, by cochains factoring through finite quotients $H/H_m$ (Lemma 14.3.1 (2), which uses neither (TS1) nor any other input), and the completeness of $W$, which make the averaged cochains converge
- [Inflation–restriction in degree one for continuous cocycles](inflation-restriction-in-degree-one-for-continuous-cocycles.md), for the inflation isomorphism in degree $1$, which Brinon–Conrad prove "by the classical method of proof with 1-cocycles"; in degree $0$ it is $(W^H)^{G_K/H} = W^{G_K}$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.3, p. 250 (setup, following Tate and Berger–Colmez); Lemma 14.3.1 with its proof, pp. 251–252; Proposition 14.3.2 with its proof, p. 252 (the vanishing of $H^n(H, W)$ for $n \ge 1$, and inflation in degrees $0$ and $1$). Proposition 14.3.3, p. 253, whose proof cites "Proposition 14.1.3" for (TS1); the result there is Lemma 14.1.3.
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  proof of Proposition 4.46, p. 106. There, for the cyclotomic $\mathbb{Z}_p$-extension, $H^n(H_K, C(i)) = 0$ for $n > 0$ is proved by the same averaging cochain over the finite levels $\operatorname{Gal}(L/K_\infty)$ "by passing to the limit", without the uniform approximation of Lemma 14.3.1 (2).
