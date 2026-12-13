# Left continuity of the slope filtration

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, let $D$ be a $\varphi$-module over $K_0$ with its subspaces $D^\mu$, $\mu \in \mathbb{Q}$, as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), and put $D^{>\mu} = \bigcup_{\mu' > \mu} D^{\mu'}$ and $D^{<\mu} = \bigcap_{\mu' < \mu} D^{\mu'}$. Then:

1. for every short exact sequence $0 \to D_1 \to D \to D_2 \to 0$ of $\varphi$-modules over $K_0$ with $D_1 = D^{\mu_0}$ for some $\mu_0 \in \mathbb{Q}$, the sequence $0 \to D_1^\mu \to D^\mu \to D_2^\mu \to 0$ is exact for every $\mu \in \mathbb{Q}$;
2. for every $\mu$ there is $\mu' < \mu$ with $D^{\mu'} = D^\mu$; in particular the filtration is left continuous, $D^{<\mu} = D^\mu$;
3. if $\mu = d/h$ with $d \in \mathbb{Z}$, $h \ge 1$, $l = \dim_{K_0} D^\mu \ge 1$ and $D^\mu = D^{>\mu}$, then $D^\mu = D^{\mu'}$ for $\mu' = (ld + 1)/(lh)$;
4. if $D \ne 0$, then $a = \sup\{\lambda \in \mathbb{Q} : D^\lambda = D\}$ is a rational number and $D^a = D$.

## Remarks

See also on main: [Newton Number eq add of exact](../newton-number-eq-add-of-exact.md).

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$

## Proof depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for Proposition 8.27 (independence of the lattice and of the pair $(h, d)$, the description of $D^\mu$ by finitely generated orbits) and the left exactness of $D \mapsto D^\mu$ (Lemma 8.28 (1)), with which item 1 is proved for $\mu = \mu_0$ by a lattice $M$ of $D$ stable under $\varphi_{h,d}$ with $M \cap D^{\mu_0}$ stable under $\varphi_{h,d_0}$, and then for $\mu < \mu_0$ from the sequence $0 \to D^\mu/D^{\mu_0} \to D/D^{\mu_0} \to D/D^\mu \to 0$; item 1 reduces item 2 to the case $D^\mu = 0$ and item 3 to the case $D = D^\mu$
- Dirichlet's approximation theorem, which with item 3 and a denominator $q > \dim_{K_0} D$ gives item 4; item 2 gives $D^a = D$

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Katz's 1979 paper on slope filtrations of F-crystals in Astérisque 63 (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §8.2.2, Lemma 8.28 (2) with its proof, pp. 201–202; the definitions of $D^{>\mu}$ and $D^{<\mu}$ and Lemma 8.29 with its proof, pp. 202–203; Corollary 8.30 with its proof, p. 203. Fontaine–Ouyang state Lemma 8.29 (2) for $\dim_{K_0} D^\mu = l$ without the condition $l \ge 1$, under which $\mu'$ is defined, and Corollary 8.30 without the condition $D \ne 0$, under which $a$ is finite.
