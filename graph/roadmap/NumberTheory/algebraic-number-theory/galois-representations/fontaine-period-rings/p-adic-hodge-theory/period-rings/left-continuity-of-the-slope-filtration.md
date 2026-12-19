# Left continuity of the slope filtration

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, let $D$ be a $\varphi$-module over $K_0$ with its subspaces $D^\mu$, $\mu \in \mathbb{Q}$, as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), and put $D^{>\mu} = \bigcup_{\mu' > \mu} D^{\mu'}$ and $D^{<\mu} = \bigcap_{\mu' < \mu} D^{\mu'}$. Then:

1. for every short exact sequence $0 \to D_1 \to D \to D_2 \to 0$ of $\varphi$-modules over $K_0$ with $D_1 = D^{\mu_0}$ for some $\mu_0 \in \mathbb{Q}$, the sequence $0 \to D_1^\mu \to D^\mu \to D_2^\mu \to 0$ is exact for every $\mu \in \mathbb{Q}$;
2. for every $\mu$ there is $\mu' < \mu$ with $D^{\mu'} = D^\mu$; in particular the filtration is left continuous, $D^{<\mu} = D^\mu$;
3. if $\mu = d/h$ with $d \in \mathbb{Z}$, $h \ge 1$, $l = \dim_{K_0} D^\mu \ge 1$ and $D^\mu = D^{>\mu}$, then $D^\mu = D^{\mu'}$ for $\mu' = (ld + 1)/(lh)$;
4. if $D \ne 0$, then $a = \sup\{\lambda \in \mathbb{Q} : D^\lambda = D\}$ is a rational number and $D^a = D$.

See also: [Newton Number eq add of exact](../newton-number-eq-add-of-exact.md).

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$

## Proof depends on

- [Splitting off the least slope of a φ-module over K_0](splitting-off-the-least-slope.md), applied repeatedly
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the description of $D^\mu$ by bounded orbits
- [Compatible stable lattice at a slope cutoff](compatible-stable-lattice-at-a-slope-cutoff.md), for the lattice used at the cutoff $\mu_0$ in item 1
- [Bounded Frobenius iterates above a quotient lattice](bounded-frobenius-iterates-above-a-quotient-lattice.md), for the uniform bound on lifted iterates in item 1
- [Shrinking of finite Frobenius orbit windows](shrinking-of-finite-frobenius-orbit-windows.md), for the lattice estimate in item 2
- [Rank bound for Frobenius nilpotence modulo p](rank-bound-for-frobenius-nilpotence-modulo-p.md), for the exponent $l$ in item 3

## Expansion

Compare the statement with Katz's paper on slope filtrations of F-crystals in Astérisque 63 (1979) and find the locator there. The proof reads all four assertions off the decomposition of $D$ into pure $\varphi$-modules.

An alternative proof uses lattice estimates. Fontaine–Ouyang, §8.2.2, supplies a compatible stable lattice and a uniform bound on lifted iterates for item 1, a shrinking estimate for finite orbit windows for item 2, and a rank bound for nilpotence modulo $p$ for item 3. It remains to spell out how these estimates give exactness and the two filtration identities, and how Dirichlet approximation gives rationality of the endpoint and left continuity gives attainment.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), §8.2.2, Lemma 8.28 (2), pp. 201–202, the definitions of $D^{>\mu}$ and $D^{<\mu}$ and Lemma 8.29, pp. 202–203, and Corollary 8.30, p. 203 (not read; unverified), for the definitions and the form of the four assertions. The conditions $l \ge 1$ in item 3 and $D \ne 0$ in item 4 are added, since $\mu'$ and $a$ are not defined without them.
- The proof given with this page is derived here.
