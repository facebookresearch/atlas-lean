# Modular symbols on $X_0(N)$

Let $N \ge 1$, let $X_0(N)$ be the compact Riemann surface $\mathfrak{H}^*/\Gamma_0(N)$ of the
[modular curve](modular-curve-of-a-group-of-level-n.md) for
[$\Gamma_0(N)$](congruence-subgroup-gamma0.md), where $\mathfrak{H}^* = \mathfrak{H} \cup \mathbb{P}^1(\mathbb{Q})$, of genus $g$,
and let $S_2(\Gamma_0(N))$ be the space of weight-two [cusp forms](cusp-form.md) for $\Gamma_0(N)$. Write
$H_1(X_0(N), R) = H_1(X_0(N), \mathbb{Z}) \otimes_{\mathbb{Z}} R$ for $R = \mathbb{Q}, \mathbb{R}$.

1. The pairing
   $\langle \gamma, f \rangle = \int_\gamma 2\pi i\, f(z)\,dz$ of $H_1(X_0(N), \mathbb{R})$ with $S_2(\Gamma_0(N))$ is an exact
   duality of real vector spaces of dimension $2g$, viewing $S_2(\Gamma_0(N))$ as a real vector space.
2. For $\alpha, \beta \in \mathfrak{H}^*$, the **modular symbol** $\{\alpha, \beta\}$ is the unique element of
   $H_1(X_0(N), \mathbb{R})$ with
   $\langle \{\alpha, \beta\}, f \rangle = \int_\alpha^\beta 2\pi i\, f(z)\,dz$ for every $f \in S_2(\Gamma_0(N))$, the integral taken
   along any path from $\alpha$ to $\beta$ in $\mathfrak{H}^*$.
3. If $\beta = M\alpha$ for some $M \in \Gamma_0(N)$, then $\{\alpha, \beta\}$ is the class of the closed path on $X_0(N)$ that
   a path from $\alpha$ to $\beta$ projects to, so it lies in $H_1(X_0(N), \mathbb{Z})$.

## Depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](modular-curve-of-a-group-of-level-n.md), for the compact Riemann surface $X_0(N)$
- [Congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md)
- [Cusp form](cusp-form.md), for $S_2(\Gamma_0(N))$

## Proof depends on

This node has no prerequisites.

The rest of its proof is that of the source below.

## Sources

- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press, 1997; online
  edition (the second edition with its errata corrected),
  <https://johncremona.github.io/book/fulltext/chapter2.pdf>, cited by the page numbers printed in it:
  Chapter II, §2.1.2, pp. 9–10, the integral homology, the closed-path symbols $\{\alpha, M\alpha\}$, the real duality
  (2.1.3) with $S_2(G)$, and the definition of $\{\alpha, \beta\}$ for arbitrary $\alpha, \beta$ by that duality;
  Proposition 2.1.1 (7), p. 12, for $\{\alpha, M\alpha\}$ in the integral homology; §2.2, p. 15, for the case
  $G = \Gamma_0(N)$.
