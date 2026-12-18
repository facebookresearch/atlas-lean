# Frobenius elements fill the image of a finite Galois representation

Let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, let $k$ be a field and $\varphi \colon G \to
\mathrm{GL}_n(k)$ a continuous representation, for the discrete topology on $k$, with finite image, unramified outside a
finite set $S$ of primes. Then every element of $\varphi(G)$ is a Frobenius element $F_{\varphi,p}$ for some prime $p
\notin S$, with $F_{\varphi,p}$ as on [Semisimple Galois representations with the same Frobenius
polynomials](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md). In particular, if the
coefficients of $\det(1 - F_{\varphi,p} T)$ lie in a subfield $k_0$ of $k$ for every $p \notin S$, then the coefficients
of $\det(1 - sT)$ lie in $k_0$ for every $s \in \varphi(G)$.

[The conditional form of this statement](../exists-is-arith-frob-at-eq-of-chebotarev.md) assumes the Chebotarev density
theorem, in a form stated there, as a hypothesis, and drops the condition that $\varphi$ is unramified outside $S$.

Proof. The kernel of $\varphi$ cuts out a finite Galois extension $L/\mathbb{Q}$, unramified outside $S$, with
$\operatorname{Gal}(L/\mathbb{Q}) \cong \varphi(G)$. By the [Chebotarev density
theorem](../../../adeles-class-field-theory/chebotarev-density-theorem.md) every conjugacy class of
$\operatorname{Gal}(L/\mathbb{Q})$ is the Frobenius class of infinitely many primes, so of some $p \notin S$.

This is the step (6.12.1) of Deligne–Serre: "Le groupe $\varphi(G)$ est fini; d'après le théorème de Čebotarev, tout
élément de $\varphi(G)$ est de la forme $F_{\varphi,p}$, avec $p \nmid Nl$".

## Depends on

- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for unramified representations and Frobenius elements

## Proof depends on

- [Chebotarev density theorem](../../../adeles-class-field-theory/chebotarev-density-theorem.md), applied to the finite Galois extension cut out by $\varphi$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.12 and (6.12.1), p. 523; §3.1 and (3.1.1), pp. 512–513,
  for Frobenius elements.
