# Lifts of the representations modulo ℓ to characteristic 0

Keep the notation of [the Hecke polynomials modulo λ_ℓ](hecke-polynomials-modulo-lambda.md): $K$ contains the $n$-th roots of
unity for every $n \le A$, and $Y$ is the finite set of the polynomials $(1 - \alpha T)(1 - \beta T)$ with $\alpha, \beta \in K$ roots
of unity of order at most $A$. Let $L'$ be the set of $\ell \in L$ with $\ell > A$ such that distinct elements of $Y$ remain
distinct modulo $\lambda_\ell$, and let $\ell \in L'$, with $\widehat{\mathcal{O}}_{\lambda_\ell}$ the completion of the valuation ring of
$\lambda_\ell$ and $K_{\lambda_\ell}$ its fraction field. Then there is a representation

$$\rho \colon G \to \mathrm{GL}_2(\mathbb{C}), \qquad G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}),$$

with the same kernel as $\rho_\ell$, hence finite image isomorphic to $G_\ell$, of the form $\iota \circ \hat\rho$ for a representation
$\hat\rho \colon G \to \mathrm{GL}_2(\widehat{\mathcal{O}}_{\lambda_\ell})$ whose reduction modulo $\lambda_\ell$ is $\rho_\ell$ and a field embedding
$\iota \colon K_{\lambda_\ell} \to \mathbb{C}$ extending $K \subset \mathbb{C}$, unramified outside $N\ell$, and such that for every prime
$p \nmid N\ell$

$$\det(1 - F_{\rho,p} T) \in Y \qquad \text{and} \qquad \det(1 - F_{\rho,p} T) \equiv 1 - a_p T + \varepsilon(p) T^2 \pmod{\lambda_\ell}.$$

This is the construction of §8.6 of Deligne–Serre, before they compare the representations obtained at two primes of
$L'$; they lift to the valuation ring of $\lambda_\ell$, and the lift is taken here over its completion, which is then embedded
into $\mathbb{C}$.

Proof. As $|G_\ell| \le A < \ell$, the order of $G_\ell$ is invertible in $\widehat{\mathcal{O}}_{\lambda_\ell}$, whose residue field is $\mathbb{F}_\ell$. By
[the lifting over a complete ring](lifting-a-representation-over-a-complete-ring.md), the identity representation
$G_\ell \to \mathrm{GL}_2(\mathbb{F}_\ell)$ is the reduction of some $\tilde r \colon G_\ell \to \mathrm{GL}_2(\widehat{\mathcal{O}}_{\lambda_\ell})$, which is injective
because its reduction is. Put $\hat\rho = \tilde r \circ \rho_\ell$. Then $\ker \hat\rho = \ker \rho_\ell$, so $\hat\rho$ is unramified wherever
$\rho_\ell$ is, in particular outside $N\ell$. For $p \nmid N\ell$, by
[the eigenvalues of a representation of a finite group](eigenvalues-of-a-representation-of-a-finite-group-are-roots-of-unity.md),
applied to $\tilde r$ with $n = |G_\ell| \le A$ (the $n$-th roots of unity of $K$ lie in $\widehat{\mathcal{O}}_{\lambda_\ell}$),
$\det(1 - F_{\hat\rho,p} T) = (1 - \alpha T)(1 - \beta T)$ with $\alpha$, $\beta$ roots of unity of order at most $A$ in $K$, so it lies in $Y$; its
reduction modulo $\lambda_\ell$ is $\det(1 - F_{\rho_\ell,p} T)$, which is congruent to $1 - a_p T + \varepsilon(p) T^2$. Finally
[the embedding of the completion](embedding-a-completion-of-a-number-field-into-the-complex-numbers.md) gives $\iota$, and
$\rho = \iota \circ \hat\rho$ has the same kernel and, as $\iota$ is the identity on $K$, the same polynomials $\det(1 - F_{\rho,p} T) \in Y$.

## Depends on

- [Hecke polynomials of a weight-one cusp form modulo λ_ℓ](hecke-polynomials-modulo-lambda.md), for $A$, the enlarged $K$ and $Y$
- [Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), for $\rho_\ell$ and $G_\ell$

## Proof depends on

- [Lifting a representation of order prime to the residue characteristic over a complete ring](lifting-a-representation-over-a-complete-ring.md), for $\tilde r$
- [Eigenvalues of a representation of a finite group are roots of unity](eigenvalues-of-a-representation-of-a-finite-group-are-roots-of-unity.md), for $\det(1 - F_{\hat\rho,p} T) \in Y$
- [Embedding a completion of a number field into the complex numbers](embedding-a-completion-of-a-number-field-into-the-complex-numbers.md), for $\iota$
- [Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), for the congruence of $\det(1 - F_{\rho_\ell,p} T)$
- [Uniform bound on the images of the representations modulo ℓ](../../uniform-bound-on-the-images-of-the-representations-mod-l.md), for $|G_\ell| \le A$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526, from "Soit L′ l'ensemble des l ∈ L tels
  que l > A" to "$\det(1 - F_{\rho,p}T) = 1 - a_pT + \varepsilon(p)T^2$ pour tout p ∤ Nl".
