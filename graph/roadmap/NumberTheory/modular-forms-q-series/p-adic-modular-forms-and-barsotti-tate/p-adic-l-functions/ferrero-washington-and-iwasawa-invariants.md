# Iwasawa invariants and the Ferrero–Washington theorem

By Weierstrass preparation, every nonzero Iwasawa power series $f_\chi(T) \in \mathcal{O}[[T]]$ factors as $\pi^\mu P(T) U(T)$ defining its Iwasawa $\mu$- and $\lambda$-invariants; the Ferrero–Washington theorem proves that $\mu = 0$ for every Kubota–Leopoldt $p$-adic $L$-function and every cyclotomic $\mathbb{Z}_p$-extension of an abelian number field.

**Theorem (Ferrero–Washington, 1979 — Vanishing of the Iwasawa $\mu$-invariant).** Let $p$ be a prime, let $\mathcal{O}$ be the valuation ring of a finite extension of $\mathbb{Q}_p$ with uniformizer $\pi$, and let $f(T) \in \mathcal{O}[[T]]$ be a nonzero power series. By the $p$-adic Weierstrass preparation theorem, $f(T)$ factors uniquely as

$$
f(T) = \pi^{\mu(f)}\,P(T)\,U(T),
$$

where $\mu(f) \in \mathbb{Z}_{\ge 0}$ is the **$\mu$-invariant**, $P(T) \in \mathcal{O}[T]$ is a distinguished monic polynomial of degree $\lambda(f) \in \mathbb{Z}_{\ge 0}$ (the **$\lambda$-invariant**, with all non-leading coefficients divisible by $\pi$), and $U(T) \in \mathcal{O}[[T]]^\times$ is a unit.

1. (**Analytic $\mu = 0$**) For every even primitive Dirichlet character $\chi$ of the first kind ($p q \nmid f_\chi$), the Iwasawa power series $f_\chi(T)$ attached to the Kubota–Leopoldt $p$-adic $L$-function $L_p(s, \chi)$ has $\mu(f_\chi) = 0$ (i.e. $f_\chi(T)$ is not divisible by $\pi$).
2. (**Algebraic $\mu = 0$ for abelian number fields**) For every finite abelian extension $K/\mathbb{Q}$, the cyclotomic $\mathbb{Z}_p$-extension $K_\infty / K$ has Iwasawa class-group growth $|A_n| = p^{\mu p^n + \lambda n + \nu}$ ($n \gg 0$) with $\mu(K_\infty/K) = 0$.

## Remarks

The source's claims beyond the statement above. For a general even primitive Dirichlet character $\chi = \theta\psi$ decomposed into a character $\theta$ of the first kind and a character $\psi$ of the second kind, $L_p(s, \chi)$ is obtained from $f_\theta(T)/H_\theta(T)$ by the substitution $T \mapsto \zeta_\psi(1 + T) - 1$, where $\zeta_\psi$ is a $p$-power root of unity (Washington 1997, Chapter 7, §7.2, Theorem 7.10).

## Expansion

Ferrero and Washington proved $\mu = 0$ by showing normal distribution of $p$-adic digits of algebraic combinations of cyclotomic roots of unity, giving non-vanishing mod $p$ of Stickelberger/Bernoulli sums. Required sub-nodes include:

- $p$-adic Weierstrass preparation theorem for $\mathcal{O}[[T]]$;
- Sinnott's simplification (1984) via independence of rational functions on tori over $\mathbb{F}_p$ and $\Gamma$-transforms of rational measures;
- Iwasawa's class-number growth formula $|A_n| = p^{\mu p^n + \lambda n + \nu}$ and reduction of algebraic $\mu = 0$ to $\mu(f_\chi) = 0$ via Stickelberger's theorem and the reflection principle.

## Depends on

- [Kubota–Leopoldt p-adic L-function](kubota-leopoldt-p-adic-l-function.md)

## Proof depends on

- [Kubota–Leopoldt p-adic L-function](kubota-leopoldt-p-adic-l-function.md)
- [p-adic measures, the Amice transform, and the Mazur Bernoulli measure](mazur-measure-and-amice-transform.md)

## Sources

- Bruce Ferrero and Lawrence C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number fields*, Annals of Mathematics (2) 109 (1979), no. 2, 377–395, <https://doi.org/10.2307/1971116>.
- Warren Sinnott, *On the $\mu$-invariant of the $\Gamma$-transform of a rational function*, Inventiones Mathematicae 75 (1984), no. 2, 273–282, <https://doi.org/10.1007/BF01388565>.
- Lawrence C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83, Springer, 1997, Chapter 7 (§7.2, Theorem 7.10, and §7.5), <https://doi.org/10.1007/978-1-4612-1934-7>.
