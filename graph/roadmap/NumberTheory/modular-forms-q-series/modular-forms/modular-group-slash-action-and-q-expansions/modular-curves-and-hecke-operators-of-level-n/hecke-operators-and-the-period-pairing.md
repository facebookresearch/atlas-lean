# Hecke operators are adjoint under the period pairing

Let $N \ge 1$, let $p$ be a prime not dividing $N$, let $T_p$ be the
[Hecke operator](hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md) on the space $S_2(\Gamma_0(N))$
of weight-two [cusp forms](cusp-form.md) for [$\Gamma_0(N)$](congruence-subgroup-gamma0.md), which for
$\Gamma = \Gamma_0(N)$ is

$$(T_p f)(z) = p\, f(pz) + \frac{1}{p} \sum_{r = 0}^{p - 1} f\Bigl(\frac{z + r}{p}\Bigr),$$

and let $T_p$ act on [modular symbols](modular-symbols-on-x0-n.md) as on the page of
[Hecke operators on modular symbols](hecke-operators-on-modular-symbols.md). Then for all
$\alpha, \beta \in \mathfrak{H}^* = \mathfrak{H} \cup \mathbb{P}^1(\mathbb{Q})$ and every $f \in S_2(\Gamma_0(N))$,

$$\langle T_p\{\alpha, \beta\}, f \rangle = \langle \{\alpha, \beta\}, T_p f \rangle,$$

where $\langle \gamma, f \rangle = \int_\gamma 2\pi i\, f(z)\,dz$ is the period pairing.

## Remarks

The [period map and the Hecke operators $T_\ell$](../../component-groups-and-periods-of-modular-curves/period-map-hecke/period-map-hecke-tlin.md)
state the dual form for closed paths: the periods of $T_\ell f$ on $\Gamma_0(N)$ are the image of those of $f$ under the
Hecke operator on homomorphisms $\Gamma_0(N) \to \mathbb{C}$. The statement above also covers symbols between cusps
that are not $\Gamma_0(N)$-equivalent.

## Depends on

- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T_p$ on $S_2(\Gamma_0(N))$
- [Modular symbols on $X_0(N)$](modular-symbols-on-x0-n.md), for $\{\alpha, \beta\}$ and the period pairing
- [Hecke operators $T_p$ on modular symbols](hecke-operators-on-modular-symbols.md), for $T_p\{\alpha, \beta\}$
- [Cusp form](cusp-form.md), for $S_2(\Gamma_0(N))$
- [Congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md)

## Proof depends on

This node has no prerequisites.

The rest of its proof is that of the source below: the action of a matrix of positive determinant on a weight-two form
and on a symbol are compatible under the period pairing, by the change of variables $w = Mz$.

## Sources

- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press, 1997; online
  edition (the second edition with its errata corrected),
  <https://johncremona.github.io/book/fulltext/chapter2.pdf>, cited by the page numbers printed in it:
  Chapter II, §2.4, pp. 18–19, the action of matrices of positive determinant on weight-two forms, the Hecke operator
  $T_p$ on $S_2(N)$ for $p \nmid N$ in the form displayed above, the compatibility of the matrix actions with the duality
  between cusp forms and homology, and its consequence for $T_p$.
