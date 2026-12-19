# Decomposition into Eisenstein series and translates of primitive cusp forms

**Theorem (Deligne–Serre, §1.9, p. 510).** Let $N \ge 1$ and $k \ge 1$ be integers, and let $\varepsilon$ be a Dirichlet character modulo $N$ with $\varepsilon(-1)=(-1)^k$. For each positive divisor $M$ of $N$ through which $\varepsilon$ factors under reduction on units, write $\varepsilon_M$ for the resulting character modulo $M$.

Every modular form $f$ of type $(k,\varepsilon)$ on $\Gamma_0(N)$ has a unique decomposition, for $z$ in the upper half-plane,

$$
f(z)=E(z)+\sum_{(M,g,d)} c_{M,g,d}\,g(dz).
$$

Here $E$ belongs to the Eisenstein subspace of weight $k$, level $N$, and character $\varepsilon$. The triples consist of an eligible divisor $M$ as above, a primitive cusp form $g$ of type $(k,\varepsilon_M)$ on $\Gamma_0(M)$, and a positive divisor $d$ of $N/M$. Each $g$ is normalized to have first Fourier coefficient $1$, as in §1.7. The coefficients $c_{M,g,d}$ are complex and only finitely many are nonzero. Uniqueness means that $f$ determines both $E$ and the coefficient of each distinct triple.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md)
- [Primitive forms of type (k, ε) on Γ₀(N)](primitive-forms-of-type-k-epsilon.md)
- [Raising the level by $z \mapsto dz$](level-raise.md)

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.9, p. 510 (decomposition and uniqueness); §1.7, p. 509 (normalization of primitive forms).
