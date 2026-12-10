# The constant term of a modular form on `Γ₁(N)` at the cusp `σ ∞`, with scaling matrix `σ`

For a modular form $f$ of weight $k$ on $\Gamma_1(N)$ and $\sigma \in \mathrm{SL}_2(\mathbb{Z})$,
this is the value `UpperHalfPlane.valueAtInfty` of $f|_k\sigma$ at $i\infty$, defined for every
$N$. For $N > 0$ it is the limit of $(f|_k\sigma)(\tau)$ as $\operatorname{Im}\tau \to \infty$
(`ModularForm.tendsto_cuspConstTerm`), that is, the constant term $a_0(f|_k\sigma)$ of the
$q$-expansion of $f|_k\sigma$; for $\sigma = 1$ it is then the constant term of $f$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.2, (1.2.3), p. 508, for the expansions of the $f|_k\sigma$ at the cusps.
