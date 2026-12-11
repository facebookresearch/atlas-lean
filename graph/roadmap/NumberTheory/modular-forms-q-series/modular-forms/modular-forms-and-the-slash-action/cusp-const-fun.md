# The constant terms of a modular form on `Γ₁(N)`, as a function of the bottom row

For a
modular form $f$ of weight $k$ on $\Gamma_1(N)$ and $v \in (\mathbb{Z}/N\mathbb{Z})^2$, the value
at $v$ is the constant term `ModularForm.cuspConstTerm f σ_v` of $f|_k\sigma_v$ for a chosen
$\sigma_v \in \mathrm{SL}_2(\mathbb{Z})$ whose bottom row reduces to $v$ modulo $N$, and $0$ if
there is no such $\sigma_v$. It is linear in $f$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.2, (1.2.3), and §1.4, p. 508.
