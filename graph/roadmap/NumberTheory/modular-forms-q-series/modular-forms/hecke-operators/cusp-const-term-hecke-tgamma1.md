# The constant terms of `T_p f` at the cusps

Let $f$ be a modular form of type
$(k, \varepsilon)$ on $\Gamma_1(N)$ and $p \nmid N$ a prime. For
$\sigma \in \mathrm{SL}_2(\mathbb{Z})$ with bottom row $(c, d)$, the constant term of $T_p f$ at the
cusp $\sigma\infty$ is
$\varphi_f(pc, d) + p^{k-1}\varphi_f(c, pd)$, where $\varphi_f$ is `ModularForm.cuspConstFun f`, the
constant terms of $f$ as a function of the bottom row modulo $N$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.2, (1.2.3), p. 508, and §1.6, (1.6.1), p. 509, for the expansions at the cusps and the operator `T_p`; the formula is worked out here.
