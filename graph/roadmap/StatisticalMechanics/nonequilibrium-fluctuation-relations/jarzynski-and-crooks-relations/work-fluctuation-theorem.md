# Work fluctuation theorem between equilibrium ensembles

Assume the [Micro Reversible](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/micro-reversible.md) setting with $\beta>0$ and canonical initial densities: $\rho_F(s)=e^{-\beta E_0(s)}/Z_0$ and $\rho_R(\bar s)=e^{-\beta E_1(s)}/Z_1$ for every state $s$, where $E_0$ and $E_1$ are the energies at the initial and final values $\lambda_A$ and $\lambda_B$ of the control parameter, and $Z_0=\sum_s e^{-\beta E_0(s)}$ and $Z_1=\sum_s e^{-\beta E_1(s)}$ are the [partition functions](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md) (each initial density is the [canonical distribution](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical.md) of its energies). Let $\Delta F=F_B-F_A=-\beta^{-1}\ln Z_1+\beta^{-1}\ln Z_0$ be the difference of the [Helmholtz free energies](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md). For a forward path $x=(x_0,\dots,x_n)$ and a reverse path $y=(y_0,\dots,y_n)$, let the forward and reverse works be

$$
W_F[x]=E_1(x_n)-E_0(x_0)-Q_F[x],\qquad W_R[y]=E_0(\bar y_n)-E_1(\bar y_0)-Q_R[y],
$$

with the forward and reverse heats $Q_F$ and $Q_R$ of the setting, as in the [Nonequilibrium work relation](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/work-relation.md). For each real $w$ let

$$
P_F(w)=\sum_{x:\,W_F[x]=w}P_F[x],\qquad P_R(w)=\sum_{y:\,W_R[y]=w}P_R[y],
$$

where $P_F[x]$ and $P_R[y]$ are the [path probabilities](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/path-prob.md) of the forward and reverse processes. Then, for every $w\in\mathbb R$,

$$
P_F(w)=e^{\beta(w-\Delta F)}P_R(-w).
$$

## Depends on

- [Micro Reversible](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/micro-reversible.md)
- [Path](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/path.md)
- [Reverse Path](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/reverse-path.md)
- [Cond Path Prob](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/cond-path-prob.md)
- [Path Prob](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/path-prob.md)
- [Entropy Production](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/entropy-production.md)
- [Crooks fluctuation theorem](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/fluctuation-theorem.md)
- [Nonequilibrium work relation](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/work-relation.md)
- [Canonical distribution at inverse temperature β](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical.md)
- [Boltzmann probability of a state](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)
- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)
- [Helmholtz free energy from the partition function](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md)

## Proof depends on

- [Crooks fluctuation theorem](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/fluctuation-theorem.md), Crooks (1999), Sec. I, Eq. (2).
- [Nonequilibrium work relation](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/work-relation.md), Crooks (1999), Sec. III, Eq. (10), applied to the forward and reverse processes.

## Remarks

The source's claims beyond the statement above.

$$
\frac{{\mathrm P}_{\mathrm F}(+\beta W)}{{\mathrm P}_{\mathrm R}(-\beta W)}
=e^{-\Delta F}e^{+\beta W}.
$$

— Crooks, arXiv:cond-mat/9901352v4, Sec. III, Eq. (11).

As typeset there, the first exponent lacks $\beta$, and Eq. (2) with Eq. (10) gives the factor with exponent $-\beta\Delta F$.

## Sources

- G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences", Phys. Rev. E 60 (1999), 2721–2726, Sec. I, Eq. (2), and Sec. III, Eqs. (9)–(11) (arXiv:cond-mat/9901352v4).
