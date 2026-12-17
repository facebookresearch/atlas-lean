# Work fluctuation theorem between equilibrium ensembles

Let $S$ be a finite set of states with an involution $s\mapsto\bar s$, let $n\ge1$ and $\beta>0$, and let $M_0,\dots,M_{n-1}$ (forward protocol) and $M^R_0,\dots,M^R_{n-1}$ (time-reversed protocol) be stochastic matrices on $S$. A path is a sequence $x=(x_0,\dots,x_n)$ of states, and its time reversal is $(\bar x_n,\dots,\bar x_0)$. Let $Q_F$ and $Q_R$, the forward and reverse heats, be real functions of paths with $Q_R[(\bar x_n,\dots,\bar x_0)]=-Q_F[x]$ for every path $x$, and assume microscopic reversibility: $\prod_{i<n}M_i(x_i,x_{i+1})=e^{-\beta Q_F[x]}\prod_{i<n}M^R_i(\bar x_{n-i},\bar x_{n-i-1})$ for every path $x$ (Crooks, 1999, Eqs. (5) and (6)). Take [canonical](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical.md) initial densities: $\rho_F(s)=e^{-\beta E_0(s)}/Z_0$ and $\rho_R(\bar s)=e^{-\beta E_1(s)}/Z_1$ for every state $s$, where $E_0$ and $E_1$ are the energies at the initial and final values $\lambda_A$ and $\lambda_B$ of the control parameter, and $Z_0=\sum_s e^{-\beta E_0(s)}$ and $Z_1=\sum_s e^{-\beta E_1(s)}$ are the [partition functions](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md). Let $\Delta F=F_B-F_A=-\beta^{-1}\ln Z_1+\beta^{-1}\ln Z_0$ be the difference of the [Helmholtz free energies](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md). For a forward path $x=(x_0,\dots,x_n)$ and a reverse path $y=(y_0,\dots,y_n)$, let the forward and reverse works be

$$
W_F[x]=E_1(x_n)-E_0(x_0)-Q_F[x],\qquad W_R[y]=E_0(\bar y_n)-E_1(\bar y_0)-Q_R[y],
$$

with the heats $Q_F$ and $Q_R$ above. For each real $w$ let

$$
P_F(w)=\sum_{x:\,W_F[x]=w}P_F[x],\qquad P_R(w)=\sum_{y:\,W_R[y]=w}P_R[y],
$$

where $P_F[x]=\rho_F(x_0)\prod_{i<n}M_i(x_i,x_{i+1})$ and $P_R[y]=\rho_R(y_0)\prod_{i<n}M^R_i(y_i,y_{i+1})$ are the path probabilities of the forward and reverse processes. Then, for every $w\in\mathbb R$,

$$
P_F(w)=e^{\beta(w-\Delta F)}P_R(-w).
$$

## Depends on

- [Canonical distribution at inverse temperature β](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical.md)
- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)
- [Helmholtz free energy from the partition function](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md)

## Proof depends on

- [Crooks fluctuation theorem](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/fluctuation-theorem.md)
- [Cond Path Prob](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/cond-path-prob.md)
- [Entropy Production](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/entropy-production.md)
- [Boltzmann probability of a state](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)

## Sources

- G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences", Phys. Rev. E 60 (1999), 2721–2726, Sec. I, Eq. (2), and Sec. III, Eqs. (9)–(11) (arXiv:cond-mat/9901352v4).
