# Heterogeneous mean-field network contagion threshold

In the finite-degree heterogeneous mean-field SIS model with $\lambda = \beta / \mu$ and $\lambda_c^{\mathrm{HMF}} = \langle k \rangle / \langle k^2 \rangle$, the inactive state $\rho = 0$ is globally asymptotically stable on $[0, 1]^D$ for $\lambda \le \lambda_c^{\mathrm{HMF}}$ and gives way to a unique positive equilibrium for $\lambda > \lambda_c^{\mathrm{HMF}}$.

## Statement

Let $D \subset \mathbb{Z}_{\ge 1}$ be a finite nonempty set of positive degrees with positive weights $p_k > 0$ ($\sum_{k \in D} p_k = 1$), mean $\langle k \rangle = \sum_{k \in D} k p_k$, and second moment $\langle k^2 \rangle = \sum_{k \in D} k^2 p_k$. Put $\lambda = \beta / \mu > 0$ and

$$
\lambda_c^{\mathrm{HMF}} = \frac{\langle k \rangle}{\langle k^2 \rangle} > 0.
$$

Then for the heterogeneous mean-field SIS ODEs on $[0, 1]^D$:

1. (**Subthreshold extinction.**) If $\lambda \le \lambda_c^{\mathrm{HMF}}$, then $\rho = 0$ is the unique equilibrium in $[0, 1]^D$ and every trajectory $\rho(t)$ starting in $[0, 1]^D$ converges to $0$ as $t \to \infty$.
2. (**Superthreshold persistence.**) If $\lambda > \lambda_c^{\mathrm{HMF}}$, then $\rho = 0$ is linearly unstable, and there exists a unique nonzero equilibrium $\rho^* \in (0, 1)^D$, given by $\rho_k^* = \frac{\lambda k \Theta^*}{1 + \lambda k \Theta^*}$ where $\Theta^* \in (0, 1)$ is the unique positive root of

    $$
    \frac{\lambda}{\langle k \rangle} \sum_{k \in D} \frac{k^2 p_k}{1 + \lambda k \Theta^*} = 1.
    $$

Moreover, for a sequence of finite-cutoff degree distributions with $\langle k \rangle \to \bar{k} \in (0, \infty)$ and $\langle k^2 \rangle \to \infty$ (such as power-law networks with $2 < \gamma \le 3$), the threshold vanishes: $\lambda_c^{\mathrm{HMF}} \to 0$.

## Proof idea

At any equilibrium with $\Theta = \Theta(\rho) > 0$, solving $-\mu \rho_k + \beta k (1 - \rho_k) \Theta = 0$ gives $\rho_k = \frac{\lambda k \Theta}{1 + \lambda k \Theta}$. Substituting into $\Theta = \frac{1}{\langle k \rangle} \sum_{k \in D} k p_k \rho_k$ and dividing by $\Theta > 0$ gives $F(\Theta) = 1$, where

$$
F(\Theta) = \frac{\lambda}{\langle k \rangle} \sum_{k \in D} \frac{k^2 p_k}{1 + \lambda k \Theta}.
$$

The map $F$ is continuous and strictly decreasing on $[0, 1]$, with $F(0) = \lambda / \lambda_c^{\mathrm{HMF}}$ and

$$
F(1) = \frac{1}{\langle k \rangle} \sum_{k \in D} \frac{\lambda k^2 p_k}{1 + \lambda k} < \frac{1}{\langle k \rangle} \sum_{k \in D} k p_k = 1,
$$

so a unique root $\Theta^* \in (0, 1)$ exists if and only if $\lambda > \lambda_c^{\mathrm{HMF}}$. For global decay when $\lambda \le \lambda_c^{\mathrm{HMF}}$, differentiating $\Theta(\rho(t))$ gives

$$
\frac{d\Theta}{dt} = \mu\left(\frac{\lambda \langle k^2 \rangle}{\langle k \rangle} - 1\right)\Theta - \frac{\beta}{\langle k \rangle} \sum_{k \in D} k^2 p_k \rho_k \Theta \le -\frac{\beta}{\langle k \rangle} \Theta \sum_{k \in D} k^2 p_k \rho_k \le 0,
$$

with equality on $[0, 1]^D$ only at $\rho = 0$, so LaSalle's invariance principle yields $\rho(t) \to 0$.

## Depends on

- [Heterogeneous mean-field network SIS model](heterogeneous-mean-field-network-sis-model.md)

## Proof depends on

- [Heterogeneous mean-field network SIS model](heterogeneous-mean-field-network-sis-model.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- R. Pastor-Satorras and A. Vespignani, ["Epidemic spreading in scale-free networks"](https://doi.org/10.1103/PhysRevLett.86.3200), *Physical Review Letters* 86 (2001), no. 14, 3200–3203, Equations (4)–(7).
- R. Pastor-Satorras, C. Castellano, P. Van Mieghem, and A. Vespignani, ["Epidemic processes in complex networks"](https://doi.org/10.1103/RevModPhys.87.925), *Reviews of Modern Physics* 87 (2015), no. 3, 925–979, Section III.B.
- A. Lajmanovich and J. A. Yorke, ["A deterministic model for gonorrhea in a nonhomogeneous population"](https://doi.org/10.1016/0025-5564(76)90125-5), *Mathematical Biosciences* 28 (1976), no. 3–4, 221–236, Theorem 3.1.
