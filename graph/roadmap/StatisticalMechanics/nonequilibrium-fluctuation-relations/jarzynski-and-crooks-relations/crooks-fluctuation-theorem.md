# Crooks fluctuation theorem for work between equilibrium ensembles

Let a system with finite state space be driven by a protocol $\lambda_0 = \lambda_A, \lambda_1, \dots, \lambda_\tau = \lambda_B$ in discrete time, with Markov transition kernels $K_\lambda$ each satisfying detailed balance with respect to the canonical law $\pi_\lambda(x) \propto e^{-\beta E_\lambda(x)}$ (microscopic reversibility: the ratio of the probabilities of a path and of its time reverse under the reversed protocol is $e^{-\beta Q}$, with $Q$ the heat absorbed, Crooks 1999 Eq. (5)); states carry no odd variables (such as momenta), or these are reversed explicitly. The forward process starts in $\pi_{\lambda_A}$, and its step $t = 0, \dots, \tau - 1$ first changes the parameter from $\lambda_t$ to $\lambda_{t+1}$ at fixed state $x_t$ and then moves the state from $x_t$ to $x_{t+1}$ by $K_{\lambda_{t+1}}$. A path $x_0, \dots, x_\tau$ therefore has probability

$$\mathcal P_F(x_0, \dots, x_\tau) = \pi_{\lambda_A}(x_0)\prod_{t=0}^{\tau-1}K_{\lambda_{t+1}}(x_t, x_{t+1}),$$

work $W = \sum_{t=0}^{\tau-1}\bigl[E_{\lambda_{t+1}}(x_t) - E_{\lambda_t}(x_t)\bigr]$ and heat $Q = \sum_{t=0}^{\tau-1}\bigl[E_{\lambda_{t+1}}(x_{t+1}) - E_{\lambda_{t+1}}(x_t)\bigr]$, so that $E_{\lambda_B}(x_\tau) - E_{\lambda_A}(x_0) = W + Q$ (the first law, as in the source).

The reverse process runs the forward steps backwards in the opposite order. It starts at $x_\tau$ drawn from $\pi_{\lambda_B}$ with parameter $\lambda_\tau$, and its step undoing forward step $t$, for $t = \tau - 1, \dots, 0$, first moves the state from $x_{t+1}$ to $x_t$ by the same kernel $K_{\lambda_{t+1}}$ and then changes the parameter from $\lambda_{t+1}$ to $\lambda_t$ at fixed state $x_t$. The reversed path has probability

$$\mathcal P_R(x_\tau, \dots, x_0) = \pi_{\lambda_B}(x_\tau)\prod_{t=0}^{\tau-1}K_{\lambda_{t+1}}(x_{t+1}, x_t),$$

and reverse work $\sum_{t=0}^{\tau-1}\bigl[E_{\lambda_t}(x_t) - E_{\lambda_{t+1}}(x_t)\bigr] = -W$. Detailed balance gives $K_{\lambda_{t+1}}(x_t, x_{t+1})/K_{\lambda_{t+1}}(x_{t+1}, x_t) = e^{-\beta[E_{\lambda_{t+1}}(x_{t+1}) - E_{\lambda_{t+1}}(x_t)]}$ whenever either side is positive, so each forward factor is paired with a reverse factor of the same kernel and

$$\frac{\mathcal P_F(x_0, \dots, x_\tau)}{\mathcal P_R(x_\tau, \dots, x_0)} = \frac{\pi_{\lambda_A}(x_0)}{\pi_{\lambda_B}(x_\tau)}\,e^{-\beta Q} = e^{\beta(W + Q - \Delta F)}e^{-\beta Q} = e^{\beta(W - \Delta F)},$$

with $\Delta F = F_{\lambda_B} - F_{\lambda_A}$ and $F_\lambda = -\beta^{-1}\ln\sum_xe^{-\beta E_\lambda(x)}$. Let $P_F$ and $P_R$ be the laws of the work $W$ in the forward and reverse processes. Then

$$\frac{P_F(W)}{P_R(-W)} = e^{\beta (W - \Delta F)},$$

in the sense that $P_F$ and the reflected law of $-W$ under $P_R$ are mutually absolutely continuous with this Radon–Nikodym derivative (point probabilities when $W$ takes finitely many values; Crooks 1999, Sec. III, Eq. (11)). Integrating gives $E_F[e^{-\beta W}] = e^{-\beta\Delta F}$ (Crooks 1999, Eq. (3)).

## Depends on

- [Canonical distribution at inverse temperature β](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical.md)
- [Boltzmann probability of a state](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)
- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)
- [Helmholtz free energy from the partition function](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md)
- [Detailed balance](../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance.md)

## Proof depends on

- [Work fluctuation theorem between equilibrium ensembles](work-fluctuation-theorem.md)

## Related results

- [Micro Reversible](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/micro-reversible.md)
- [Entropy Production](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/entropy-production.md)
- [Crooks fluctuation theorem](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/fluctuation-theorem.md)
- [Nonequilibrium work relation](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/work-relation.md)

## Expansion

1. Prove that, for the model of the statement with each $K_\lambda$ in detailed balance with $\pi_\lambda$, microscopic reversibility (Eq. (5)) holds (Crooks 1999, Sec. II, remark after Eq. (5), citing ref. 19, Eq. (9)).
2. Prove that the forward work law and the reflected reverse work law are mutually absolutely continuous with Radon–Nikodym derivative $w\mapsto e^{\beta(w-\Delta F)}$ (Crooks 1999, Sec. III, Eq. (11)).

## Sources

- G. E. Crooks, Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences, Phys. Rev. E 60 (1999), 2721–2726, Eqs. (2), (3), (5) and Sec. III, Eq. (11). <https://arxiv.org/abs/cond-mat/9901352>
- G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences", Phys. Rev. E 60 (1999), 2721–2726, Sec. I, Eqs. (2)–(3); Sec. II, Eqs. (5)–(6) and the detailed-balance remark following Eq. (5); Sec. III, Eqs. (9)–(11) (arXiv:cond-mat/9901352v4).
