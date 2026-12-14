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

- For the model-specific microscopic-reversibility claim: Crooks (1999), Sec. II, the general remark following Eq. (5), citing reference 19, Eq. (9).
- For the proposed measure interpretation: Crooks (1999), Sec. III, Eq. (11), which states the work-probability relation.

## Related results

The [work fluctuation theorem between equilibrium ensembles](work-fluctuation-theorem.md) states the point-probability relation associated with Crooks (1999), Sec. III, Eq. (11).

The underlying setting and results are recorded in [Micro Reversible](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/micro-reversible.md), [Entropy Production](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/entropy-production.md), [Crooks fluctuation theorem](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/fluctuation-theorem.md), and [Nonequilibrium work relation](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/work-relation.md). These pages cover microscopic reversibility, the path log-ratio on common positive support, the entropy fluctuation theorem, the work relation, and the Jarzynski equality. The [Path](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/path.md), [Reverse Path](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/reverse-path.md), [Cond Path Prob](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/cond-path-prob.md), and [Path Prob](../../../Biology/not-yet-classified/crooks-fluctuation-theorem/path-prob.md) pages give the associated conventions.

## Expansion

1. Resolve the microscopic-reversibility claim for the specific discrete-time model below. Let $S$ be a finite nonempty state space, $\beta>0$ the inverse temperature, $E_\lambda:S\to\mathbb R$ the energy at control parameter $\lambda$, $\pi_\lambda$ its canonical law, and $K_\lambda$ a Markov transition kernel satisfying detailed balance with respect to $\pi_\lambda$. For a protocol $\lambda_0=\lambda_A,\ldots,\lambda_\tau=\lambda_B$, where $\tau$ is a nonnegative integer, the forward process starts in $\pi_{\lambda_A}$. At each $t=0,\ldots,\tau-1$, it changes $\lambda_t$ to $\lambda_{t+1}$ at fixed state $x_t$, then moves to $x_{t+1}$ using $K_{\lambda_{t+1}}$. The reverse process starts in $\pi_{\lambda_B}$ and undoes these steps in decreasing order of $t$: it first moves from $x_{t+1}$ to $x_t$ using the same $K_{\lambda_{t+1}}$, then changes the parameter to $\lambda_t$ at fixed $x_t$. States have no quantities odd under time reversal, or those quantities are reversed explicitly. The assigned forward work $W$ and heat absorbed from the bath $Q$ are

   $$
   W=\sum_{t=0}^{\tau-1}\bigl[E_{\lambda_{t+1}}(x_t)-E_{\lambda_t}(x_t)\bigr],
   $$

   $$
   Q=\sum_{t=0}^{\tau-1}\bigl[E_{\lambda_{t+1}}(x_{t+1})-E_{\lambda_{t+1}}(x_t)\bigr].
   $$

   Establish microscopic reversibility, Eq. (5), with matching positive supports, from detailed balance for this exact ordering. The general remark in Sec. II cites reference 19, Eq. (9), but does not state this model-specific implication.

2. Resolve the proposed interpretation of Eq. (11) as an equality of measures: the forward work law and the reflected reverse work law are mutually absolutely continuous with Radon–Nikodym derivative $w\mapsto e^{\beta(w-\Delta F)}$, where $w\in\mathbb R$ is a work value, $F_\lambda$ denotes the Helmholtz free energy of $\pi_\lambda$, and $\Delta F=F_{\lambda_B}-F_{\lambda_A}$ is the final minus initial Helmholtz free energy. The Sec. III passage states a work-probability relation but does not state this measure formulation.

## Sources

- G. E. Crooks, Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences, Phys. Rev. E 60 (1999), 2721–2726, Eqs. (2), (3), (5) and Sec. III, Eq. (11). <https://arxiv.org/abs/cond-mat/9901352>
- G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences", Phys. Rev. E 60 (1999), 2721–2726, Sec. I, Eqs. (2)–(3); Sec. II, Eqs. (5)–(6) and the detailed-balance remark following Eq. (5); Sec. III, Eqs. (9)–(11) (arXiv:cond-mat/9901352v4).
