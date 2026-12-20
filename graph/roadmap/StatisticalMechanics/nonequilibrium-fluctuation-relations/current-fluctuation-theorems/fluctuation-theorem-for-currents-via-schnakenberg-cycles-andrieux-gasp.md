# Fluctuation theorem for currents via Schnakenberg cycles

Let a Markov jump process on a finite nonempty state space $\Omega$ have transition rates $W(\omega \to \omega') \ge 0$, a jump being allowed exactly when its reverse is: $W(\omega \to \omega') > 0$ if and only if $W(\omega' \to \omega) > 0$, for $\omega \ne \omega'$. Let $T$ be a spanning tree of $\Omega$ whose edges are allowed jumps, and list the allowed jumps outside $T$ as chords $l$, each edge once, in one orientation $a_l \to b_l$ (Schnakenberg's construction). The affinity of the fundamental cycle of chord $l$ is

$$\mathcal{A}_l = \ln\frac{W(a_l \to b_l)}{W(b_l \to a_l)} + \sum_{u \to v} \ln\frac{W(u \to v)}{W(v \to u)},$$

the sum over the steps $u \to v$ of the tree path from $b_l$ back to $a_l$. For real $\lambda = (\lambda_l)_l$, let $L_\lambda$ be the tilted generator, $L_\lambda(\omega', \omega) = W(\omega \to \omega')\, e^{-\sum_l \lambda_l s_l(\omega, \omega')}$ for $\omega' \ne \omega$, where $s_l(\omega, \omega')$ is $1$ for the jump $a_l \to b_l$, $-1$ for $b_l \to a_l$ and $0$ otherwise, and $L_\lambda(\omega, \omega) = -\sum_{\omega' \ne \omega} W(\omega \to \omega')$; and let

$$E_{\omega_0}\bigl[e^{-\lambda \cdot G(t)}\bigr] = \sum_{\omega'} \bigl(e^{t L_\lambda}\bigr)(\omega', \omega_0)$$

be the generating function of the chord currents $G_l(t)$ (jumps $a_l \to b_l$ minus jumps $b_l \to a_l$ up to time $t$) from the initial state $\omega_0$. Then for every $\lambda$ there is $Q(\lambda)$ with $-\frac1t \ln E_{\omega_0}[e^{-\lambda \cdot G(t)}] \to Q(\lambda)$ as $t \to \infty$ for every initial state $\omega_0$, and

$$Q(\lambda) = Q(\mathcal{A} - \lambda).$$

## Remarks

Andrieux and Gaspard (Eqs. (34)–(39) of arXiv:cond-mat/0512254) take an irreducible continuous-time Markov jump process on a finite state space in which every transition has a reverse, in its stationary state, orient its edges, choose a spanning tree and let each chord define an oriented fundamental cycle; they define the scaled cumulant generating function of the chord currents $J_c(t)$ by $Q(\eta) = -\lim_{t\to\infty} \frac1t \ln E[e^{-\eta\cdot J(t)}]$ and prove $Q(\eta) = Q(A - \eta)$ for all $\eta$, with $-Q(\eta)$ the dominant eigenvalue of the tilted generator (their Eq. (47)). The expectation is written here through the tilted generator, as in their proof (the Feynman–Kac representation); the limit exists and is the same from every initial state, so the stationary state plays no part.

Consequently the large deviation rate function $I$ of the empirical currents $j(t) = J(t)/t$ satisfies $I(-j) - I(j) = A \cdot j$: the probabilities of $j(t)$ near $j$ and of $j(t)$ near $-j$ have logarithmic ratio $t\, A\cdot j$ as $t \to \infty$ (their Eqs. (71)–(74)); the [large-deviation form of the fluctuation theorem for currents](large-deviation-form-of-the-fluctuation-theorem-for-currents.md) and the [Legendre-transform symmetry](current-fluctuation-theorem/h-neg.md) state it. The process is a chain with a [rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) and its [path](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md); changing the spanning tree changes the cycle currents and affinities.

## Informally uses

- [Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md): the source identifies $-Q(\lambda)$ with the leading (Perron) eigenvalue of $L_\lambda$ (their Eq. (47)); Perron–Frobenius applies to the nonnegative matrix $L_\lambda + cI$ for large $c$, whose Perron root is $c - Q(\lambda)$.

## Sources

- D. Andrieux and P. Gaspard, Fluctuation theorem for currents and Schnakenberg network theory, J. Stat. Phys. 127 (2007), 107–131, Eqs. (34)–(39), (45)–(59), (71)–(74). <https://arxiv.org/abs/cond-mat/0512254>
