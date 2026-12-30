# Well-posedness for continuous uniformly elliptic diffusion matrices without drift

Fix $d \ge 1$ and use the notation of the [Stroock–Varadhan martingale problem](stroock-varadhan-diffusion-martingale-problem.md). Let $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ be bounded and continuous, and suppose there is $\lambda > 0$ with $\langle \xi, a(t, y)\, \xi \rangle \ge \lambda |\xi|^2$ for all $(t, y) \in [0, \infty) \times \mathbb R^d$ and $\xi \in \mathbb R^d$. Then for every $(s, x) \in [0, \infty) \times \mathbb R^d$ the martingale problem for $(0, a)$, that is with zero drift, starting at $(s, x)$ has exactly one solution.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Existence for the Stroock–Varadhan martingale problem with bounded continuous coefficients](existence-for-continuous-coefficients-by-approximation.md)
- [Uniqueness for diffusion matrices uniformly close to a constant positive definite matrix](uniqueness-of-the-law-for-nearly-constant-diffusions.md)
- [Regular conditional laws of a martingale-problem solution at a stopping time](../../../markov-chains/martingale-problems/regular-conditional-laws-of-a-martingale-problem.md)

## Expansion

This node is still high-level. Existence is the [approximation theorem](existence-for-continuous-coefficients-by-approximation.md) with $b = 0$. A good expansion of uniqueness adds planned pages for:

- **Localization.** If two coefficient pairs agree on an open set $U$ of space-time, and uniqueness holds for one of them from every starting point, then any two solutions of the other started in $U$ agree on $\mathcal B_\tau$, where $\tau$ is the exit time from $U$ (uniqueness is determined locally).
- **Local perturbation.** Fix $T$ and $\ell$. By uniform continuity of $a$ on $[0, T] \times \{|y| \le \ell\}$ and the bounds $\lambda I \le a \le \Lambda I$, every point $(t_0, y_0)$ there has a space-time neighbourhood on which $a$ is within the perturbation range $\varepsilon(d, \lambda, \Lambda)$ of $C = a(t_0, y_0)$; outside it, $a$ can be replaced by a coefficient within $\varepsilon$ of $C$ everywhere, for which [uniqueness near a constant matrix](uniqueness-of-the-law-for-nearly-constant-diffusions.md) holds.
- **Pasting.** Two solutions from $(s, x)$ agree on $\mathcal B_{\tau_1}$ at the first exit time $\tau_1$ from such a neighbourhood; their [regular conditional laws](../../../markov-chains/martingale-problems/regular-conditional-laws-of-a-martingale-problem.md) given $\mathcal B_{\tau_1}$ solve the martingale problem from $(\tau_1, X_{\tau_1})$, so they agree up to the next exit time $\tau_2$, and by induction on $\mathcal B_{\tau_n}$ for every $n$; this gives agreement up to the exit time from $[0, T] \times \{|y| \le \ell\}$, and then on all of $\mathcal B_\infty$ by letting $T, \ell \to \infty$.

## Remarks

The source's claims beyond the statement above. The source states existence and uniqueness for zero drift when $a$ is bounded, continuous and nondegenerate at every point $(t, y)$ (Remark 4.14, p. 68), and notes that uniqueness is determined locally: if every point has a neighbourhood on which the coefficients coincide with a pair whose martingale problem has at most one solution from each starting point, then so does the original pair (Remark 4.18, p. 73).

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7, Remark 4.14 (p. 68: existence by approximation with smooth coefficients, uniqueness by exit times from small space-time neighbourhoods and conditioning) and Section 4.9, Remark 4.18 (p. 73).
