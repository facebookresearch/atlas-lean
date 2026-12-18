# At most one non-goal state is possible at each step

Let $K_1,\ldots,K_m$ be complex $d\times d$ matrices with $d,m\ge 1$ and
$\sum_i K_i^\dagger K_i=I_d$. In the goal QOMDP $Q(K)$ built from this measurement, fix any
stationary policy $\pi$ and start at $\rho_0=I_{d+1}/(d+1)$. Let $\rho_k$ be the random state
after $k$ steps and $\rho_g$ the projector onto the last coordinate.

For each $k\ge 0$, the set

$$
\{\rho : \rho\ne\rho_g,\ \Pr_\pi(\rho_k=\rho)>0\}
$$

has at most one element. The *policy path* has $\sigma_k$ equal to this element when it exists
and to $\rho_g$ when the set is empty. In particular $\sigma_0=\rho_0$.

## Depends on

- [Goal QOMDPs and finite-time reachability](goal-qomdps.md)
- [Turning measurement outcomes into actions of a goal QOMDP](measurement-actions.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §IV.A, Lemma 6 and Definition 6, p. 8.
