# Probability of missing the goal along a policy path

Consider the goal QOMDP $Q(K)$ constructed from $m\ge 1$ Kraus matrices $K_i$ of dimension
$d\ge 1$, with $\sum_i K_i^\dagger K_i=I_d$. Start at $\rho_0=I_{d+1}/(d+1)$ and let $\pi$
be any stationary policy. Write $\rho_k$ for the random state after $k$ steps.

Write $\sigma_k$ for the policy path: the unique possible non-goal state at time $k$ if there
is one, and the goal $\rho_g$ otherwise. For $n\ge 1$ write

$$
i_k=\pi(\sigma_{k-1})\quad(1\le k\le n),\qquad
P_n=K_{i_n}\cdots K_{i_1}.
$$

Let $D=I_d/(d+1)$ be the upper left $d\times d$ block of $\rho_0$. The probability of being
outside the goal at time $n$ is

$$
\Pr_\pi(\rho_n\ne\rho_g)=\operatorname{Tr}(P_n D P_n^\dagger).
$$

When this trace is positive, the state on that branch is

$$
\sigma_n=\frac{(P_n D P_n^\dagger)\oplus 0}{\operatorname{Tr}(P_n D P_n^\dagger)}.
$$

When the trace vanishes the policy path uses the goal instead, without normalizing a zero matrix.

## Depends on

- [Goal QOMDPs and finite-time reachability](goal-qomdps.md)
- [Turning measurement outcomes into actions of a goal QOMDP](measurement-actions.md)
- [At most one non-goal state is possible at each step](unique-non-goal-state.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §IV.A, Definition 5 (initial state), Lemma 6, Definition 6 and Lemmas 7–9, especially equation (47), pp. 8–9.
