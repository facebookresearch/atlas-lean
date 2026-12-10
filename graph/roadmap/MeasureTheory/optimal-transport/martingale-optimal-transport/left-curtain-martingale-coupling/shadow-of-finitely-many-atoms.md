# The shadow of finitely many atoms is built atom by atom

In the notation of the [shadow](the-shadow-of-a-measure.md), let $\delta_1, \delta_2, \dots$ be atoms (of possibly zero mass), $\mu_n = \delta_1 + \dots + \delta_n$, and assume $\mu_n \preceq_E \nu$ for all $n$. Then $\nu_n = S^\nu(\mu_n)$ satisfies $\nu_0 = 0$ and $\nu_n = \nu_{n-1} + S^{\nu - \nu_{n-1}}(\delta_n)$ for $n \ge 1$. In particular $\nu_n - \nu_k$ is the shadow of $\mu_n - \mu_k$ in $\nu - \nu_k$, and $\nu_n$ does not depend on the order of the first $n$ atoms.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [The shadow of an atom plus a measure](the-shadow-of-an-atom-plus-a-measure.md)

## Proof

By induction on $n$; for $n = 1$ the recurrence reads $\nu_1 = S^\nu(\delta_1)$. Assume it for all families and some $n \ge 1$, and write $\mu_{n+1} = \delta_1 + \mu'_n$ with $\mu'_j = \delta_2 + \dots + \delta_{j+1}$. By [the atom-plus-measure lemma](the-shadow-of-an-atom-plus-a-measure.md), $\mu'_n \preceq_E \nu' := \nu - \nu_1$ and $\nu_{n+1} = \nu_1 + S^{\nu'}(\mu'_n)$; applied to $\mu_n = \delta_1 + \mu'_{n-1}$ it gives $\nu_n = \nu_1 + S^{\nu'}(\mu'_{n-1})$. By the induction hypothesis for the atoms $\delta_2, \delta_3, \dots$ in $\nu'$,

$$S^{\nu'}(\mu'_n) = S^{\nu'}(\mu'_{n-1}) + S^{\nu' - S^{\nu'}(\mu'_{n-1})}(\delta_{n+1}),$$

and $\nu' - S^{\nu'}(\mu'_{n-1}) = \nu - \nu_n$. Hence $\nu_{n+1} = \nu_n + S^{\nu - \nu_n}(\delta_{n+1})$. Applying the recurrence from index $k$ on, in $\nu - \nu_k$, shows that $\nu_n - \nu_k$ is the shadow of $\mu_n - \mu_k$ there, and since $\nu_n = S^\nu(\mu_n)$ depends only on $\mu_n$, it does not depend on the order of the atoms.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Lemma 4.13 and its proof, and Remark 4.14.
