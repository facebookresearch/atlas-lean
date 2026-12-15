# Block exceedance probability from the conditional excess distribution

Suppose that $n\ge1$
independent observations have common CDF $F$. Let $M_n$ be their maximum, let
$p_u=1-F(u)>0$, and let $F_u(y)$ be the probability that an observation minus $u$ is at most
$y$, conditional on the observation being strictly greater than $u$. For every $y\ge0$,
$\Pr(M_n>u+y)=1-[1-p_u(1-F_u(y))]^n$.

## Sources

- QRM Tutorial, *Extreme value theory*, [§5.1.1, Definition 5.1, displayed maximum CDF](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4) and [§5.2.1, Definition 5.13](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24). These definitions supply the two component formulas. The block-tail identity is proved here without a continuity assumption and for every $y\ge0$, including at or beyond a finite right endpoint.
