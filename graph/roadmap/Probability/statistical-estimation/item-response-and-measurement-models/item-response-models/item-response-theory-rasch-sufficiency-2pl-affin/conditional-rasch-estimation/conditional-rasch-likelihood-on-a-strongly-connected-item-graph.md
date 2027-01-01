# The conditional Rasch log-likelihood attains its maximum on a strongly connected item graph

Let $N\ge 1$ people answer the same $k\ge 1$ items, let $H=\{\beta\in\mathbb R^k:\sum_i\beta_i=0\}$, and let $\ell_x:H\to\mathbb R$ be the [conditional log-likelihood](conditional-log-likelihood-for-rasch-item-difficulties.md) of the item difficulties for an observed table $x$ of binary answers. Write $r_v$ for the number of correct answers of person $v$. The *item graph* of $x$ has the $k$ items as vertices and an arc $i\to j$ whenever some person answered $i$ correctly and $j$ incorrectly; the score of such a person lies strictly between $0$ and $k$.

Suppose that the item graph is [strongly connected](../../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md): every item reaches every other item by a directed path. Then

$$
(k-1)\,\ell_x(\beta)\le-\Bigl(\max_{1\le i\le k}\beta_i-\min_{1\le i\le k}\beta_i\Bigr)\qquad\text{for every }\beta\in H.
$$

Consequently $\ell_x$ attains its maximum on $H$, and every point $\beta$ at which it does so satisfies

$$
\max_{1\le i\le k}\beta_i-\min_{1\le i\le k}\beta_i\le(k-1)\sum_{v=1}^N\log\binom{k}{r_v}.
$$

## Depends on

- [Conditional log-likelihood for Rasch item difficulties](conditional-log-likelihood-for-rasch-item-difficulties.md)
- [Strongly connected vertex set of a digraph](../../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md)

## Proof depends on

- [Strict concavity of the conditional Rasch log-likelihood](strict-concavity-of-the-conditional-rasch-log-likelihood.md)
- [Coercive functional on a Hilbert space](../../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/coercive-functional.md)
- [Minimisation of a coercive convex functional](../../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/minimum-of-a-coercive-convex-functional.md)
- [Number of fixed-cardinality subsets](../../../../../../SetTheory/finite-sets/card-powerset-card.md), for the number of answer patterns of a given score in the value $\ell_x(0)$

## Expansion

Compare the existence part with the article by Fischer cited below, and look for a published form of the two bounds.

## Sources

- Helmut Strasser, *The covariance structure of cml-estimates in the Rasch model*, peer-reviewed manuscript dated 23 August 2012, Statistics & Risk Modeling, §1, p. 2, (1), and §3, pp. 10–11, (14), <https://research.wu.ac.at/ws/portalfiles/portal/19849780/covariance_final.pdf>, for the conditional log-likelihood. The manuscript uses item easiness, the negative of the difficulty used here.
- G. H. Fischer, *On the existence and uniqueness of maximum-likelihood estimates in the Rasch model*, Psychometrika 46(1) (1981), pp. 59–77, <https://eric.ed.gov/?id=EJ246453>, background on the question.
- The two bounds and their proof are derived here.
