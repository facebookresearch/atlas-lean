# The conditional Rasch log-likelihood has no unique maximizer on an item graph that is not strongly connected

Let $N\ge 1$ people answer the same $k\ge 1$ items, let $H=\{\beta\in\mathbb R^k:\sum_i\beta_i=0\}$, and let $\ell_x:H\to\mathbb R$ be the [conditional log-likelihood](conditional-log-likelihood-for-rasch-item-difficulties.md) of the item difficulties for an observed table $x$ of binary answers. The score of a person is the number of their correct answers. The *item graph* of $x$ has the $k$ items as vertices and an arc $i\to j$ whenever some person answered $i$ correctly and $j$ incorrectly.

1. Let $A$ be a set of items with $0<|A|<k$ such that no arc leads from an item of $A$ to an item outside $A$. Let $d\in H$ be the vector with $d_i=k-|A|$ for $i\in A$ and $d_i=-|A|$ for $i\notin A$. Then, for every $\beta\in H$, the function $t\mapsto\ell_x(\beta+td)$ is nondecreasing on $\mathbb R$.
2. Suppose that the item graph is not [strongly connected](../../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md). Then such a set $A$ exists, and $\ell_x$ does not have exactly one maximizer on $H$. If at least one person has a score strictly between $0$ and $k$, then $\ell_x$ has no maximizer on $H$; otherwise $\ell_x$ is zero on $H$.

## Depends on

- [Conditional log-likelihood for Rasch item difficulties](conditional-log-likelihood-for-rasch-item-difficulties.md)
- [Strongly connected vertex set of a digraph](../../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md)

## Proof depends on

- [Strict concavity of the conditional Rasch log-likelihood](strict-concavity-of-the-conditional-rasch-log-likelihood.md)
- A strictly concave function has at most one maximizer on a convex set (`StrictConcaveOn.eq_of_isMaxOn` in Mathlib).

## Expansion

Compare the second part with the article by Fischer cited below.

## Sources

- Helmut Strasser, *The covariance structure of cml-estimates in the Rasch model*, peer-reviewed manuscript dated 23 August 2012, Statistics & Risk Modeling, §1, p. 2, (1), and §3, pp. 10–11, (14), <https://research.wu.ac.at/ws/portalfiles/portal/19849780/covariance_final.pdf>, for the conditional log-likelihood. The manuscript uses item easiness, the negative of the difficulty used here.
- G. H. Fischer, *On the existence and uniqueness of maximum-likelihood estimates in the Rasch model*, Psychometrika 46(1) (1981), pp. 59–77, <https://eric.ed.gov/?id=EJ246453>, background on the question.
- The statement in this form and its proof are derived here.
