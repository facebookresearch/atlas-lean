# Weighted feedback arc set on tournaments

Let $V$ be a finite set of vertices and $b$ a real number. An [instance](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/library/MathlibExt/GameTheory/SocialChoice/WeightedFeedbackArcSet.lean#L71) assigns a real weight $w_{xy}$ to each ordered pair of vertices. For every $x \ne y$ it requires

$$
w_{xy} \ge 0, \qquad b \le w_{xy} + w_{yx} \le 1.
$$

The tournament problem fixes $0 < b \le 1$. The definition of optimality works for any real $b$ for which an instance is given. The diagonal weights $w_{xx}$ are unrestricted.

A candidate solution is a strict total order $r$ on $V$. Write $y <_r x$ when $r$ places $y$ before $x$. The [cost](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/library/MathlibExt/GameTheory/SocialChoice/WeightedFeedbackArcSet.lean#L94) charges exactly the weight pointing against the order for each pair:

$$
C(r) = \sum_{x \in V} \sum_{y \in V,\ y <_r x} w_{xy}.
$$

The problem asks for an **optimal order**: $r$ is optimal if and only if $C(r) \le C(s)$ for every strict total order $s$ on $V$. If $V$ is empty or has one vertex, the sum is empty and every order is optimal.

Two instances with $b = 1$ illustrate the objective:

- In the [unweighted case](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/library/MathlibExt/GameTheory/SocialChoice/WeightedFeedbackArcSet.lean#L144), a relation $T$ orients each pair of distinct vertices in exactly one direction. Set $w_{xy}=1$ if $T(x,y)$ holds and $0$ otherwise. Loops do not affect the cost.
- For [Kemeny–Young rank aggregation](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/library/MathlibExt/GameTheory/SocialChoice/WeightedFeedbackArcSet.lean#L188), take $m \ge 1$ strict total orders $\pi_1,\ldots,\pi_m$ on $V$. Set $w_{xy}$ to the fraction of these orders that place $x$ before $y$. With decidable equality on $V$, the [cost identity](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/library/MathlibExt/GameTheory/SocialChoice/WeightedFeedbackArcSet.lean#L241) gives $C(r)=K(r)/m$, where the [Kemeny score](../../voting-rules-and-majority-relations/voting-rules/kemeny-score.md) $K(r)$ sums the [Kendall tau distances](../../voting-rules-and-majority-relations/voting-rules/kendall-tau.md) from the input orders to $r$. Thus the cost counts disagreements on unordered pairs, averaged over the rankings.

## Sources

- ATLAS, [weighted feedback arc set: instances, cost and optimality](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/library/MathlibExt/GameTheory/SocialChoice/WeightedFeedbackArcSet.lean#L71-L105), with the two special cases linked above.
- C. Kenyon-Mathieu and W. Schudy, [*How to Rank with Few Errors: A PTAS for Weighted Feedback Arc Set on Tournaments*](http://static.cs.brown.edu/people/claire/stoc07.pdf), STOC 2007, ACM, camera-ready version, §1, Problem 1 and the discussion of Kemeny–Young rank aggregation (not read; unverified).
