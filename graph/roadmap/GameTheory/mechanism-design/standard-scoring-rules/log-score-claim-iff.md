# The LMSR is the unique normalized log market scoring rule

Let $I$ be a finite set of $n$ outcomes and $b>0$ the liquidity. A share vector is
$q\in\mathbb R^I$, a cost function $C$ assigns a real cost to each $q$, and a price
function assigns positive prices $P_i(q)$ with $\sum_{i\in I} P_i(q)=1$ for every $q$.
This normalization rules out the empty outcome set.

The log-score claim relation

$$
q_i-(C(q)-C(0))=b\bigl(\log P_i(q)-\log P_i(0)\bigr)
$$

for every $q$ and $i$, together with $C(0)=b\log n$ and equal prices at zero shares,
holds exactly when the cost and prices are given by the LMSR formulas

$$
C(q)=b\log\sum_{j\in I} e^{q_j/b},\qquad
P_i(q)=\frac{e^{q_i/b}}{\sum_{j\in I} e^{q_j/b}}.
$$
