# Interior margins and the cross-product contrast

Let $K\ge 1$ be an integer and $0<\delta\le 1/2$. For each $1\le i\le K$ let
$A_i,B_i,C_i,D_i$ be the nonnegative real entries, in row order, of a $2\times 2$ table
with total $T_i>0$. Suppose both row sums and both column sums are at least $\delta T_i$.
Write

$$
H=\sum_{i=1}^K T_i,\qquad P=\sum_{i=1}^K \frac{A_iD_i}{T_i},\qquad
Q=\sum_{i=1}^K \frac{B_iC_i}{T_i}.
$$

Let $R=P/Q$ when $Q>0$ and $R=0$ otherwise. For every $\psi>0$ and $\varepsilon>0$,

$$
Q=0\quad\text{or}\quad |R-\psi|\ge\varepsilon
\qquad\Longrightarrow\qquad
|P-\psi Q|\ge \frac{\delta^2\varepsilon}{4(1+\psi+\varepsilon)}H.
$$

## Depends on

- [Mantel–Haenszel summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md)

## Proof depends on

Only elementary inequalities for nonnegative real numbers.

## Expansion

Check the argument in the change description, in particular the case $Q=0$.

## Sources

The summary odds ratio page fixes the quotient convention. The deterministic bound is derived here.
