# Companion form of the order-$p$ recursion

Let $d$ and $p$ be natural numbers, let
$A_1, \dots, A_p$ be real $d \times d$ matrices, and let $\mathbf{A}$ be their $dp \times dp$
companion matrix: in $d \times d$ blocks, its first block row is $(A_1, A_2, \dots, A_p)$, and for
$2 \le i \le p$ its $i$-th block row has the identity matrix $I_d$ in block column $i - 1$ and
zeros elsewhere. If sequences $(x_t)_{t \in \mathbb{Z}}$ and $(e_t)_{t \in \mathbb{Z}}$ in
$\mathbb{R}^d$ satisfy $x_t = \sum_{k=1}^p A_k x_{t-k} + e_t$ for every $t \in \mathbb{Z}$, then
the stacked vectors $\mathbf{x}_t = (x_t, x_{t-1}, \dots, x_{t-p+1})$ and
$\mathbf{e}_t = (e_t, 0, \dots, 0)$ in $\mathbb{R}^{dp}$ satisfy
$\mathbf{x}_t = \mathbf{A}\mathbf{x}_{t-1} + \mathbf{e}_t$ for every $t \in \mathbb{Z}$.

## Sources

- derived here, for the companion form of E. Herbst, *ECON 616: Lecture Four: VARs*, lecture notes, Georgetown University, last updated March 13, 2025 (the version read), pp. 4–5, https://edherbst.net/teaching/georgetown/lectures/lecture-four-vars.pdf, which is stated there for a vector autoregression with an intercept.
