# Last-iterate convergence for optimistic Hedge with zero previous loss

Let $A$ be a
matrix with entries in $[0,1]$ and nonempty finite row and column sets. At a pure profile
$(i,j)$ the row cost is $1-A_{ij}$ and the column cost is $A_{ij}$. Thus the row player
maximizes $x^\top A y$ and the column player minimizes it. Assume there is a unique Nash
equilibrium $(x^\star,y^\star)$, not necessarily fully mixed.

The target is the following: there is $\eta_0>0$ such that for every $0\lt \eta\lt \eta_0$ there
are a round $T\ge0$ and a rate $\eta'>0$ for which every run described below converges in
its last iterate to $(x^\star,y^\star)$. Through round $T$, both the profiles and the losses
agree with `optimisticHedge` at rate $\eta$, which starts with uniform play and zero previous
loss. From round $T$ onward, compute each action's expected cost against the current opposing
strategy. If its current and previous costs are $u$ and $v$, multiply its current weight by
$\exp(-\eta'(2u-v))$, then normalize each player's weights.

Source for comparison: Daskalakis and Panageas, *Last-Iterate Convergence: Zero-Sum Games
and Constrained Min-Max Optimization*, ITCS 2019, Theorems 1 and 5; see also
arXiv:1807.04252v5, Theorem 2.7. Their uniform initialization repeats the initial profile.
The source does not prove convergence for the initialization stated here: the zero previous
loss doubles the first loss in the exponent. Their extension to interior starting profiles
allows the permissible rate to depend on those profiles.
