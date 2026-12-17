# Signed vertex Laplacian for the area operator

Let $S$ be an embedded analytic surface and $v\in S$ a vertex of a finite analytic graph with $n$ edges. Subdivide the graph if needed so that every edge incident at $v$ has only one endpoint there, and orient all such edges away from $v$. Choose a positive and a negative local side of $S$ at $v$. For each incident edge $e_I$, set $\kappa_I=+1$ if its initial open segment lies on the positive side, $-1$ if it lies on the negative side, and $0$ if it lies in $S$. The zero class is the overlapping case, termed tangential in the 1997 paper. An edge leaving $S$ on one side has the corresponding sign even when its tangent vector at $v$ lies in $T_vS$. For $1\le i\le3$, choose generators $\tau_i\in\mathfrak{su}(2)$ with $-2\operatorname{tr}(\tau_i\tau_j)=\delta_{ij}$ and define $X_{I,i}$ on smooth cylindrical data $\psi:SU(2)^n\to\mathbb C$ by differentiating the replacement $g_I\mapsto g_I\exp(t\tau_i)$ at $t=0$, with every other argument fixed. The graph-level signed vertex Laplacian is the operator

$$
\Delta_{S,v}\psi=\sum_{i=1}^3\sum_{I,J\,\mathrm{incident\ at}\,v}\kappa_I\kappa_J X_{I,i}X_{J,i}\psi.
$$

The inner sum is over ordered pairs, including $I=J$. It is zero if there are no incident edges.

## Depends on

- [Smooth cylindrical functions of edge holonomies](cylindrical-holonomy-functions.md)

## Proof depends on

None.

## Sources

- A. Ashtekar and J. Lewandowski, "Quantum theory of geometry: I. Area operators", Classical and Quantum Gravity 14 (1997), A55–A81; arXiv:gr-qc/9602046v2; doi:10.1088/0264-9381/14/1A/006; Sec. III, Eq. (3.21) and the immediately following paragraph.
- A. Ashtekar and J. Lewandowski, "Background independent quantum gravity: a status report", Classical and Quantum Gravity 21 (2004), R53–R152; arXiv:gr-qc/0404018v2; doi:10.1088/0264-9381/21/15/R01; Eq. (4.40), for the sign determined by the elementary edge segment.
