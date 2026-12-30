# Number of subfunctions on a block of variables

Let $f:\{0,1\}^n\to\{0,1\}$ be a Boolean function and let $V\subseteq\{1,\dots,n\}$. A *restriction* $\rho:\{1,\dots,n\}\to\{0,1,*\}$ with $\rho^{-1}(*)=V$ fixes every variable $x_j$ with $j\notin V$ to the bit $\rho(j)$ and leaves the variables in $V$ free. The *subfunction* $f|_{\rho}:\{0,1\}^V\to\{0,1\}$ maps $y\in\{0,1\}^V$ to $f(x)$, where $x_j=y_j$ for $j\in V$ and $x_j=\rho(j)$ for $j\notin V$. The *number of subfunctions of $f$ on $V$*, written $c_V(f)$, is the number of distinct functions $f|_{\rho}$ as $\rho$ ranges over the $2^{n-|V|}$ restrictions with $\rho^{-1}(*)=V$. For a partition of $\{1,\dots,n\}$ into blocks $V_1,\dots,V_m$ one writes $c_i(f)=c_{V_i}(f)$.

When $V=\{1,\dots,n\}$, the only restriction fixes no variable and $c_V(f)=1$; when $V=\emptyset$, every subfunction is a constant and $c_V(f)\le2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, paper 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Section 4: restrictions, the restricted function $f|_{\rho}$ and the count $c_i(f)$ before Theorem 25).
- Paul Beame, Nathan Grosshans, Pierre McKenzie, Luc Segoufin, "Nondeterminism and an abstract formulation of Nečiporuk's lower bound method", arXiv:1608.01932v1, 2016, https://arxiv.org/abs/1608.01932v1 (Section 2.1: subfunctions $f|_{\rho}$ and their number $r_V(f)$).
