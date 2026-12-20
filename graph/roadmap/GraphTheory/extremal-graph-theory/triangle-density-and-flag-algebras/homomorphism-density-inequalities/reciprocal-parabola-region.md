# The region bounded by reciprocal points on the parabola

Let $P_r=(1/r,1/r^2)$ for each positive integer $r$. The region $\mathcal R$ is the **closed** convex hull in $\mathbb R^2$ of all $P_r$. Its upper boundary is the segment $y=x$ from $(0,0)$ to $(1,1)$. Its lower boundary joins $P_{r+1}$ to $P_r$ by a straight segment for every $r\ge 1$ and includes their limit $(0,0)$.

Explicitly, at $x=0$ the only point is $(0,0)$. For $0<x\le 1$, choose $r\ge 1$ with $1/(r+1)\le x\le 1/r$. Then $(x,y)\in\mathcal R$ exactly when

$$
\frac{(2r+1)x-1}{r(r+1)}\le y\le x.
$$

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §3, definition of $\mathcal R$ between Definition 3.2 and Lemma 3.3; Appendix A, opening paragraph.
