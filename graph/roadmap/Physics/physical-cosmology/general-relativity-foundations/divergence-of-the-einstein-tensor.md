# The Einstein tensor has zero divergence

The Einstein tensor is divergence-free for every smooth Lorentzian metric in dimension at least four, independently of the matter equations.

Let $g$ have signature $(-,+,\ldots,+)$ on a smooth $n$-manifold, $n\ge 4$, and let $\nabla$ be its Levi-Civita connection. Use the Ricci trace of $X\mapsto R(X,Y)Z$ with $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$ and scalar curvature $S=g^{ab}\mathrm{Ric}_{ab}$. For the Einstein tensor $G$, with repeated upper and lower indices summed against the inverse metric,

$$
\nabla^a G_{ab}=\nabla^a(\mathrm{Ric}_{ab}-\tfrac12 S g_{ab})=0,\qquad \nabla^a=g^{ac}\nabla_c.
$$

## Depends on

- [Einstein tensor of a Lorentzian metric](einstein-tensor.md)
- [Covariant divergence of a two-tensor](covariant-divergence-of-a-two-tensor.md)

## Proof depends on

- [Twice-contracted Bianchi identity for the Ricci tensor](twice-contracted-bianchi-identity.md)
- [Covariant differentiation commutes with metric contraction](differentiating-a-metric-contraction.md)

## Sources

- Sean M. Carroll, [*Lecture Notes on General Relativity*](https://arxiv.org/pdf/gr-qc/9712019v1#page=88), arXiv:gr-qc/9712019v1, §3, p. 81, (3.93)–(3.96).
