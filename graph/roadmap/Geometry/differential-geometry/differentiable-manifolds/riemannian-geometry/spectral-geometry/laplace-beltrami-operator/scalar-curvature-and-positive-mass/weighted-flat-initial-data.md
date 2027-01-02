# Weighted asymptotic flatness for initial data

For initial data $(M^n,g,k)$ take parameters

$$
p>n,\qquad (n-2)/2<q<n-2,\qquad q_0>0,\qquad 0<\alpha\le 1-n/p.
$$

Asymptotic flatness of **type $(p,q,q_0,\alpha)$** requires local
$C^{2,\alpha}$ regularity of $g$ and $C^{1,\alpha}$ regularity of $k$.
Off a compact set there must be a chart onto the exterior of a closed ball
about zero in $\mathbb R^n$. With $\delta$ Euclidean there, require

$$
g-\delta\in W^{2,p}_{-q},\qquad k\in W^{1,p}_{-1-q},\qquad
(\mu,J)\in C^{0,\alpha}_{-n-q_0}.
$$

For several ends use a finite disjoint union of such exteriors, with the
conditions on each. In the Jang argument, **type $(2,p,q,q_0,\alpha)$** uses
Eichmair's Definition 1: $g\in C^{2,\alpha}(M)$, $k\in C^{1,\alpha}(M)$,
a $C^{3,\alpha}$ end chart and the displayed weighted conditions.

Here are the weight conventions in an exterior chart of dimension $d$,
with $r=|x|$. For an integer $m\ge0$, $1\le s<\infty$ and real $b$,
$W^{m,s}_{-b}$ requires local Sobolev regularity and finite norm

$$
\left(\int \sum_{|I|\le m}|r^{b+|I|}\partial^I f|^s\,r^{-d}\,dx\right)^{1/s}.
$$

The multi-index $I$ denotes weak derivatives here. For $C^{m,\alpha}_{-b}$,
also written $O^{m,\alpha}(r^{-b})$, use local $C^{m,\alpha}$ regularity and
finiteness of

$$
\sum_{|I|\le m}\sup_x r^{b+|I|}|\partial^I f(x)|+
\sum_{|I|=m}[r^{b+m+\alpha}\partial^I f]_{\alpha},
$$

where the brackets denote the ordinary Hölder seminorm. Use components
for tensors, extend $\delta$ smoothly across the interior, and add ordinary
unweighted norms on finitely many precompact charts covering the core.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Sobolev class on a Euclidean domain](../../../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Hölder regularity](../../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-holder.md)

## Proof depends on

None.

## Sources

- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, §2, Definitions 1–3 and multi-end remark, pp. 5–6; notation after Definition 4, p. 7.
- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://arxiv.org/abs/1206.2553v3), Comm. Math. Phys. 319 (2013), arXiv:1206.2553v3, §1, Definition 1 and (1), pp. 1–2; multiple ends, p. 4.
