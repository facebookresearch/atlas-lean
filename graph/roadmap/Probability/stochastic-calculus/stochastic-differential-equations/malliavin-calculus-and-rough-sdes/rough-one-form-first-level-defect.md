# First-level additivity defect for rough integration of a one-form

Fix positive integers $d,m$, a time $T>0$, and exponents $2<p<\gamma<3$. Let $X=(1,X^1,X^2)$ be a degree-two multiplicative functional over $\mathbb R^d$ on $[0,T]$, with $X^1_{s,t}=x_t-x_s$ for a continuous path $x:[0,T]\to\mathbb R^d$. Assume its second level satisfies $\tfrac12(X^2_{s,t}+\tau X^2_{s,t})=\tfrac12 X^1_{s,t}\otimes X^1_{s,t}$, where $\tau(v\otimes w)=w\otimes v$. Let $\omega$ be a continuous nonnegative function of pairs $0\le s\le t\le T$, zero on the diagonal and superadditive in the sense that $\omega(s,u)+\omega(u,t)\le\omega(s,t)$ for $s\le u\le t$. Assume $\|X^j_{s,t}\|\le\omega(s,t)^{j/p}$ for $j=1,2$, using Euclidean norms in the standard tensor coordinates.

Let $\theta:\mathbb R^d\to\operatorname{Lin}(\mathbb R^d,\mathbb R^m)$ be a bounded continuously differentiable one-form with bounded derivative, where $\operatorname{Lin}$ denotes the space of linear maps. Assume $\|D\theta(a)-D\theta(b)\|\le H\|a-b\|^{\gamma-2}$ for all $a,b\in\mathbb R^d$ and some finite $H\ge0$, using operator norms for the derivatives. Define the linear map $L_a$ on two-tensors by $L_a(v\otimes w)=(D\theta(a)[v])(w)$ and set $I_{s,t}=\theta(x_s)X^1_{s,t}+L_{x_s}(X^2_{s,t})$. Then there is a finite constant $C$ independent of $s,u,t$ such that, for every $0\le s\le u\le t\le T$,

$$
\|I_{s,t}-I_{s,u}-I_{u,t}\|\le C\,\omega(s,t)^{\gamma/p}.
$$

## Depends on

- [Multiplicative functional of degree $n$ (Lyons)](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/is-multiplicative-functional.md)
- [Control function (Lyons)](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/is-control.md)
- [$p$-variation controlled by $\omega$ (Lyons)](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/is-controlled-by.md)

## Proof depends on

None.

## Sources

- T. J. Lyons, Differential equations driven by rough signals, Rev. Mat. Iberoam. 14 (1998), 215–310, doi:10.4171/RMI/240, Section 3.2, equations (3.31) and (3.33)–(3.36), and the degree-one case of the almost-multiplicativity estimate on p. 288.
