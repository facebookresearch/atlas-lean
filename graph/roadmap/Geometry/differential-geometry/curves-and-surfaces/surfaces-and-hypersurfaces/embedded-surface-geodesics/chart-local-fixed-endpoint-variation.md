# Realizing a chart-supported tangent field by a variation

Let $S\subset\mathbb R^3$ be a smooth embedded surface without boundary, $a<b$, and $c:[a,b]\to S$ smooth. Let $J\subset(a,b)$ be an open interval with $c(J)\subset U$, where $U$ is open in $S$ and $\psi:\Omega\to U$ is a smooth parametrization with smooth inverse from an open set $\Omega\subset\mathbb R^2$. Let $V:[a,b]\to\mathbb R^3$ be smooth with $V(t)\in T_{c(t)}S$ and with the closure of $\{t:V(t)\ne 0\}$ a compact subset of $J$. For $t\in J$, put $u(t)=\psi^{-1}(c(t))$ and let $w(t)\in\mathbb R^2$ be the unique vector satisfying $D\psi(u(t))w(t)=V(t)$. For some $\epsilon>0$, the formula $c_s(t)=\psi(u(t)+s w(t))$ for $t\in J$ and $c_s(t)=c(t)$ for $t\notin J$ defines a smooth map $(-\epsilon,\epsilon)\times[a,b]\to S$. This family has $c_0=c$, fixes both endpoints, and satisfies $\left.\partial_s c_s(t)\right|_{s=0}=V(t)$ for every $t\in[a,b]$.

## Depends on

- [Tangent vectors of a surface](../smooth-embedded-surface-patches/tangent-vectors.md)

## Proof depends on

None.

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, §2.2.3, Exercise 2.16 and its coordinate hint, p. 91, restricted to fields compactly supported in one chart.
