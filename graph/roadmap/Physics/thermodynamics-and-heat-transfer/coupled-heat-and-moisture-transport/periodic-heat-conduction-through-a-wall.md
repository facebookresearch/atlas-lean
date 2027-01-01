# Periodic heat conduction through a wall

Let a wall layer of thickness $L>0$ have the thermal conductivity $\lambda>0$ and the heat capacity $c>0$ per volume, so that the temperature satisfies $c\,\partial_tu=\lambda\,\partial_x^2u$ for $0<x<L$. Let $\omega>0$ and

$$
\gamma=(1+i)\sqrt{\frac{\omega c}{2\lambda}},\qquad\text{so}\qquad\gamma^2=\frac{i\omega c}{\lambda}.
$$

A field $u(x,t)=\operatorname{Re}\bigl(X(x)e^{i\omega t}\bigr)$ is a solution if $\lambda X''=i\omega cX$; the complex amplitude of the heat flux in the direction of $x$ is $Q=-\lambda X'$.

1. For all $\theta_0,\theta_L\in\mathbb C$ there is exactly one such amplitude $X\in C^2([0,L],\mathbb C)$ with $X(0)=\theta_0$ and $X(L)=\theta_L$, namely

    $$
    X(x)=\frac{\theta_0\sinh(\gamma(L-x))+\theta_L\sinh(\gamma x)}{\sinh(\gamma L)},\qquad \sinh(\gamma L)\ne0 .
    $$

2. The amplitudes at the two sides satisfy

    $$
    \begin{pmatrix}X(0)\\Q(0)\end{pmatrix}=M\begin{pmatrix}X(L)\\Q(L)\end{pmatrix},\qquad
    M=\begin{pmatrix}\cosh(\gamma L)&\dfrac{\sinh(\gamma L)}{\lambda\gamma}\\ \lambda\gamma\sinh(\gamma L)&\cosh(\gamma L)\end{pmatrix},\qquad\det M=1 .
    $$

3. If a wall consists of layers with the matrices $M_1,\dots,M_n$ in the order of $x$, and the temperature and the flux are continuous between them, then the matrix of the wall is $M_1M_2\cdots M_n$. A surface or contact resistance $r\ge0$ without heat capacity has the matrix $\begin{pmatrix}1&r\\0&1\end{pmatrix}$. As $\omega\to0$, the matrix of a layer tends to the one of its resistance $r=L/\lambda$.

## Depends on

- [Complex hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md) and [cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), for the first-order system $(X,X')'=(X',\gamma^2X)$ on $\mathbb C^2$ as a real Banach space; it gives the uniqueness in item 1 and the formula behind item 2
- [Complex hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md), whose derivative at $0$ is $1$, for the limit $\omega\to0$

## Related results

- [Bounded complex amplitude for periodic heat conduction](../periodic-heat-conduction-on-a-half-line/bounded-complex-temperature-amplitude.md): the half-line in place of a wall
- [Thermal resistance of layers and films in series](../thermal-resistance-of-layers-and-films-in-series/README.md): the steady case

## Expansion

A source check compares the matrix and its sign conventions with the cited book. An expansion shows that every solution with the same periodic surface temperatures approaches the periodic one.

## Sources

- H. S. Carslaw and J. C. Jaeger, *Conduction of Heat in Solids*, 2nd ed., Oxford University Press, 1959, Chapter III (not read; unverified), for periodic temperatures in a slab, as background.

The statement in this form and its proof are derived here.
