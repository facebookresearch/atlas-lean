# Reflected correction for the unit string

For the string of length and wave speed one driven by $\cos t$, write the cosine response as $X(x)\cos t$, where

$$
B=\frac{1-\cos 1}{\sin 1},\qquad X(x)=\cos x+B\sin x-1.
$$

The displacement to be supplied by the free wave at time zero is $f(x)=-X(x)$ on $[0,1]$. Use its odd extension $F:\mathbb R\to\mathbb R$ of period $2$: for every integer $k$,

$$
F(2k+s)=
\begin{cases}
-X(s),&0\le s\le 1,\\
X(-s),&-1<s<0.
\end{cases}
$$

With zero initial velocity the reflected correction is the function

$$
w(x,t)=\frac{F(x+t)+F(x-t)}{2},\qquad 0\le x\le 1,\quad t\ge 0.
$$

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](../fixed-end-string-problem.md): the free wave has data $f$ and zero velocity.
- [Odd periodic extension of fixed-end string data](../odd-periodic-extension-of-fixed-end-data.md): outside $[0,1]$ use reflection and repetition rather than evaluating $-X$ directly.
- [A real function of t and x as a one-component vector field](../../travelling-wave-solutions-of-the-wave-equation/scalar-wave-field.md): here the scalar displacement is written with position first.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=288), sixth edition, version 6.12, §5.3.1, Example 5.3.1, pp. 288–289 (coefficient, free data and the reflected term in (5.10)); [§4.4.1, p. 218](https://www.jirka.org/diffyqs/diffyqs.pdf#page=218) (odd extension on one period); [§4.8.3, p. 255](https://www.jirka.org/diffyqs/diffyqs.pdf#page=255) (zero initial velocity).
