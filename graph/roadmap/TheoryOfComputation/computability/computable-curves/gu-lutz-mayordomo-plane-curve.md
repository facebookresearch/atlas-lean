# The Gu–Lutz–Mayordomo plane curve

Fix a standard enumeration $M_1,M_2,\ldots$ of deterministic Turing machines on positive integer inputs. Let $\tau(n)$ be the number of steps $M_n$ executes on input $n$, with $\tau(n)=\infty$ if it never halts. The horizontal acceleration of the curve uses the coefficient $2^{-(n+\tau(n))}$, with $2^{-\infty}=0$.

For $a<b$, write $c=(a+b)/2$ and put

$$
\varphi_{a,b}(t)=\frac{b-a}{4}\sin\!\left(\frac{2\pi(t-a)}{b-a}\right),\qquad
\xi_{a,b}(t)=
\begin{cases}
-\varphi_{a,c}(t)&a\le t\le c,\\
\varphi_{c,b}(t)&c\le t\le b.
\end{cases}
$$

For each positive integer $n$, set $d_i=(a+5b)/6+i(b-a)/(6n)$ for $0\le i\le n$. Define $\psi_{a,b,n}$ to equal $\varphi_{a,d_0}$ on $[a,d_0]$ and $\xi_{d_{i-1},d_i}$ on each $[d_{i-1},d_i]$ for $1\le i\le n$.

Let $t_n=1-e^{-n}$ for $n\ge0$. For $n\ge1$, put $t_n^-=(t_{n-1}+4t_n)/5$ and $t_n^+=(6t_n-t_{n-1})/5$. On $[0,1]$ the acceleration is $\mathbf a=(a_x,a_y)$, where

$$
a_x(t)=
\begin{cases}
-2^{-(n+\tau(n))}\xi_{t_n^-,t_n^+}(t)&t_n^-\le t<t_n^+\text{ for some }n\ge1,\\
0&\text{otherwise},
\end{cases}
$$

and $a_y(t)=\psi_{t_{n-1},t_n,n}(t)$ for $t_{n-1}\le t<t_n$, with $a_y(1)=0$. The velocity, position and curve are

$$
\mathbf v(t)=\int_0^t\mathbf a(u)\,du,\qquad
\mathbf s(t)=\int_0^t\mathbf v(u)\,du,\qquad
\Gamma=\mathbf s([0,1]).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [Construction 3.1](https://arxiv.org/abs/0802.4312v2).
