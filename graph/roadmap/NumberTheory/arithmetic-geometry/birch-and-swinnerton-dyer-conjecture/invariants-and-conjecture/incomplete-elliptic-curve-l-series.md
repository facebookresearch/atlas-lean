# Incomplete $L$-series of an elliptic curve in short Weierstrass form

**Definition (Wiles, introduction, PDF pp. 1–2).** Fix an elliptic curve $E$ over $\mathbb{Q}$ with an integral short Weierstrass equation $y^2=x^3+ax+b$, where $a,b\in\mathbb{Z}$. Let $\Delta$ be the discriminant of the cubic $x^3+ax+b$, and let $S$ be the set of primes dividing $2\Delta$. For each prime $p\notin S$, let $N_p$ count the affine pairs $(x,y)\in\mathbb{F}_p^2$ satisfying the equation modulo $p$, and put $a_p=p-N_p$. The incomplete $L$-series for this model is the Euler product

$$
L_S(E,s)=\prod_{p\notin S}\bigl(1-a_p p^{-s}+p^{1-2s}\bigr)^{-1},\qquad \operatorname{Re}(s)>\frac32.
$$

Here $s$ is a complex variable. The product omits every factor at a prime in $S$.

## Depends on

## Sources

- Andrew Wiles, [*The Birch and Swinnerton-Dyer Conjecture*](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf), in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, PDF pp. 1–2, introduction, point-count definition and displayed incomplete Euler product.
