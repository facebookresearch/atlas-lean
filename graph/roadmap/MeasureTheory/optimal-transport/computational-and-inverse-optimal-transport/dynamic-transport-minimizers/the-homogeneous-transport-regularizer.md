# The homogeneous transport regularizer

On $X=(0,1)\times\overline\Omega$ for a bounded open domain $\Omega\subset\mathbb R^d$, $d\ge1$, consider finite measures $\rho$ and $\mathbb R^d$-valued measures $m$. For $a\ge0$ and $b>0$ define

$$
R_{a,b}(\rho,m)=a\|\rho\|_{\mathcal M(X)}+bB(\rho,m),\qquad
B(\rho,m)=\tfrac12\int_X |v|^2\,d\rho
$$

when $\partial_t\rho+\operatorname{div}m=0$ with no flux and no prescribed endpoints, $\rho\ge0$ and $m=v\rho$ for a measurable velocity. Otherwise $R_{a,b}=+\infty$. The kinetic energy $B$ alone requires the sign and density conditions but not the equation, and is infinite if either condition fails. The norm denotes total variation. The mass coefficient is $a$ and the kinetic coefficient is $b$.

## Depends on

- [Transport energy with a source](transport-energy-with-a-source.md): the homogeneous constraint uses zero source.

## Proof depends on

None.

## Sources

- K. Bredies, M. Carioni, S. Fanzon and F. Romero, [*On the extremal points of the ball of the Benamou–Brenier energy*](https://www.silviofanzon.com/assets/pdf/journal/2021-Bre-Car-Fan-Rom.pdf), Bull. London Math. Soc. 53 (2021), §2, (8)–(10), p. 1439, and Lemma 2, (11), p. 1440.
