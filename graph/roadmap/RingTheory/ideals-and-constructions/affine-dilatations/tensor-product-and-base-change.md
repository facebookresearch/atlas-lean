# Tensor product of modules and base change of rings

Let $R$ be a ring and let $M$, $N$ and $P$ be $R$-modules, where $M\times N$ denotes the Cartesian product. A mapping $f:M\times N\to P$ is $R$-bilinear if for every $x\in M$ the mapping $y\mapsto f(x,y)$ from $N$ to $P$ is $R$-linear and for every $y\in N$ the mapping $x\mapsto f(x,y)$ from $M$ to $P$ is $R$-linear. No further hypotheses are made; in particular $R$ may be the zero ring and $M$, $N$ or $P$ may be zero.

A tensor product of $R$-modules $M$ and $N$ is a pair $(T,g)$ with $T$ an $R$-module and $g:M\times N\to T$ $R$-bilinear such that for every $R$-module $P$ and every $R$-bilinear mapping $f:M\times N\to P$ there is exactly one $R$-linear mapping $\tilde f:T\to P$ with $f=\tilde f\circ g$. One writes $M\otimes_R N$ for such a module $T$.

Let $\varphi:R\to S$ be a ring map, let $M$ be an $S$-module and let $R\to R'$ be a ring map. The base change of $\varphi$ by $R\to R'$ is the ring map $R'\to S\otimes_R R'$. One writes $S'=S\otimes_R R'$. The base change of $M$ is the $S'$-module $M\otimes_R R'$. No further hypotheses are made; in particular $R$, $S$ or $R'$ may be the zero ring and $M$ may be zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00CW](https://stacks.math.columbia.edu/tag/00CW), [Tag 00CX](https://stacks.math.columbia.edu/tag/00CX), [Tag 05G4](https://stacks.math.columbia.edu/tag/05G4), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, bilinear maps, tensor product with its universal property, and base change.
