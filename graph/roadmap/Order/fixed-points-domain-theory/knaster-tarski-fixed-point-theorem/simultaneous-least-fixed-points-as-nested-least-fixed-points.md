# Simultaneous least fixed points as nested least fixed points

Let $L$ and $M$ be complete lattices, and let $f\colon L\times M\to L$ and $g\colon L\times M\to M$ be monotone for the componentwise order on $L\times M$. For $x\in L$ let $h(x)$ be the [least fixed point](lfp.md) of $y\mapsto g(x,y)$. Then $x\mapsto f(x,h(x))$ is monotone, and with its least fixed point $a$ the least fixed point of the monotone map

$$
L\times M\to L\times M,\qquad(x,y)\mapsto(f(x,y),g(x,y))
$$

is $(a,h(a))$.

So the first component of a simultaneous least fixed point of any finite number of monotone maps is obtained by eliminating the other components one after another.

## Depends on

- [Least fixed point of a monotone map](lfp.md)

## Proof depends on

- [The least fixed point is the least pre-fixed point](is-least-lfp-le.md)
- [The least fixed point of a monotone map on a complete lattice](is-least-lfp.md)

## Expansion

First find the place of this principle, which is known under the name of Bekić, in H. Bekić, *Definable operations in general algebras, and the theory of automata and flowcharts*, in *Programming Languages and Their Definition*, Lecture Notes in Computer Science 177, Springer, 1984 (not read; unverified). A good expansion states the case of $n$ maps, with the order in which the components are eliminated.

## Sources

- The principle is known; the Expansion names a work to compare with. The proof given with this page is derived here.
