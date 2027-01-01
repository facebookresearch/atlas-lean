# The definable power set of a well-orderable set is well-orderable

ZF proves, without the axiom of choice, that if a set $X$ can be well-ordered, then so can
$\mathrm{Def}(X)$, the set of subsets of $X$ definable over $(X,\in)$ with parameters from $X$.
Moreover, a single formula of set theory defines a functional relation that assigns to each
pair $(X,\le_X)$, where $\le_X$ well-orders $X$, the following well-order on $\mathrm{Def}(X)$.

A triple $(n,f,a)$ consists of a natural number $n$, a formula code $f$ with free variables
among $x_0,\ldots,x_n$, and a tuple $a=(a_1,\ldots,a_n)\in X^n$. It defines the subset

$$
\{x\in X : X\models f(x,a_1,\ldots,a_n)\}.
$$

Compare triples first by $n$, then by a fixed definable well-order of the countable set of
formula codes, then lexicographically by $\le_X$ on the tuple. For each $Y\in\mathrm{Def}(X)$,
let $t_Y$ be the least triple defining $Y$. For $Y,Z\in\mathrm{Def}(X)$, one has
$Y\le_{\mathrm{Def}(X)} Z$ exactly when $t_Y$ precedes or equals $t_Z$. The case $n=0$ allows
definitions without parameters, including the definition of the empty subset when $X=\emptyset$.

## Depends on

- [Codes of formulas and internal satisfaction](../transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md)
- [Definable power set](definable-power-set.md)

## Proof depends on

- [A fixed well-order on formula codes in ZF](well-order-on-formula-codes.md)
- [Lexicographic well-orders on finite powers in ZF](lexicographic-well-orders-on-finite-powers.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.13 and its proof
  (not read; unverified), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
