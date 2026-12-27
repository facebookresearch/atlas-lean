# Effectively open Euclidean lattices have the many-one degree of true arithmetic

For each integer $n\ge1$, let $L_n$ be the first-order structure whose elements are the effectively open subsets of $\mathbb R^n$ and whose sole nonlogical symbol is inclusion. Let $\mathcal N=(\mathbb N;P_+,P_\times)$, where $\mathbb N=\{0,1,2,\ldots\}$ and $P_+(a,b,c)$ and $P_\times(a,b,c)$ mean $a+b=c$ and $ab=c$, respectively. For any structure $M$ here, write $\mathrm{FO}(M)$ for the set of natural-number codes of the first-order sentences true in $M$, using a fixed effective coding with a decidable set of sentence codes. Thus $\mathrm{FO}(\mathcal N)$ is true first-order arithmetic in the relational language of addition and multiplication.

For every integer $n\ge1$,

$$
\mathrm{FO}(L_n)\equiv_m\mathrm{FO}(\mathcal N).
$$

Here $A\equiv_m B$ means $A\le_m B$ and $B\le_m A$, where $A\le_m B$ means there is a total computable function $g:\mathbb N\to\mathbb N$ such that $k\in A$ if and only if $g(k)\in B$ for every $k\in\mathbb N$.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

- [An arithmetic upper bound for effectively open Euclidean lattices](effectively-open-euclidean-theory-upper-bound.md)
- [An arithmetic lower bound for effectively open Euclidean lattices](effectively-open-euclidean-theory-lower-bound.md)

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>: Section 4.2, Theorem 9.
