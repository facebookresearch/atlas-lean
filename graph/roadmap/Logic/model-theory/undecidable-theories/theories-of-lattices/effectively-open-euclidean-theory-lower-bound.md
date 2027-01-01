# An arithmetic lower bound for effectively open Euclidean lattices

For each integer $n\ge1$, let $L_n$ be the inclusion lattice of effectively open subsets of $\mathbb R^n$. Let $\mathcal N=(\mathbb N;P_+,P_\times)$, where $\mathbb N=\{0,1,2,\ldots\}$ and $P_+(a,b,c)$ and $P_\times(a,b,c)$ mean $a+b=c$ and $ab=c$, respectively. For any structure $M$ here, write $\mathrm{FO}(M)$ for the set of natural-number codes of the first-order sentences true in $M$, using a fixed effective coding with a decidable set of sentence codes.

For every integer $n\ge1$,

$$
\mathrm{FO}(\mathcal N)\le_m\mathrm{FO}(L_n),
$$

where $A\le_m B$ means that there exists a total computable function $g:\mathbb N\to\mathbb N$ with $k\in A$ if and only if $g(k)\in B$ for every $k\in\mathbb N$.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

- [Connected components of effectively open Euclidean sets are effectively open](components-of-effectively-open-euclidean-sets-are-effectively-open.md)
- [Uniform first-order definability of connectedness in effectively open Euclidean lattices](uniform-definability-of-connected-components.md)

## Expansion

Give the two dimension ranges separate interpretation theorems. For $n\ge2$, isolate the parameter-free interpretation on finite sets of computable points modulo equal cardinality. For $n=1$, isolate the interpretation of the inclusion lattice of computably enumerable subsets of $\mathbb N$, with a nonempty definable set of admissible parameter tuples. The real-line branch also needs a separate page for the arithmetic lower bound for that enumerable-set lattice.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>: Section 4.2, the lower bound in Theorem 9 and its two dimension cases; Section 1, the stated many-one degree of the theory of the lattice of computably enumerable sets.
