# An arithmetic upper bound for effectively open Euclidean lattices

For each integer $n\ge1$, let $L_n$ be the inclusion lattice of effectively open subsets of $\mathbb R^n$, and let $\pi_n:\mathbb N\to\mathcal U_n$ be its numbering by computably enumerable unions of rational balls. Here $\mathcal U_n$ is the universe of $L_n$. Let $\mathcal N=(\mathbb N;P_+,P_\times)$, where $\mathbb N=\{0,1,2,\ldots\}$ and the ternary relations $P_+(a,b,c)$ and $P_\times(a,b,c)$ mean $a+b=c$ and $ab=c$, respectively. For any structure $M$ here, write $\mathrm{FO}(M)$ for the set of natural-number codes of the first-order sentences true in $M$, using a fixed effective coding with a decidable set of sentence codes.

For every integer $n\ge1$, the relation on pairs of natural numbers

$$
R_n(e,f)\quad\Longleftrightarrow\quad\pi_n(e)\subseteq\pi_n(f)
$$

is arithmetical: it is definable in $\mathcal N$ by a first-order formula with two free variables and no parameters. Moreover,

$$
\mathrm{FO}(L_n)\le_m\mathrm{FO}(\mathcal N),
$$

where $A\le_m B$ means that there exists a total computable function $g:\mathbb N\to\mathbb N$ with $k\in A$ if and only if $g(k)\in B$ for every $k\in\mathbb N$.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

None.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>: Section 4.1, the Euclidean instance of arithmetic local compactness, Proposition 7, and its proof (Proof 4.2) for arithmetical inclusion of indexed opens.
