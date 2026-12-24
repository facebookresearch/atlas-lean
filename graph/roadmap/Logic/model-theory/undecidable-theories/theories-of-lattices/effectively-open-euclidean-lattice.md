# The lattice of effectively open Euclidean sets

Write $\mathbb N=\{0,1,2,\ldots\}$, and let $(W_e)_{e\in\mathbb N}$ be a standard effective enumeration of the computably enumerable subsets of $\mathbb N$. For each integer $n\ge1$, fix a computable bijection from $\mathbb N$ to $\mathbb Q^n\times\mathbb Q$, using the usual effective coding of rationals. If $i$ codes the pair $(c,r)$, let $\beta_n(i)=\{x\in\mathbb R^n:\lVert x-c\rVert_2<r\}$, where $\lVert\cdot\rVert_2$ is the Euclidean norm. In particular, $\beta_n(i)=\varnothing$ if $r\le0$.

For $e\in\mathbb N$, set

$$
\pi_n(e)=\bigcup_{i\in W_e}\beta_n(i).
$$

A subset of $\mathbb R^n$ is effectively open if it equals $\pi_n(e)$ for some $e\in\mathbb N$. Write $\mathcal U_n$ for the set of all such subsets and $L_n=(\mathcal U_n;\subseteq)$ for their lattice in the first-order signature with inclusion as its sole nonlogical symbol. The elements of $L_n$ are sets, not indices. In this order, meet is intersection, join is union, the bottom element is $\varnothing$, and the top element is $\mathbb R^n$.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)

## Proof depends on

None.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>: Section 2, the induced numbering of effectively open sets and the rational-ball basis for Euclidean space.
