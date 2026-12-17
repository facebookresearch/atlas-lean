# Prefix Post correspondence is undecidable

An input is a list of $n\ge 1$ pairs $(u_i,v_i)$ of nonempty finite words over a finite alphabet, indexed by $1\le i\le n$. It is a positive instance if there exist two nonempty index words $i_1\cdots i_m$ and $j_1\cdots j_\ell$ over $\{1,\ldots,n\}$ such that one is an initial segment of the other (equality is allowed) and

$$
u_{i_1}\cdots u_{i_m}=v_{j_1}\cdots v_{j_\ell}.
$$

No algorithm halts on every such input and correctly decides whether it is a positive instance.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", Mathematical Foundations of Computer Science 2014 (MFCS 2014), LNCS 8634, Springer, 2014, doi:10.1007/978-3-662-44522-8_30; arXiv:1401.0705v2, Section 2.2, Lemma 2.3.
