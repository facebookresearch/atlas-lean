# A set is computable iff it and its complement are computably enumerable

A set $A \subseteq \mathbb{N}$ is computable, that is, its characteristic function is computable, if and only if both $A$ and its complement $\mathbb{N} \setminus A$ are computably enumerable; equivalently, if and only if $A$ is in $\Delta^0_1 = \Sigma^0_1 \cap \Pi^0_1$.

## Remarks

The source's claims beyond the statement above. Miller proves the implication from c.e. and co-c.e. to computable as: "Input $x$. Effectively list $A$ and $\overline{A}$ simultaneously until $x$ shows up." (proof of Proposition 7.5). The same equivalence for multi-stack machines is [Post's theorem for multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md).

## Depends on

- [The class Δₙ of the arithmetical hierarchy](is-delta.md)

## Proof depends on

- [Σ₁ is the class of recursively enumerable predicates](sigma-one-eq-re.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 7, Definitions 7.1 and 7.4 and Proposition 7.5, (1) $\Leftrightarrow$ (2) $\Leftrightarrow$ (3).
