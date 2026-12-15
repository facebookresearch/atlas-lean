# A predicate is computable iff it and its negation are recursively enumerable

Let $\alpha$ be a type with a primitive recursive encoding into $\mathbb{N}$. A predicate $p$ on $\alpha$ is computable if and only if both $p$ and its negation $a \mapsto \neg p(a)$ are recursively enumerable.

## Remarks

The source's claims beyond the statement above. Miller proves the implication from c.e. and co-c.e. to computable as: "Input $x$. Effectively list $A$ and $\overline{A}$ simultaneously until $x$ shows up." (proof of Proposition 7.5, p. 21), where $A \subseteq \mathbb{N}$ is the set of the proposition and $\overline{A}$ its complement: the case $\alpha = \mathbb{N}$, $p = (\cdot \in A)$.

The same equivalence for multi-stack machines is [Post's theorem for multi-stack machines](tm2-decidable-iff-tm2-recognizable-and-t.md).

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [ComputablePred.computable_iff_re_compl_re'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/RE.lean#L242 "ComputablePred.computable_iff_re_compl_re'").
- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 7, Definitions 7.1 and 7.4 and Proposition 7.5, (1) $\Leftrightarrow$ (2).
