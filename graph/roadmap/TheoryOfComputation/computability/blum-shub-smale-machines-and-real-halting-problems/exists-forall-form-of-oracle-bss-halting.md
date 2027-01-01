# An exists-forall form for halting with the real halting oracle

Let $\mathbb{H}$ be the [halting problem for constant-free Blum-Shub-Smale machines](blum-shub-smale-machines-their-halting-problems.md).
Write $\mathbb{R}^*$ for the set of all finite real vectors, including the empty vector.
Suppose that a BSS machine with oracle $\mathbb{H}$ halts exactly on the inputs in
$A \subseteq \mathbb{R}^*$. Then there is a set $W \subseteq \mathbb{R}^*$ decidable by a
BSS machine without an oracle such that, for every $\vec x \in \mathbb{R}^*$,

$$
\vec x \in A \iff \exists y \in \mathbb{N}\ \forall z \in \mathbb{N}\ (\vec x,y,z) \in W .
$$

Here $y$ and $z$ are appended to $\vec x$ as two real coordinates. In particular, the iterated
halting problem $\mathbb{H}^{\mathbb{H}}$ for constant-free oracle machines with oracle $\mathbb{H}$
is semidecidable relative to $\mathbb{H}$ and has this form.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [Execution of a BSS machine for a bounded number of steps](../blum-shub-smale-machine-execution/run-from.md)
- [The halting domain of a BSS machine](../blum-shub-smale-machine-execution/halting-domain.md)

## Expansion

Separate bounded universal simulation of constant-free programs from the check of a finite
record of oracle answers. The record uses natural numbers, while the simulation recovers the
real query vectors from the input. Compare the quantifier convention with the characterization
cited below.

## Related topics

- [The converse: oracle search for an exists-forall witness](oracle-bss-search-for-an-exists-forall-witness.md)

## Sources

- T. Gärtner and M. Ziegler, "Real analytic machines and degrees", *Logical Methods in Computer Science* 7(3), paper 11, 2011, doi:10.2168/LMCS-7(3:11)2011, Fact 1.3 (not read; unverified), for Cucker's characterization of the arithmetical hierarchy over the reals.
- F. Cucker, "The arithmetical hierarchy over the reals", *Journal of Logic and Computation* 2 (1992), as cited by Gärtner and Ziegler (not read; unverified).

The implication and its application to $\mathbb{H}^{\mathbb{H}}$ are derived here.
