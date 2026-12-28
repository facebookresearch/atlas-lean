# Semidecidability relative to the real halting problem as an exists-forall condition

The sets that a Blum-Shub-Smale machine with the real halting problem as oracle can semidecide are exactly the sets defined by one existential and one universal quantifier over natural numbers in front of a decidable condition.

Let $\mathbb{H}$ be the BSS halting problem of [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md). For $A \subseteq \mathbb{R}^*$ the following are equivalent:

1. $A$ is semidecidable by a BSS machine with oracle $\mathbb{H}$;
2. there is a BSS-decidable set $W \subseteq \mathbb{R}^*$ such that, for every $\vec x \in \mathbb{R}^*$,

$$
\vec x \in A \iff \exists y \in \mathbb{N}\ \forall z \in \mathbb{N}\ (\vec x, y, z) \in W,
$$

where $(\vec x, y, z)$ is the vector $\vec x$ followed by the two coordinates $y$ and $z$.

In particular $\mathbb{H}^{\mathbb{H}}$, which is semidecidable relative to $\mathbb{H}$, has this form.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

None.

## Expansion

A good expansion links:

- a page for a universal BSS machine, which simulates a constant-free machine on an input for a given number of steps;
- a page for coding a halting run of an oracle machine by a natural number, with a decidable check of the code;
- a page for each direction of the equivalence.

It also compares the statement with Fact 1.3 of the first source.

## Sources

- T. Gärtner and M. Ziegler, "Real analytic machines and degrees", *Logical Methods in Computer Science* 7(3), paper 11, 2011, doi:10.2168/LMCS-7(3:11)2011, Fact 1.3, for Cucker's characterization of the arithmetical hierarchy over the reals (not read; unverified)
- F. Cucker, "The arithmetical hierarchy over the reals", *Journal of Logic and Computation* 2 (1992), as cited by Gärtner and Ziegler (not read; unverified)

The equivalence is derived here.
