# Oracle search for an exists-forall witness over the reals

Let $\mathbb{H}$ be the [halting problem for constant-free Blum-Shub-Smale machines](blum-shub-smale-machines-their-halting-problems.md).
Write $\mathbb{R}^*$ for the set of all finite real vectors, including the empty vector.
Let $W \subseteq \mathbb{R}^*$ be decidable by a BSS machine without an oracle. Define

$$
A = \{\vec x \in \mathbb{R}^* : \exists y \in \mathbb{N}\ \forall z \in \mathbb{N}\ (\vec x,y,z) \in W\} ,
$$

where $y$ and $z$ are appended to $\vec x$ as two real coordinates. Then $A$ is semidecidable
relative to $\mathbb{H}$: a BSS machine with this oracle halts exactly on the inputs in $A$.
The decider for $W$ may use any finite list of real constants.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [The program and real constants of a BSS machine](../blum-shub-smale-machine-execution/machine.md)
- [The halting domain of a BSS machine](../blum-shub-smale-machine-execution/halting-domain.md)

## Expansion

Separate the constant-free search for a counterexample to a proposed witness from the
oracle machine's enumeration of witnesses. Include the decider's real constants and the
real number $1$ among the inputs to the search program.

## Sources

- T. Gärtner and M. Ziegler, "Real analytic machines and degrees", *Logical Methods in Computer Science* 7(3), paper 11, 2011, doi:10.2168/LMCS-7(3:11)2011, Fact 1.3 (not read; unverified), for Cucker's characterization of the arithmetical hierarchy over the reals.
- F. Cucker, "The arithmetical hierarchy over the reals", *Journal of Logic and Computation* 2 (1992), as cited by Gärtner and Ziegler (not read; unverified).

The implication is derived here.
