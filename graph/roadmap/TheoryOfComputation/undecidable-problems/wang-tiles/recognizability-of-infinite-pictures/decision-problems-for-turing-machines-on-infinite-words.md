# Decision problems about the ω-languages of Turing machines are highly undecidable

For nondeterministic Turing machines accepting infinite words, nonemptiness and infiniteness of the accepted $\omega$-language are $\Sigma^1_1$-complete, while universality, inclusion and equivalence are $\Pi^1_2$-complete.

Let $\Sigma=\{a,b\}$, and let $(M_z)_{z\in\mathbb N}$ be the numbering of [Turing machines accepting infinite words](turing-machines-on-infinite-words.md) over $\Sigma$, each with the acceptance condition requiring every state of the run to be accepting, and $L(M_z)\subseteq\Sigma^\omega$ the $\omega$-language of $M_z$. Then:

1. $\{z\in\mathbb N:L(M_z)\ne\emptyset\}$ and $\{z\in\mathbb N:L(M_z)\text{ is infinite}\}$ are $\Sigma^1_1$-complete;
2. $\{z\in\mathbb N:L(M_z)=\Sigma^\omega\}$ is $\Pi^1_2$-complete;
3. $\{(y,z)\in\mathbb N^2:L(M_y)\subseteq L(M_z)\}$ and $\{(y,z)\in\mathbb N^2:L(M_y)=L(M_z)\}$ are $\Pi^1_2$-complete.

## Depends on

- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)
- [$\Sigma^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-complete.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for computability

## Proof depends on

- [Upper bounds for decision problems about Turing machines on infinite words](upper-bounds-for-turing-machines-on-infinite-words.md), for the membership of each problem in its class
- [Turing machines on infinite words that guess a function](turing-machines-guessing-a-function.md), for the hardness of each problem
- [Kleene's normal form for lightface $\Pi^1_1$ sets](../../../computability/kleene-hyperarithmetical-sets/kleene-pi-one-one-normal-form.md), for the complements of $\Sigma^1_1$ sets
- [Normal form of $\Pi^1_2$ sets by initial segments](../../../degrees-and-hierarchies/analytical-hierarchy/pi-one-two-normal-form-by-initial-segments.md)

## Expansion

The membership and the hardness of each problem have pages, listed above. It remains to compare the statement with Castro and Cucker's paper and to give the places there.

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: Section 5, the paragraph after Lemma 5.5 and the proofs of Theorems 5.9 and 5.10, where these results are recalled from Castro and Cucker.
- J. Castro and F. Cucker, "Nondeterministic ω-Computations and the Analytical Hierarchy", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 35 (1989) 333–342 (not read; unverified).
