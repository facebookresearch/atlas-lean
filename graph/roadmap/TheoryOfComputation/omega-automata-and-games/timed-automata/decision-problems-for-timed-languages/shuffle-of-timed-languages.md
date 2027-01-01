# The shuffle of timed languages

Interleaving two timed words block by block, each letter keeping the delay attached to it.

**Definition.** The *shuffle* of two elements $x, y$ of a monoid $M$ is the set $x \bowtie y$ of all products $x_1 y_1 x_2 y_2 \cdots x_n y_n$ with $x = x_1 \cdots x_n$ and $y = y_1 \cdots y_n$ in $M$, and for subsets $R_1 \bowtie R_2 = \bigcup \{x \bowtie y : x \in R_1,\ y \in R_2\}$. Taking for $M$ the monoid $(\mathcal{R} \times \Sigma)^\star$ of [finite timed words](timed-automata-over-finite-timed-words.md) gives the shuffle of timed languages: each letter carries its own delay, so interleaving reorders the letters with their delays.

## Remarks

The source's claims beyond the statement above. Finkel contrasts untimed closure with timed nonclosure (§5): the untimed regular languages are closed under shuffle, the timed regular ones are not.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Section 5, where the shuffle is recalled for a monoid and taken over timed words.
