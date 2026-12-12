# Skolem sets and universal Skolem sets

Let $\mathcal L$ be a class of integer linear recurrence sequences, presented by their integer recurrence coefficients and initial values. An infinite set $S\subseteq\mathbb N=\{0,1,\ldots\}$ is a **Skolem set for $\mathcal L$** if some algorithm decides, from a presentation of a sequence $(u_n)$ in $\mathcal L$, whether there is an $n\in S$ with $u_n=0$. Here $S$ is fixed, not an additional input to the algorithm. A **universal Skolem set** is a Skolem set for the class of all integer linear recurrence sequences.

By this definition, $\mathbb N$ is a universal Skolem set if and only if [the Skolem problem](the-skolem-problem.md) is decidable. A Skolem set for a proper subclass, such as the simple recurrences, is not thereby universal.

## Depends on

- [The Skolem problem](the-skolem-problem.md)

## Proof depends on

None. This page gives a definition.

## Expansion

Encode the coefficients and initial values as finite lists of integers, and state total correctness of the decision procedure on inputs in the given class. Separate the fixed set of allowed indices from the varying input sequence.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Definition 2 and the following paragraphs in Section 1.
