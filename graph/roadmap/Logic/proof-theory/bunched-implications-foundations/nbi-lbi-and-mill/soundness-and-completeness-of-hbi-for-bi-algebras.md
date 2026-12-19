# Soundness and completeness of HBI for BI-algebras

The Hilbert-type system HBI is sound and complete for BI-algebras: for all BI propositions $\varphi$ and $\psi$, the entailment $\varphi \vdash \psi$ is provable in HBI if and only if $[\![\varphi]\!]_A \le [\![\psi]\!]_A$ for every BI-algebra $A$ and every interpretation in $A$.

For all [BI propositions](../formulas-and-bunches-of-bi.md) $\varphi$ and $\psi$,

$$
\varphi \vdash \psi \ \text{ is provable in HBI} \iff [\![\varphi]\!]_A \le [\![\psi]\!]_A \text{ for every BI-algebra } A \text{ and every interpretation in } A,
$$

where provability on the left is in the [Hilbert-type system HBI](hilbert-system-hbi.md), and the interpretations on the right are those of [BI-algebras](../bi-algebras.md), assigning an element of $A$ to each propositional letter and extending homomorphically to all propositions.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [The Hilbert-type system HBI](hilbert-system-hbi.md)
- [BI-algebras](../bi-algebras.md)

## Proof depends on

None.

## Sources

- D. J. Pym, P. W. O'Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", *Theoretical Computer Science* 315(1) (2004), 257-305, <https://doi.org/10.1016/j.tcs.2003.11.020>; author copy read (dated 29 November 2002, 39 pp.), <https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf>: Section 3.1, Theorem 2 (soundness), Lemma 3 (model existence) and Theorem 4 (completeness), pp. 7-8.
- B. Biering, *On the Logic of Bunched Implications - and its relation to separation logic*, Master's Thesis (Cand.Scient. in mathematics), University of Copenhagen, June 2004, <https://ncatlab.org/nlab/files/Biering-BunchedLogic.pdf>: Section 6.1, Definition 6.1.1, Theorem 6.1.2 (Soundness) and Theorem 6.1.3 (Completeness), pp. 86-88.
