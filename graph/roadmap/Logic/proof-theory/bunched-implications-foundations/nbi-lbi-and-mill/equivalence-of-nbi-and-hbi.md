# Equivalence of NBI and HBI

The natural deduction system NBI and the Hilbert-type system HBI derive the same entailments between single BI propositions.

For all [BI propositions](../formulas-and-bunches-of-bi.md) $\varphi$ and $\psi$,

$$
\varphi \vdash \psi \ \text{ is provable in HBI} \iff \varphi \vdash \psi \ \text{ is provable in NBI},
$$

where provability on the left is in the [Hilbert-type system HBI](hilbert-system-hbi.md) and provability on the right is in the [natural deduction system NBI](../natural-deduction-for-bi.md) with the single proposition $\varphi$ as antecedent bunch.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)
- [The Hilbert-type system HBI](hilbert-system-hbi.md)

## Proof depends on

- [Cut is admissible in NBI](../cut-is-admissible-in-nbi.md)

## Sources

- D. J. Pym, P. W. O'Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", *Theoretical Computer Science* 315(1) (2004), 257-305, <https://doi.org/10.1016/j.tcs.2003.11.020>; author copy read (dated 29 November 2002, 39 pp.), <https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf>: Section 3.1, Lemma 1 (equivalence of NBI and HBI), p. 7.
- B. Biering, *On the Logic of Bunched Implications - and its relation to separation logic*, Master's Thesis (Cand.Scient. in mathematics), University of Copenhagen, June 2004, <https://ncatlab.org/nlab/files/Biering-BunchedLogic.pdf>: Section 6.1, Table 6.1, p. 87.
