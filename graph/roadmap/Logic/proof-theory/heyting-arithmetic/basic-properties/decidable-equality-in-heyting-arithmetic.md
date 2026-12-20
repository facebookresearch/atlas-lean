# Decidability of equality in Heyting arithmetic

[Heyting arithmetic](../heyting-arithmetic.md) proves that equality is decidable:

$$\mathrm{HA} \vdash \forall x\, \forall y\, (x = y \vee \neg (x = y)),$$

where $\neg \chi$ abbreviates $\chi \to \bot$.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Theorem 11.4.1(1), p. 174, whose proof is left as Exercise 11.8.6 (pp. 175 and 188); Convention 2.2.1, p. 25, for $\neg$ as an abbreviation.
- J. Avigad and S. Feferman, "Gödel's functional (“Dialectica”) interpretation", in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 337–405, <https://doi.org/10.1016/S0049-237X(98)80020-7>: Section 2.1, proof 2.1.3 of Corollary 2.1.2, which says that HA proves $x = y \vee \neg(x = y)$ by double induction, on $x$ and on $y$ (read in the authors' draft of 20 July 1999, p. 6).
- J. Moschovakis, *Intuitionistic logic*, Stanford Encyclopedia of Philosophy, substantive revision 16 December 2022, Section 3 (intuitionistic arithmetic HA), <https://plato.stanford.edu/entries/logic-intuitionistic/>: that $\forall x \forall y (x = y \vee \neg (x = y))$ is proved in HA directly by mathematical induction.
