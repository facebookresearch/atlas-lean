# A finitely generated group that is not finitely presented

The group

$$
\bigl\langle s,t\ \bigm|\ [s,\,t^nst^{-n}]\ \ (n\in\mathbb{Z}_{>0})\bigr\rangle
$$

is finitely generated, by $s$ and $t$, but it is not finitely presented: it admits no presentation with finitely many generators and finitely many relators. It is a lamplighter-type group, the restricted wreath product $\mathbb{Z}\wr\mathbb{Z}$.

**Proof sketch of the identification.** Write the restricted wreath product as $(\bigoplus_{i\in\mathbb{Z}}\mathbb{Z})\rtimes\mathbb{Z}$, with the positive generator shifting the standard basis by $e_i\mapsto e_{i+1}$. Sending $s$ to $(e_0,0)$ and $t$ to $(0,1)$ respects the displayed relators and defines a homomorphism to this semidirect product. The relators and their conjugates imply that all $t^ist^{-i}$ commute, so $e_i\mapsto t^ist^{-i}$ together with $1\mapsto t$ defines a homomorphism back. Both composites fix the generators, hence the homomorphisms are inverse.

## Depends on

- [Group given by generators and relations](presented-group.md)
- [Finitely presented group](../finitely-presented-group.md)
- [Finitely generated group](finitely-generated-group.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)

## Proof depends on

- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for multiplication in the wreath product with the shift action
- [Conjugating a commutator](../../../commutators-and-engel-conditions/basic-commutators/identities-and-central-series/conjugating-a-commutator.md), for the conjugates of the defining relators
- [Homomorphisms out of a presented group (von Dyck's theorem)](universal-property-of-presented-groups.md), for the map to the wreath product
- [Finite normal generation of kernels over finitely presented groups](finite-normal-generation-of-kernels.md), for the kernel of the map from the free group on $s,t$ under the assumption of finite presentability
- [Successive truncations of the shift commutator presentation](successive-truncations-of-the-shift-commutator-presentation.md), for the failure of the next relator

## Expansion

Separate the identification of the group with $\mathbb{Z}\wr\mathbb{Z}$.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Example 1.2.27, pp. 28–29, for the displayed presentation and failure of finite presentability (left as an exercise), and Example 1.3.5, pp. 32–33, for the wreath-product construction and its restricted variant.
- M. Kassabov and T. R. Riley, "The Dehn function of Baumslag's metabelian group", arXiv:1008.1966v2 (2011), <https://arxiv.org/abs/1008.1966>, Section 1: $\mathbb{Z}\wr\mathbb{Z}=(\bigoplus_{i\in\mathbb{Z}}\mathbb{Z})\rtimes\mathbb{Z}=\langle a,t\mid[a,a^{t^k}]=1\ (k\in\mathbb{Z})\rangle$, with $x^y=y^{-1}xy$. With $a=s$, its relators for $k<0$ are the displayed ones, and those for $k>0$ follow from them by conjugation by $t^k$.
