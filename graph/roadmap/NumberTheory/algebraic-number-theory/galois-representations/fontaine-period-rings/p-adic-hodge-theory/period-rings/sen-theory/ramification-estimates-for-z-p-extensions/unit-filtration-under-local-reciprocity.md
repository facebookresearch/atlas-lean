# Units and the upper ramification groups under the reciprocity map

This node is still to be broken down. Let $K$ be a complete discretely valued field with quasi-finite residue field, $U_K^n$ ($n \ge 0$) its unit groups ($U_K^0 = \mathcal{O}_K^\times$ and $U_K^n = 1 + \mathfrak{m}_K^n$ for $n \ge 1$), and $L/K$ a finite abelian extension with group $G$ and reciprocity map $\omega \colon K^\times \to G$. Then for every integer $n \ge 0$ the image $\omega(U_K^n)$ is dense in the ramification group $G^n$ in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md); as $G$ is finite, $\omega(U_K^n) = G^n$. The upper-numbering formula here is the input needed in the power comparison.

See also: [The largest upper break of a finite abelian `p`-extension](../../../upper-break-upper-ramification-group.md).

## Depends on

- [Local reciprocity over a quasi-finite residue field](../../../../../../../p-adic-numbers/class-field-theory-of-local-fields/local-reciprocity-over-a-quasi-finite-residue-field.md), for the map $\omega$ with a residue field generator fixed
- [Principal units of a local ring](../../../../../../../../RingTheory/local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md), for the groups $U_K^n$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^n$

## Proof depends on

- [The upper numbering is compatible with quotients](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-and-quotients.md), for compatibility of the upper filtration with restriction
- The comparison between higher unit images and ramification at integer levels over a quasi-finite residue field, beyond the abstract norm quotient.

## Expansion

- Identify the image of the full unit group with inertia. For positive integer levels, compare the norm filtration and the upper numbering for totally ramified abelian extensions and justify the passage back to the general finite abelian extension.
- Supply the argument for a quasi-finite residue field even when it is infinite. The norm quotient alone does not identify the filtered subgroups.

## Remarks

The source's claims beyond the statement above. For **finite** residue field, Kindler and Rülling, Example 3.65, p. 31, give the image formula for every real $v\ge 0$, with $U_K^v=U_K^{\lceil v\rceil}$.

## Sources

- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=43), book draft (PDF of 2022-05-26), §1.4.1, pp. 32–33. Lemma 1.86 prints $(G)^n$, defined on p. 32 as the subgroup of $n$-th powers, not the upper ramification group $G^n$. The use in Proposition 1.85 suggests a notation slip. The draft refers to Serre rather than proving the upper-numbering formula.
- J.-P. Serre, [*Local Fields*](https://doi.org/10.1007/978-1-4757-5673-9), Graduate Texts in Mathematics 67, Springer, Theorem 1, p. 228 (not read; unverified), as cited by Fontaine and Ouyang.
- L. Kindler and K. Rülling, [*Introductory course on $\ell$-adic sheaves and their ramification theory on curves*](https://arxiv.org/pdf/1409.6899v3#page=31), 2014 Clay Mathematics Institute Summer School lecture notes, version of 12 December 2016, §3.9, Example 3.65, p. 31, for the special case of a finite residue field only.
