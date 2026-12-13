# Units and the upper ramification groups under the reciprocity map

This node is still to be broken down. Let $K$ be a complete discretely valued field with quasi-finite residue field, $U_K^n$ ($n \ge 0$) its unit groups ($U_K^0 = \mathcal{O}_K^\times$ and $U_K^n = 1 + \mathfrak{m}_K^n$ for $n \ge 1$), and $L/K$ a finite abelian extension with group $G$ and reciprocity map $\omega \colon K^\times \to G$. Then for every integer $n \ge 0$ the image $\omega(U_K^n)$ is dense in the ramification group $G^n$ in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md); as $G$ is finite, $\omega(U_K^n) = G^n$. This is Fontaine–Ouyang's Lemma 1.86, which they prove by local class field theory.

## Remarks

See also on main: [The largest upper break of a finite abelian `p`-extension](../../../upper-break-upper-ramification-group.md).

## Depends on

- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^n$

## Proof depends on

- the steps listed under Expansion

## Expansion

A good expansion states and links:

1. local class field theory over a complete discretely valued field with quasi-finite residue field: the reciprocity map $\omega \colon K^\times \to \operatorname{Gal}(L/K)$ of a finite abelian extension, a surjective homomorphism with kernel the norm group of $L$; [Local class field theory: the local Artin map](../../../../../../p-adic-numbers/local-class-field-theory.md) states the reciprocity law over finite extensions of $\mathbb{Q}_p$ only;
2. the image of $U_K^n$ under $\omega$ is the upper ramification group $G^n$;
3. the upper breaks of a finite abelian extension are integers (the Hasse–Arf theorem), so that $G^v = G^{\lceil v \rceil}$ for real $v \ge -1$, which the use of this lemma at real $v$ in Fontaine–Ouyang's proof of Proposition 1.85 needs.

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Serre, *Local Fields* (Theorem 1, p. 228, as cited in Fontaine–Ouyang), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, Lemma 1.86 with its proof, p. 33 (an application of local class field theory, citing Serre, *Local Fields*, Theorem 1, p. 228).
