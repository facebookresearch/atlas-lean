# p-th powers of the upper ramification groups of a finite abelian p-extension

Sen's comparison of $p$-th powers with the upper numbering, the class-field-theoretic input of Sen's filtration theorem. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ its normalized valuation, and $L/K$ a totally ramified finite Galois extension whose group $G$ is an abelian $p$-group; put $e_G = v_K(p)$, and let $G^v$ be the ramification groups in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md). For a subgroup $H$ of $G$ write $H^p = \{s^p : s \in H\}$. Then

$$\begin{cases} (G^v)^p \subseteq G^{pv}, & \text{if } v \le \dfrac{e_G}{p-1}, \\ (G^v)^p = G^{v + e_G}, & \text{if } v > \dfrac{e_G}{p-1}. \end{cases} \qquad (1.59)$$

The proof reduces, by [Ramification groups after completed unramified base change](ramification-groups-after-completed-unramified-base-change.md) and [Reduction of a totally ramified extension to a quasi-finite residue field](reduction-to-a-quasi-finite-residue-field.md), to the case of a quasi-finite residue field. For $v\ge 0$ set $U_v=U_K^{\lceil v\rceil}$. The integer unit-image formula ([Units and the upper ramification groups under the reciprocity map](unit-filtration-under-local-reciprocity.md)) is a separate input from the norm-quotient isomorphism. The power estimates use [`p`-th powers of principal units](../../../../../../../../RingTheory/valuation-rings/henselian-rings-and-hensel-s-lemma/pow-principal-units-properties.md).

## Depends on

- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^v$

## Proof depends on

- [Ramification groups after completed unramified base change](ramification-groups-after-completed-unramified-base-change.md), to reduce to an algebraically closed residue field
- [Reduction of a totally ramified extension to a quasi-finite residue field](reduction-to-a-quasi-finite-residue-field.md), to reduce further to a quasi-finite residue field
- [Units and the upper ramification groups under the reciprocity map](unit-filtration-under-local-reciprocity.md), for $\omega(U_K^n)=G^n$ at integer levels $n\ge 0$, with $\omega$ the reciprocity map
- [Hasse–Arf integrality of upper ramification breaks](../../../../../../../../RingTheory/ramification/hasse-arf-integrality-of-upper-breaks.md), for $G^v=G^{\lceil v\rceil}$ when $v\ge 0$: the upper filtration is left-continuous and there is no break strictly between consecutive integers
- [`p`-th powers of principal units](../../../../../../../../RingTheory/valuation-rings/henselian-rings-and-hensel-s-lemma/pow-principal-units-properties.md), for $U_v^p \subseteq U_{pv}$ when $v \le e_G/(p-1)$ and $U_v^p = U_{v + e_G}$ when $v > e_G/(p-1)$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the upper numbering of the extensions to which the proof reduces
- [The upper numbering is compatible with quotients](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-and-quotients.md), for the passage to quotients in those reductions

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, p. 32 (setting: $K$ a $p$-adic field, $L/K$ totally ramified Galois with group $G$, $e = e_G = v_K(p)$; Fontaine–Ouyang attribute this approach to S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50, in their §1.4.1, p. 32); Lemma 1.84 with its proof, Proposition 1.85 ((1.59)) with its proof, and Lemma 1.86, p. 33. The printed $(G)^n$ in that lemma denotes powers by the convention on p. 32; the upper-numbering input is recorded separately above.
