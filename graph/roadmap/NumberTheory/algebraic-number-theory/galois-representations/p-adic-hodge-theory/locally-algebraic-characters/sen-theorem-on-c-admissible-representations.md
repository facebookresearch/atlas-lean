# Sen's theorem on C-admissible representations

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete
discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$ (for instance a
finite extension of $\mathbb{Q}_p$), $\bar K$ an algebraic closure with completion $C$, $K^{\mathrm{ur}}$ the
maximal unramified extension of $K$ in $\bar K$ and $I_K = \operatorname{Gal}(\bar K/K^{\mathrm{ur}})$ the inertia
subgroup of $G_K$. A $p$-adic representation $\rho \colon G_K \to \operatorname{Aut}_{\mathbb{Q}_p}(V)$ is
**$C$-admissible** if it is [$B$-admissible](../admissible-representations.md) for $B = C$, that is, if
$C \otimes_{\mathbb{Q}_p} V \cong C^{\dim V}$ as a $C$-semilinear representation of $G_K$. Then $V$ is
$C$-admissible if and only if $\rho(I_K)$ is finite, that is, $\ker \rho \cap I_K$ is open in $I_K$.

A [Hodge–Tate representation](../hodge-tate-representations.md) is $C$-admissible exactly when its Hodge–Tate
numbers $h_i$ vanish for $i \ne 0$, since $C \otimes_{\mathbb{Q}_p} V \cong \bigoplus_i C(i)^{h_i}$. In dimension
$1$, for $V = \mathbb{Q}_p(\eta)$, the statement is Tate's, the case of the
[Tate–Sen theorem](../tate-sen-theorem.md) on $C(\eta)^{G_K}$.

## Depends on

- [Admissible representations for a regular ring of periods](../admissible-representations.md), for $C$-admissibility
- [Hodge–Tate representations](../hodge-tate-representations.md), for the Hodge–Tate numbers $h_i$ and the decomposition $C \otimes_{\mathbb{Q}_p} V \cong \bigoplus_i C(i)^{h_i}$

## Proof depends on

- [Sen's operator of a C-representation](../period-rings/sen-theory/sen-operator.md), for the Sen operator $\Theta$ of $C \otimes_{\mathbb{Q}_p} V$
- [Kernel of Sen's operator and C-admissibility](../period-rings/sen-theory/kernel-of-the-sen-operator.md), for Fontaine–Ouyang's Theorem 4.40 and Corollary 4.41: $V$ is $C$-admissible exactly when the Sen operator of $C \otimes_{\mathbb{Q}_p} V$ is $0$
- [Sen's operator vanishes exactly when inertia acts through a finite quotient](../period-rings/sen-theory/sen-operator-and-finiteness-of-inertia.md), for Sen's Proposition 4.43 ($\Theta = 0$ exactly when $\rho(I_K)$ is finite), which together with Corollary 4.41 gives the statement (Fontaine–Ouyang, Proposition 4.44)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §4.2.2, before Proposition 4.14, p. 95 ($P = \widehat{K^{\mathrm{ur}}}$, the completion of $K^{\mathrm{ur}}$ in $C$,
  and $\overline{P}$, the algebraic closure of $P$ in $C$, with $\mathrm{Gal}(\overline{P}/P) = I_K$), and Remark 4.15, (4.8),
  p. 95 ("$V$ is $\overline{P}$-admissible $\iff$ $\mathrm{Ker}\,\rho \cap I_K$ is open in $I_K$"); §4.3.5, p. 105,
  Proposition 4.43 (Sen: "In general, $\Theta = 0$ if and only if $\rho(I_K)$ is finite") and Proposition 4.44 ("A
  $p$-adic representation $V$ of $G_K$ is $C$-admissible if and only if the action of $I_K$ on $V$ is discrete, i.e.
  $V$ is $\overline{P}$-admissible"), deduced there from Proposition 4.43 and Corollary 4.41, with Corollary 4.45, the case
  of dimension $1$; Theorem 4.40 and Corollary 4.41 (the Sen operator), and §4.4 (Theorem 4.47, from which
  Proposition 4.43 follows).
- S. Sen, "Continuous cohomology and p-adic Galois representations", Invent. Math. 62 (1980), 89–116,
  doi:10.1007/BF01391665: Fontaine–Ouyang attribute Proposition 4.43 to Sen (Fontaine–Ouyang's §4.3.5, p. 105),
  listing this paper as [Sen80] in their bibliography.
- L. Berger, "Représentations p-adiques et équations différentielles", Invent. Math. 148 (2002), 219–284,
  author's version <https://perso.ens-lyon.fr/laurent.berger/articles/article02.pdf>: §0.1, p. 2 ($K$ a finite totally
  ramified extension of $W(k)[1/p]$ for a perfect field $k$ of characteristic $p$); p. 6 ("$V$ est $C_p$-admissible (ce
  qui équivaut à $V$ de Hodge-Tate et tous ses poids de Hodge-Tate sont nuls)"); Théorème 0.8, p. 7 ("Si $V$ est une
  représentation $p$-adique de $G_K$, alors les deux conditions suivantes sont équivalentes: (1) $V$ est
  $C_p$-admissible; (2) le sous-groupe d'inertie de $G_K$ agit sur $V$ à travers un quotient fini"), a result of Sen.
