# Sen's theorem on the Lie algebra of the image

This node is still to be broken down. It covers Sen's theorem relating the Sen operator to the image of a $p$-adic representation. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$, whose residue field $k$ is algebraically closed. Let $C$ be the completion of $\bar K$, $V$ a $p$-adic representation of $G_K$ with $\rho \colon G_K \to \operatorname{Aut}_{\mathbb{Q}_p}(V)$, and $W = C \otimes_{\mathbb{Q}_p} V$, so that $\operatorname{End}_C(W) = C \otimes_{\mathbb{Q}_p} \operatorname{End}_{\mathbb{Q}_p}(V)$. Let $\Theta \in \operatorname{End}_C(W)$ be the Sen operator of $W$ for the cyclotomic $\mathbb{Z}_p$-extension, with $\log \chi$ in place of $\log$; this rescales $\Theta$ by a nonzero element of $\mathbb{Q}_p$. Then the Lie algebra $\mathfrak{g} \subseteq \operatorname{End}_{\mathbb{Q}_p}(V)$ of the $p$-adic Lie group $\rho(G_K)$ is the smallest $\mathbb{Q}_p$-subspace $S$ of $\operatorname{End}_{\mathbb{Q}_p}(V)$ such that $\Theta \in C \otimes_{\mathbb{Q}_p} S$.

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for $\Theta$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\chi$ and the cyclotomic tower

## Proof depends on

- [A basis in which Sen's operator is defined over K](sen-operator-is-defined-over-the-base-field.md), for a basis of $W_\infty$ whose $K$-span is stable under an open subgroup $\Gamma_m$ (Proposition 4.38, Remark 4.39), on which the cocycle is $U'_\sigma = \exp(\log\chi(\sigma)\Theta)$ with $\Theta$ having entries in $K$ ((4.22))
- [Sen's filtration theorem](ramification-estimates-for-z-p-extensions/sen-s-filtration-theorem.md), for Theorem 1.92, with Proposition 1.91 in any dimension under its Expansion, used in §4.4.2
- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-estimates-for-z-p-extensions/ramification-and-a-lie-filtration.md), for Proposition 1.90, used in §4.4.2
- [The different through the ramification groups](../../../../../../../RingTheory/ramification/decomposition-and-inertia-groups/different-ramification-properties-of-sep.md), for the formula (1.54), used in §4.4.2
- [Largest upper ramification break of a finite abelian p-extension](ramification-estimates-for-z-p-extensions/largest-upper-break-of-a-finite-abelian-p-extension.md), for Corollary 1.87, used in §4.4.2
- [Herbrand's theorem](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/herbrand-s-theorem.md), for Herbrand's theorem, used in §4.4.2
- [The Ax–Sen–Tate theorem for a closed subgroup, for a complete field of characteristic `0` and residue characteristic `p`, with no norm hypothesis](../../../galois-invariants-of-the-p-adic-complex-numbers/forall-mem-map-eq-iff-mem-closure-fixed-2.md), for the fixed field of $G_\infty$ in $C$ being the completion $\hat L$ of its fixed field $L$ in $\bar K$ (Fontaine–Ouyang, Proposition 4.9)
- [The Ax–Sen lemma in characteristic `0`](../../../galois-invariants-of-the-p-adic-complex-numbers/exists-sub-lt-rpow-neg-mul.md), for Proposition 4.3, which gives the matrices $M_n$ of (4.24) and the element $y$ in the proof of Lemma 4.48
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\chi$ having infinite image, used at the end of the proof
- the $p$-adic Lie group facts and §4.4.2, listed under Expansion
- [Sen's change-of-basis formula for Galois matrices](sen-change-of-basis-formula-for-galois-matrices.md), for the matrix identity that starts the congruence argument

## Expansion

A good expansion states and links:

1. $p$-adic Lie groups: a closed subgroup of $\mathrm{GL}_d(\mathbb{Q}_p)$ is a $p$-adic Lie group; its Lie algebra $\mathfrak{g}$ is the $\mathbb{Q}_p$-span of the logarithms of the elements of any small enough neighbourhood of $1$ (the local homeomorphism between a Lie group and its Lie algebra); $\mathfrak{g} = 0$ if and only if the group has a trivial open subgroup; and Lie filtrations $(G(n))$ (Fontaine–Ouyang, §1.4.1);
2. Lemma 4.48: for $G = \operatorname{Gal}(L/K)$ a $p$-adic Lie group with a $p$-adic Lie filtration $(G(n))$, a continuous $\lambda \colon G(n) \to \mathbb{Q}_p$ with $\lambda(\sigma) \equiv (\sigma - 1)x \pmod{p^m}$ for some $x \in \hat L$ satisfies $\lambda(\sigma) \equiv 0 \pmod{p^{m-c-1}}$ for a constant $c$; proved in §4.4.2 from Lemma 4.49 (a cyclic $p$-power extension with large $v_A$ has $p^r \mid \mathfrak{D}_{L/K}$), Proposition 4.50 ($\mathfrak{D}_{E/K_n}$ is divisible by $p^{-c}[E : K_n]$) and Corollary 4.51 ($\operatorname{Tr}_{E/K_n}(\mathcal{O}_E) \subseteq p^{-c}[E : K_n]\mathcal{O}_{K_n}$), which rest on Sen's filtration theorem;
3. the main computation (4.20)–(4.27): the filtration $G_n$, $G_\infty$, $\check G = G_2/G_\infty$, the congruences obtained from $M U_\sigma = U'_\sigma\sigma(M)$, and the two implications of the claim "$f(A) = 0 \iff f(\log U_\sigma) = 0$ for all $U_\sigma \equiv 1 \pmod{p^m}$".

For item 3, [Sen's change-of-basis formula for Galois matrices](sen-change-of-basis-formula-for-galois-matrices.md) gives the starting identity $M U_\sigma = U'_\sigma\sigma(M)$. The filtration, subsequent congruences, and both implications of the annihilator criterion remain to be expanded.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.4.1, Theorem 4.47 ("a theorem of Sen", stated by Fontaine–Ouyang for $k$ algebraically closed) with its proof, pp. 107–109, and Lemma 4.48, p. 109; §4.4.2, Lemma 4.49 and Proposition 4.50, p. 110, Corollary 4.51 and the proof of Lemma 4.48, p. 111; Propositions 4.3 (Ax–Sen lemma), p. 89, and 4.9, p. 91; §1.4.1, p. 32 (Fontaine–Ouyang attribute this approach to Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50, in their §1.4.1, p. 32). Fontaine–Ouyang's bibliography also lists Sen, "Lie algebras of Galois groups arising from Hodge-Tate modules", Ann. of Math. 97 (1973), 160–170, and "Continuous cohomology and p-adic Galois representations", Invent. Math. 62 (1980), 89–116.
