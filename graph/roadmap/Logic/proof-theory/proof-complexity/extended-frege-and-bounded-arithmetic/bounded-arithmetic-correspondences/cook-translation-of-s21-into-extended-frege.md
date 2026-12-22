# Cook's translation of $S^1_2$-proofs into extended Frege proofs

If the universal closure of a $\Pi^b_1$-formula is provable in $S^1_2$ (or in Cook's theory PV), then the formula translates into a family of propositional tautologies with polynomial-size extended Frege proofs, constructible in polynomial time: extended Frege is the non-uniform counterpart of polynomial-time reasoning.

**Translation.** For a bounded formula $\varphi(\bar x)$ there are bounding polynomials such that, for numbers of length at most $n$, the evaluation of $\varphi$ only involves numbers of polynomially bounded length. For a $\Pi^b_1$-formula $\varphi(\bar x)$ and $n\ge 0$, $\lVert\varphi(\bar x)\rVert_n$ is a propositional formula of size polynomial in $n$ whose atoms stand for the bits of $\bar x$ (and, possibly, auxiliary bits); it is a tautology exactly when $\varphi(\bar a)$ is true for every tuple $\bar a$ of numbers, each of length at most $n$.

**Theorem (Cook; Buss).** Let $\varphi(\bar x)$ be a $\Pi^b_1$-formula. If $S^1_2\vdash\forall\bar x\,\varphi(\bar x)$, then the tautologies $\lVert\varphi(\bar x)\rVert_n$ have extended Frege proofs of size polynomial in $n$, and these proofs can be constructed in time polynomial in $n$.

More generally, if $\Phi$ is a polynomial-time decidable set of true $\Pi^b_1$-formulas, then for every $\Pi^b_1$-formula $\psi$ with $S^1_2+\Phi\vdash\forall\bar x\,\psi(\bar x)$, proofs of $\lVert\psi(\bar x)\rVert_n$ in $EF+\lVert\Phi\rVert$, the system $EF$ in which the translations $\lVert\varphi\rVert_n$ ($\varphi\in\Phi$, $n\ge0$) and their substitution instances may be used as additional axioms, can be constructed in polynomial time.

## Expansion

The proof has three steps. First, $S^1_2$ is formulated in a sequent calculus with rules for bounded quantifiers, BASIC axioms as initial sequents, and a $\Sigma^b_1$-PIND rule. Second, by free-cut elimination one may assume that every formula in a proof of $\forall\bar x\,\varphi$ is $\Sigma^b_1$ or $\Pi^b_1$. Third, each sequent is translated with a common bounding polynomial: terms become polynomial-size circuits written with extension variables, sharply bounded quantifiers become polynomial conjunctions and disjunctions, and the existential witnesses of $\Sigma^b_1$ formulas become extension variables; logical axioms and BASIC axioms get polynomial-size proofs, contractions and cuts are handled by redefining witness variables with the extension rule, and an application of PIND is unfolded into a polynomial number of cuts. Cook proved the original version for the equational theory PV in 1975; generalizations are due to Dowd and to Krajíček and Pudlák.

## Depends on

- [Buss's bounded arithmetic theories $S^i_2$ and $T^i_2$](buss-theories-s2i-and-t2i.md)
- [Extended Frege proof systems](../extended-and-substitution-frege/extended-frege-system.md)

## Proof depends on

None.

## Sources

- Olaf Beyersdorff, "On the correspondence between arithmetic theories and propositional proof systems – a survey", *Mathematical Logic Quarterly* 55(2):116–137, 2009, doi:10.1002/malq.200710069 (Section 3: extensions $EF+\Phi$ by polynomial-time sets of axioms; Section 6: bounding polynomials, the translation $\lVert\cdot\rVert$, and $\lVert\varphi(x)\rVert=\{\lVert\varphi(x)\rVert_n : n\ge 0\}$; Section 10: Theorem 10.1 (Cook, Buss) and Corollary 10.2; numbering of the author's pre-review version deposited at White Rose Research Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>).
- Samuel R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 6.1: Cook's theorem for PV, bounding polynomials, the propositional translation, and Theorem 30, essentially Cook, for $\Pi^b_2$-formulas provable in $S^1_2$, with polynomial-time constructible $eF$-proofs and its proof by free-cut elimination).
- Paul Beame and Toniann Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65, 1998; reprinted in *Current Trends in Theoretical Computer Science*, World Scientific, 2001; ECCC report TR98-067, <https://eccc.weizmann.ac.il/report/1998/067/> (Section 2.3: Cook's connection between polynomial-size extended Frege proofs and polynomial-time reasoning in PV or $S^1_2$).
