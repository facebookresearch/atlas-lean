# Bounded arithmetic correspondences

Buss's theories, witnessing, and the correspondences of $S^1_2$ with extended Frege and of $V^0$ and $VNC^1$ with bounded-depth Frege and Frege.

- [Buss's language of bounded arithmetic](buss-language.md)
- [The standard model of Buss's language](buss-standard-model.md)
- [Buss's base theory $\mathrm{BASIC}$](buss-basic.md)
- [The bounded formula classes $\Sigma^b_i$](buss-sigma-b.md)
- [The bounded formula classes $\Pi^b_i$](buss-pi-b.md)
- [Ordinary induction in bounded arithmetic (IND)](buss-ind.md)
- [Polynomial induction in bounded arithmetic (PIND)](buss-pind.md)
- [Length induction in bounded arithmetic (LIND)](buss-lind.md)
- [Buss's theory $S^i_2$](buss-s2i.md)
- [Buss's theory $S_2$](buss-s2.md)
- [Buss's theory $T^i_2$](buss-t2i.md)
- [Buss's theory $T_2$](buss-t2.md)
- [Buss's witnessing theorem](buss-witnessing-theorem.md)
- [Circuit upper bounds unprovable in Cook's theory PV](circuit-upper-bounds-unprovable-in-pv.md)
- [Cook's translation of $S^1_2$-proofs into extended Frege proofs](cook-translation-of-s21-into-extended-frege.md)
- [Extended Frege is the proof system of $S^1_2$](extended-frege-corresponds-to-s21.md)
- [Polylogarithmic cuts of models of $V^0$ satisfy $VNC^1$](polylogarithmic-cuts-of-v0-models-satisfy-vnc1.md)
- [The two-sorted theories $V^0$ and $VNC^1$](two-sorted-theories-v0-and-vnc1.md)
- [$V^0$ and $VNC^1$ correspond to bounded-depth Frege and Frege](v0-and-vnc1-correspond-to-bounded-depth-frege-and-frege.md)

## Reading the hierarchy

The subscript $2$ refers to the smash operation. In the standard model, the length of $x\#y$ is one more than the product of the lengths of $x$ and $y$. The superscript $i$ selects the formula class for induction. Ordinary induction steps from $x$ to $x+1$; polynomial induction reaches $x$ from its integer half, which drops the last binary digit for $x>0$.

- For the interpretation of bounded quantifier alternations, see [the bounded quantifier hierarchy and the polynomial hierarchy](../bounded-arithmetic-foundations/bounded-quantifier-hierarchy-and-ph.md), in particular [NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md) and [coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md) at level one and [$\Sigma^p_i$](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md) at higher levels.
- Compare [the alternative induction schemes](../bounded-arithmetic-foundations/equivalence-of-pind-and-lind.md) and [the inclusions between the fragments](../bounded-arithmetic-foundations/inclusions-between-s2i-and-t2i.md). The initial inclusion $T^0_2\subseteq S^1_2$ concerns consequences, not literal inclusion of the axiom sets, as attributed to Buss, Theorem 3 (not read; unverified).
- For the connection with finite axiomatizability, see [the Krajíček–Pudlák–Takeuti collapse theorem](../bounded-arithmetic-foundations/krajicek-pudlak-takeuti-collapse-theorem.md) and [provable collapse in bounded arithmetic](../bounded-arithmetic-foundations/buss-zambella-collapse-and-s2i-vs-t2i.md). The level-zero convention matters: Pudlák's §2 uses a larger class defining all polynomial-time sets (not read; unverified). The level-zero hypothesis in Buss's Theorem 23 uses $T^0_2(\mathrm{PV})=S^1_2$, not equality with the sharply bounded $T^0_2$ defined here (not read; unverified).

## Sources

- Olaf Beyersdorff, [*On the correspondence between arithmetic theories and propositional proof systems – a survey*](https://eprints.whiterose.ac.uk/id/eprint/74440/), *Mathematical Logic Quarterly* 55(2), 2009, §5 (pre-review numbering), Theorem 5.1, and §1 (not read; unverified).
- Pavel Pudlák, [*Some relations between subsystems of arithmetic and complexity of computations*](https://doi.org/10.1007/978-1-4612-2822-6_19), in *Logic from Computer Science*, MSRI Publications 21, Springer, 1992, §2 and §1 (not read; unverified).
- Pavel Pudlák, [*Incompleteness in the finite domain*](https://arxiv.org/abs/1601.01487v2), *Bulletin of Symbolic Logic* 23(4), 2017, §2.2 and §2.3 (not read; unverified).
- Samuel R. Buss, [*Bounded arithmetic and propositional proof complexity*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf), in *Logic of Computation*, Springer, 1997, §2, Theorem 3, and §4.4, Theorem 23 (not read; unverified).
