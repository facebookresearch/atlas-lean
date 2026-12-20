# Undecidable word problem for spineless extensions of CRL

Galatos and St. John prove that for every finite set $\Gamma$ of [spineless simple equations](../simple-and-spineless-equations-over.md), every variety of residuated lattices between $\mathsf{CRL} + \Gamma$ and $\mathsf{RL}$ has an undecidable word problem, already in the $\{\vee, \cdot, 1\}$-reduct, and therefore an undecidable quasiequational theory (Theorem 5.5 and Corollary 8.14 of arXiv:2005.00645v1). Consequently, deducibility in the $\{\vee, \cdot, 1\}$-fragment of every logic between $\mathsf{FL_e} + (\varepsilon)$ and $\mathsf{FL}$ is undecidable whenever $\varepsilon$ is spineless (Corollary 9.2).

- [And-branching counter machines](and-branching-counter-machines.md)
- [Decomposition of and-branching counter machine acceptance](acm-acceptance-decomposition.md)
- [Existence of an and-branching two-counter machine with undecidable acceptance](undecidable-two-counter-acm.md)
- [Commutative residuated frames and Galois algebras](commutative-residuated-frames.md)
- [Galois algebras of commutative residuated frames and simple-equation satisfaction](galois-algebra-and-simple-equations.md)
- [Residuated frame and acceptance quasiequations of an and-branching counter machine](machine-residuated-frame.md)
- [Word problem reduction from and-branching counter machine acceptance](word-problem-reduction-from-acm.md)
- [Admissibility of simple equations in counter machines and mingly equations](admissibility-and-mingly-equations.md)
- [Machine-algebra satisfaction from admissibility and state-admissibility of non-mingly equations](admissibility-and-state-admissibility.md)
- [Exponential simulation of and-branching two-counter machines](exponential-counter-machines.md)
- [Faithfulness and undecidability of the exponential simulation](exponential-machine-faithfulness.md)
- [Exponential power conditions, matrix blockings, and blocking solutions](star-conditions-and-blockings.md)
- [Register-admissibility in exponential counter machines under the two-variable power condition](register-admissibility-in-exponential-machines.md)
- [Prespinal equations fail the translated-set power condition for every infinite set](prespinal-equations-fail-star-s.md)
- [Blocking characterization of prespinal equations](blocking-characterization-of-prespinality.md)
- [Selfdual theorem of the alternative and coordinate bounds on orthogonal nonnegative vectors](selfdual-alternative-and-coordinate-bound.md)
- [Induced blockings and existence of blocking solutions for arbitrarily large K](induced-blockings-and-b-solutions.md)
- [Spineless simple equations are characterized by the two-variable power condition for large K](spineless-iff-star-star-for-large-k.md)
- [Spineless one-variable basic equations](one-variable-spineless-equations.md)
- [Commutative residuated lattices with spineless equations have undecidable word problem](spineless-word-problem.md)

The proof first encodes and-branching counter machines (introduced by Lincoln, Mitchell, Scedrov, and Shankar) into the word problem of residuated lattices via the commutative residuated frame $\mathbf{W}_{\mathtt{M}}$ and its Galois algebra $\mathbf{W}_{\mathtt{M}}^+ \in \mathsf{CRL}$ (Sections 3 and 4, applying the residuated-frame theory of Galatos and Jipsen). Because adding a simple equation $[D]$ can enlarge the set of accepted terms of a plain machine, Section 7 replaces a two-counter machine $\mathtt{M}$ by a three-counter machine $\mathtt{M}_K$ storing register values as powers $K^n$ of a base $K > 1$, so that every non-mingly equation satisfying the two-variable power condition $(\star\star K)$ becomes admissible in $\mathtt{M}_K$ and hence valid in $\mathbf{W}_{\mathtt{M}_K}^+$. Section 8 characterizes prespinal equations via upper-triangular matrix blockings and applies a selfdual Farkas-type theorem of the alternative (Perng, Theorem 27) to show that a simple equation is spineless if and only if it satisfies $(\star\star K)$ for all sufficiently large $K$.

Galatos and St. John contrast this with knotted inequalities $x^m \leq x^n$ ($m \neq n$), which are prespinal and define subvarieties of $\mathsf{CRL}$ with the finite embeddability property and decidable quasiequational theory (Section 1, p. 2 of arXiv:2005.00645v1, citing C. J. van Alten, 2005 (not read; unverified)).

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Sections 1–9 of arXiv:2005.00645v1.
- Nikolaos Galatos and Peter Jipsen, "Residuated frames with applications to decidability", *Transactions of the American Mathematical Society* 365(3):1219–1249, 2013, doi:10.1090/S0002-9947-2012-05573-5; read as the electronically published version (<https://math.chapman.edu/~jipsen/summerschool/Galatos%20Jipsen%202013%20Residuated%20Frames%20with%20Applications.pdf>, 31 pp.): Sections 1–3.
- Patrick Lincoln, John Mitchell, Andre Scedrov, and Natarajan Shankar, "Decision problems for propositional linear logic", *Annals of Pure and Applied Logic* 56(1–3):239–311, 1992, doi:10.1016/0168-0072(92)90075-B (not read; unverified); read as the authors' copy dated September 13, 1994 (<https://www.csl.sri.com/papers/lmss90/lmss90.pdf>, 89 pp.): Section 3.4, pp. 31–35.
- Cherng-tiao Perng, "On a class of theorems equivalent to Farkas's lemma", *Applied Mathematical Sciences* 11(44):2175–2184, 2017, doi:10.12988/ams.2017.77218: Theorems 5 and 27 and Section 3, pp. 2177 and 2180–2183.
