# Freese’s five-generator word problem for modular lattices

Write $\mathrm{FM}(5)$ for the free modular lattice on $x_1,\ldots,x_5$. A term is built from these variables by binary joins and meets, without constant symbols. Two terms represent the same element of $\mathrm{FM}(5)$ exactly when they evaluate equally for every assignment of the variables in every modular lattice.

**Freese’s theorem, as stated by Roddy.** The word problem for $\mathrm{FM}(5)$ is unsolvable: there is no algorithm that, given two such terms, always halts and correctly decides whether they represent the same element. There are no input relations on the generators.

## Remarks

The source's claims beyond the statement above.

Freese's proof associates a projective modular lattice with each finitely presented group, and his result holds for every variety of modular lattices that contains all infinite modular lattices of height $6$. Herrmann later proved that the word problem for $\mathrm{FM}(4)$ is unsolvable as well. For three generators the word problem is solvable: the free modular lattice on three generators is finite, with $28$ elements (Dedekind), so one can decide which identities in at most three variables hold in all modular lattices.

Herrmann reports the projective construction and the height-six extension in [arXiv:2406.04237v5, §1, p. 2](https://arxiv.org/pdf/2406.04237v5#page=2). This is a preprint, cited here for the report rather than as a proof of the extension. For the four-generator case see Roddy, [§0.3, Example 4, p. 963](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/67589D2BC3EED1BE3F5310EC9F8416B9/S0008414X00002480a.pdf#page=3). For the three-generator case see Burris and Sankappanavar, [2012 update, Recent Developments and Open Problems, §3(b), pp. 251–252](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf#page=265).

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)
- [Reduction of a von Neumann frame](von-neumann-frame-reduction.md)
- [Dilworth gluing of modular lattices](dilworth-gluing-of-modular-lattices.md): the order on the glued model is a modular lattice order.

## Expansion

On the model side, specify the height-two intervals to identify in the subspace lattices of four-dimensional vector spaces over skew fields. Construct the isomorphism used for gluing and show how the chosen skew field realizes a finitely presented group with unsolvable word problem in the units of the coordinate ring.

On the term side, give the five-variable frame terms, prove the projectivity result for frames and construct the coordinate ring, including its operations and units. Prove that frame reduction preserves the frame equations and can impose the required characteristic. Construct stable elements, track them through reduction and changes of frame, and impose the group relations. Finally, give an effective translation taking a group word to two terms equal in $\mathrm{FM}(5)$ if and only if the word represents the group identity.

## Sources

- Michael S. Roddy, *On the Word Problem for Orthocomplemented Modular Lattices*, Canadian Journal of Mathematics 41 (1989), 961–1004, [§0.1, p. 961, and §0.3, Example 4, p. 963](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/67589D2BC3EED1BE3F5310EC9F8416B9/S0008414X00002480a.pdf). These passages report Freese’s result for modular lattices, not just a result for ortholattices.
- Alan Day and Ralph Freese, *The Role of Gluing Constructions in Modular Lattice Theory*, in *The Dilworth Theorems*, Birkhäuser Boston (1990), 251–260, [p. 254, the application to the five-generator word problem](https://math.hawaii.edu/~ralph/Preprints/DayFreese-Gluing.pdf#page=4).
- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium edition, 2012 update, [Chapter II, Theorem 11.4, pp. 73–74](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf#page=87) for free-algebra equality and identities, and [Recent Developments and Open Problems, §3(b), pp. 251–252](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf#page=265) for the five-variable formulation and the three-generator comparison. Original edition, Graduate Texts in Mathematics 78, Springer (1981) (not read; unverified).
- Christian Herrmann, *On the equational theory of finite modular lattices*, [arXiv:2406.04237v5, §1, pp. 1–2](https://arxiv.org/pdf/2406.04237v5#page=1), for the outline of the reduction. Journal edition, Order 42 (2025), 755–784 (not read; unverified).
- Ralph Freese, *Free modular lattices*, Transactions of the American Mathematical Society 261 (1980), 81–91 (not read; unverified).
- Christian Herrmann, *On the word problem for the modular lattice with four free generators*, Mathematische Annalen 265 (1983), 513–527 (not read; unverified).
