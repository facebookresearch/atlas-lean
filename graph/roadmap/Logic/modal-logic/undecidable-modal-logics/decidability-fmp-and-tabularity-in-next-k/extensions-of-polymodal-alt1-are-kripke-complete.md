# Every normal extension of polymodal K.Alt₁ is Kripke complete

Let $I$ be a finite modal signature and let $L$ be a [normal modal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $I$ that contains $\Diamond_i p_0 \to \Box_i p_0$ for every $i \in I$. Then $L$ is Kripke complete: for every formula $\varphi$ of the signature with $\varphi \notin L$ there is a Kripke frame for $\mathbf K_I$ on which every member of $L$ is valid and $\varphi$ is not.

Here Kripke frames for $\mathbf K_I$ and validity on them are those of [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with the signature $I$ in place of $S$. For a finitely axiomatized $L = \mathbf K_I \oplus \{\beta\}$ the conclusion is the [Kripke completeness](../kripke-completeness-undecidability/kripke-completeness-of-polymodal-logics.md) of $\mathbf K_I \oplus \{\beta\}$. The formula $\Diamond_i p_0 \to \Box_i p_0$ is the axiom of $\mathbf{K.Alt}_1$ for the box $\Box_i$; the least logic containing it for every $i \in I$ is the fusion of $|I|$ copies of $\mathbf{K.Alt}_1$.

## Remarks

The source states, for the logics $\Sigma(\mathfrak T)$ and $\Lambda(\mathfrak T)$ of a Thue process: "2. $\Sigma$ and $\Lambda$ are complete." and "The first claim is straightforward since $\mathbf{alt}_1$ can be axiomatized by $\Diamond p \to \Box p$, and the second follows from a theorem of [32], which states that any extension of polymodal $\mathbf{K.Alt}_1$ is complete; this generalizes a theorem of Bellissima [1]." (Kracht and Wolter, p. 41). Its definition of completeness reads: "Let $\mathfrak X$ be a class of $n$–frames and $\Lambda$ an $n$–modal logic. $\Lambda$ is called compact (complete) with respect to $\mathfrak X$ if for every (finite) set $X$ and every formula $P$, if $X \nvdash_\Lambda P$ there exists a model $\langle\mathfrak F, \beta, x\rangle$ such that $\mathfrak F \in \mathfrak X$, and $\mathfrak F \models \Lambda$ and $\langle\mathfrak F, \beta, x\rangle \models X; \neg P$." (Definition 4, p. 7).

Zakharyaschev, Wolter and Chagrov denote by $\bigotimes_{i \in I}\mathbf{Alt}_n$ the least polymodal logic containing $\mathbf{Alt}_n$ in each of its unimodal fragments and state that every normal extension of it is DF-persistent and therefore Kripke complete, as the polymodal analogue of Bellissima's theorem for $\mathrm{NExt}\,\mathbf{Alt}_n$ (§2.1, p. 82 of the copy read, paraphrased).

The page states the case of an empty set $X$ of premises.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](../kripke-completeness-undecidability/kripke-completeness-of-polymodal-logics.md)

## Proof depends on

None.

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §3.2, Definition 4, p. 7, and §12, Proposition 56(2) and its proof, p. 41. The source credits the theorem to F. Wolter, *Lattices of Modal Logics*, PhD thesis, FU Berlin, 1993 (its reference [32]), generalizing F. Bellissima, "On the lattice of extensions of the modal logics $\mathbf{K.Alt}_n$", *Archive for Mathematical Logic* 27, 107–114 (1988) (its reference [1]); neither was read.
- M. Zakharyaschev, F. Wolter and A. Chagrov, "Advanced Modal Logic", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 3, Kluwer, 2001, pp. 83–266, <https://doi.org/10.1007/978-94-017-0454-0_2>; read in the authors' preprint (TeX output dated April 23, 1997) at <http://www.csc.liv.ac.uk/~frank/publ/paper7.ps>, whose numbering is used: §1.3, Theorem 1.22 (Bellissima), p. 20, and §2.1, p. 82.
