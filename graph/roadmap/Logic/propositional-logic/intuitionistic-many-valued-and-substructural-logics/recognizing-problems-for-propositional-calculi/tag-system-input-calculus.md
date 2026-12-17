# Bokov’s calculus for a tag-system input

Let $T$ be a tag system over an indexed alphabet $\mathcal{A}=\{a_1,\ldots,a_m\}$ of $m\ge 1$ distinct letters, with deletion number $d\ge 2$ and nonempty appended word $\omega_i$ for each $1\le i\le m$. Fix implicational word-coding data for $\mathcal{A}$ with coding variable $p$, and choose propositional variables $x,y,z,u$ that are pairwise distinct and different from $p$. Let $P_0$ be a calculus over a finite signature $\Sigma$ containing $\to$, and let $\xi$ be a nonempty word over $\mathcal{A}$. The calculus $P_T$ consists of the following production and rebracketing axioms:

- For each $1\le i\le m$ and each word $v$ of length $d-1$ over $\mathcal{A}$, include $(A\cdot x)\to(x\cdot B)$ and $A\to B$ for every $A\in\mathcal{C}(a_i v)$ and $B\in\mathcal{C}(\omega_i)$.
- Include both $L\to R$ and $R\to L$ for each of the two ordered pairs $(L,R)$: $(x\cdot(y\cdot z),(x\cdot y)\cdot z)$ and $((x\cdot(y\cdot z))\cdot u,((x\cdot y)\cdot z)\cdot u)$.

The calculus $P_{T,P_0,\xi}$ has all axioms of $P_T$, all formulas in $\mathcal{C}(\xi)$ as input axioms, and the halting axioms $A\to F$ for every word $w$ over $\mathcal{A}$ with $1\le |w|<d$, every $A\in\mathcal{C}(w)$, and every axiom $F$ of $P_0$. Here $|w|$ is the number of letters of $w$.

## Depends on

- [Implicational codes of nonempty words](implicational-word-codes.md)
- [Propositional calculi with modus ponens and substitution](propositional-calculi-with-modus-ponens-and.md)
- [Tag systems and cyclic tag systems](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)

## Proof depends on

None.

## Sources

- Grigoriy V. Bokov, "Undecidable problems for propositional calculi with implication", Logic Journal of the IGPL 24(5):792–806 (2016), doi:10.1093/jigpal/jzw013; arXiv:1502.00978v1, Section 3.5, axiom families (T1)–(T2) and (R1)–(R4), pp. 10–11; Section 3.5.3, axiom family (H) and the definition of the input calculus, p. 14.
