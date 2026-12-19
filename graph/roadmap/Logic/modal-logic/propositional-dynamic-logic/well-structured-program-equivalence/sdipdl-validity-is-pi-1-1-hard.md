# Validity in strict deterministic PDL with intersection is Π¹₁-hard

Strict deterministic PDL with intersection (SDIPDL) has programs built from atomic programs by composition $p ; q$, conditionals $\mathbf{if}\ \varphi\ \mathbf{then}\ p\ \mathbf{else}\ q$, loops $\mathbf{while}\ \varphi\ \mathbf{do}\ p$ and intersection $p \cap q$, with no union, iteration or tests among its programs, and formulas built from atomic propositions and the constants $\mathsf{T}$ and $\mathsf{F}$ by the Boolean connectives and the modal operators $[p]\varphi$ and $\langle p \rangle \varphi$. It is interpreted in the [PDL models](../propositional-dynamic-logic-pdl/model.md) in which every atomic program denotes a partial function: composition, loops, constants, connectives and modal operators as in [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md), $\mathbf{if}\ \varphi\ \mathbf{then}\ p\ \mathbf{else}\ q$ as the relation of $(\varphi? ; p) \cup ((\neg \varphi)? ; q)$, and $p \cap q$ as the intersection of the relations of $p$ and $q$. The page takes the atomic programs to be $a_0, a_1, a_2, \dots$ and the atomic propositions to be $q_0, q_1, q_2, \dots$, indexed by the natural numbers. Each formula has a natural-number code, given by a computable injective map whose set of codes is decidable and whose decoding is computable, and a set $X$ of formulas is *$\Pi^1_1$-hard* when every set $A \subseteq \mathbb{N}$ in the class $\Pi^1_1$ of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) many-one reduces to it: some computable function $f : \mathbb{N} \to \mathbb{N}$, which need not be injective, has $n \in A$ exactly when $f(n)$ is the code of a formula in $X$, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then the set of SDIPDL formulas valid over these models is $\Pi^1_1$-hard.

## Remarks

The source's claims beyond the statement above. The source states its Corollary 4.2 as $\Pi^1_1$-hardness of the satisfiability problem of SDIPDL, and derives it from Theorem 4.1 by observing that, when atomic programs are deterministic, intersection defines $\mathrm{fix}$ on well-structured programs (p. 6). The proof of Theorem 4.1 itself concludes that satisfiability is $\Sigma^1_1$-hard and validity $\Pi^1_1$-hard (p. 6).

## Depends on

- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Validity in well-structured PDL with the fixed-point test is Π¹₁-hard](validity-with-fix-is-pi-1-1-hard.md)
- [The fixed-point test through program equivalence, and program equivalence through intersection](fix-through-program-equivalence.md)

## Expansion

The source derives the corollary from Theorem 4.1 (p. 6). Besides the steps listed on the [page for Theorem 4.1](validity-with-fix-is-pi-1-1-hard.md), the derivation needs a page for each of these steps:

- the identity program written in SDIPDL without a test, as the relation of $\mathbf{while}\ \mathsf{F}\ \mathbf{do}\ a_0$;
- when every atomic program denotes a partial function, so does every SDIPDL program, since composition, conditionals, while loops and intersection preserve partial functions;
- a computable translation of the formulas of [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md) into SDIPDL formulas that hold at the same states of every PDL model whose atomic programs denote partial functions, writing $\mathrm{fix}(p)$ as $\langle p \cap \mathsf{skip} \rangle \mathsf{T}$, which items 2 and 3 of [the fixed-point test through program equivalence](fix-through-program-equivalence.md) give for such models, so that validity of a formula and of its translation agree over these models.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 1, pp. 1–2 (strict deterministic PDL, whose atomic programs are deterministic and which has if-then-else and while-do in place of union and iteration, and SDIPDL), Section 2, pp. 2–3 (SDPDL with query, and $\mathrm{fix}$ through program equivalence and intersection), and Section 4, pp. 4–6 (the atomic propositions and programs of the encoding, and Corollary 4.2).
