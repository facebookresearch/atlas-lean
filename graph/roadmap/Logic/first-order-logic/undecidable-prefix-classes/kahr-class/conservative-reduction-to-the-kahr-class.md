# A conservative reduction from the Kahr–Moore–Wang class to the Kahr class

$\forall\exists\forall$ sentences over binary relation symbols can be translated, computably, into $\forall\exists\forall$ sentences over monadic relation symbols and a single binary relation symbol, preserving satisfiability and finite satisfiability.

There is a [conservative reduction](conservative-reductions.md) from the [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (0, \omega), (0)]$ to the class $[\forall\exists\forall, (\omega, 1), (0)]$: a function $g$, computed on codes by a multi-stack machine, that sends each sentence $\psi = \forall x\, \exists u\, \forall y\, \alpha$, with $\alpha$ [quantifier-free](../../automated-deduction/is-quantifier-free.md) and built from binary relation symbols only, to a sentence $g(\psi) = \forall x\, \exists u\, \forall y\, \beta$, with $\beta$ quantifier-free and built from monadic relation symbols and at most one binary relation symbol, both without equality, constants and other function symbols, such that $\psi$ is satisfiable if and only if $g(\psi)$ is satisfiable, and $\psi$ is finitely satisfiable if and only if $g(\psi)$ is finitely satisfiable.

The page assumes the coding of formulas of [Conservative reductions](conservative-reductions.md).

## Remarks

The source's claims beyond the statement above. Börger, Grädel and Gurevich state the theorem as Theorem 3.1.14 (p. 98) and prove it in Section 3.1.3 (pp. 98–108); they note that, with the reduction of Section 3.1.2, it gives Kahr's theorem (p. 98), which [The Kahr class is a conservative reduction class](kahr-class-is-a-conservative-reduction-class.md) states. The page adds the coding of formulas.

## Depends on

- [Conservative reductions](conservative-reductions.md)
- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

None.

## Expansion

The source's proof has three steps. Step 1 (pp. 99–100) turns a sentence whose Skolem normal form is $\forall x\, \forall y\, \alpha$ into one whose Skolem normal form is $\forall x\, \forall y\, \beta$, satisfiable and finitely satisfiable exactly when the first is, in which no predicate symbol occurs more than three times and $\beta$ conjoins atoms $R_i xy$ with implications of five kinds: internal $R_i xy \to R_j xy$, external $R_i xy \to R_j x'y$ and $R_i x'y \to R_j xy$, negation $R_i xy \to \neg R_j xy$ and $\neg R_i xy \to R_j xy$, mirror $R_i xy \to R_j yx$, and conjunction $R_i xy \wedge R_j xy \to R_k xy$. Step 2 (pp. 100–103) encodes a model on $\mathbb N$ with relations $R_1, \dots, R_n$ in a single binary relation $R$ on $\mathbb N$, so that $R_i pq$ holds exactly when $R$ holds at the point $(pr + \rho_i, qr + \sigma_i)$, which lies in the elementary square standing for $(p, q)$, for a large $r$ and local coordinates $(\rho_i, \sigma_i)$ that satisfy the conditions (C1) and (C2), and reads the implications as arrows of a coloured graph on $\mathbb N \times \mathbb N$. Step 3 (pp. 103–108) replaces each arrow by a path of arrows between neighbouring points and mirror images in the main diagonal, under the condition (C3), and expresses the paths by $\forall\exists\forall$ formulas with one binary predicate $R$ and monadic predicates $P_0, \dots, P_{r-1}$ that give the local coordinate of a point modulo $r$. A good expansion gives pages for the normal form of Step 1, for the class of coloured graphs of Step 2 with its equivalence, and for the orthogonalized graphs of Step 3 with the formula $\mathrm{Red}(G'(\psi))$. Step 1 assumes, citing Exercises 3.1.10 and 3.1.15 (pp. 92 and 100), that $\alpha$ has only atomic subformulae of the forms $Pxy$, $Px'y$ and $Pyx$; those exercises are left to the reader. Kahr's original proof uses domino problems with an asymmetric diagonal constraint, and Kostyrko gave a proof with Turing machines in place of dominoes (Börger, Grädel and Gurevich, annotated bibliography, entries 287 and 319, pp. 450 and 453).

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 3.1.3, Theorem 3.1.14 and its proof (pp. 98–108), Exercises 3.1.10 and 3.1.15 (pp. 92 and 100), and the annotated bibliography, entries 287 and 319 (pp. 450 and 453).
