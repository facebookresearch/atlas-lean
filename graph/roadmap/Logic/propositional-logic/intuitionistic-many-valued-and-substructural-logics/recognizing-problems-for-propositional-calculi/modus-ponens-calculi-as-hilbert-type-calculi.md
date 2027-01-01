# Calculi with modus ponens and substitution as Hilbert-type calculi

A calculus with modus ponens and a substitution rule derives the same formulas as the Hilbert-type calculus with the same axioms and modus ponens as its only rule, in which substitution is built into the instances.

**Setting.** Let $\Sigma$ be a finite signature containing the binary connective $\to$, and let $P$ be a [$\Sigma$-calculus](propositional-calculi-with-modus-ponens-and.md): a finite set of $\Sigma$-formulas, with $[P]$ the least set of formulas that contains $P$ and is closed under modus ponens and substitution. Let $C_P$ be the [Hilbert-type calculus](hilbert-type-calculi-and-their-theorems.md) over the language with connectives $\Sigma$ whose axioms are the formulas in $P$ and whose only rule is $x,\ x\to y\,/\,y$, with $x$ and $y$ distinct variables.

**Lemma.** $\mathrm{Thm}(C_P)=[P]$.

## Depends on

- [Propositional calculi with modus ponens and substitution](propositional-calculi-with-modus-ponens-and.md)
- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof depends on

- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof sketch

The instances of the rule $x,\ x\to y\,/\,y$ are exactly the inferences from $A$ and $A\to B$ to $B$. The set $\mathrm{Thm}(C_P)$ contains the axioms, is closed under modus ponens, and is closed under substitution as the theorems of every Hilbert-type calculus are; so it contains $[P]$. Conversely, $[P]$ contains all substitution instances of the axioms and is closed under modus ponens, so it contains $\mathrm{Thm}(C_P)$.

## Sources

- Grigoriy V. Bokov, "Undecidable problems for propositional calculi with implication", *Logic Journal of the IGPL* 24(5):792–806, 2016, <https://doi.org/10.1093/jigpal/jzw013>, Section 2 of arXiv:1502.00978v1 (not read; unverified): calculi with modus ponens and substitution and their derivable formulas.
- M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*, Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129, <https://doi.org/10.1007/978-3-540-78127-1_7>, Definition 4 of arXiv:1908.01200v1 (not read; unverified): theorems of a Hilbert-type calculus.
