# Explicit congruence rules for intensional type theory

This page fixes the congruence rules of judgmental equality for the $(\mathcal{U}, \Pi, \Sigma, =)$ fragment over its [raw syntax](intensional-type-theory-syntax-and-substitution.md). There is one rule for each type former and each term former. All arguments vary along judgmental equality, also the types that are written as annotations or subscripts. Contexts, expressions and the levels $i,j\in\mathbb N$ are arbitrary.

**Typing premises.** An equation $\Delta \vdash s \equiv t : T$ among the premises of a rule stands for the three premises $\Delta \vdash s : T$, $\Delta \vdash t : T$ and $\Delta \vdash s \equiv t : T$. When an expression on the right-hand side of the conclusion stands under a binder whose type has changed, the rule has a further premise that types this expression in the changed context. The conversion rule does not give it, because it does not replace $x:A$ by $x:A'$ in a context. These further premises follow the words "and also".

- **Dependent function types.**
  - (Π-FORM-EQ) If $\Gamma \vdash A \equiv A' : \mathcal{U}_i$ and $\Gamma, x:A \vdash B \equiv B' : \mathcal{U}_i$, and also $\Gamma, x:A' \vdash B' : \mathcal{U}_i$, then $\Gamma \vdash \prod_{(x:A)} B \equiv \prod_{(x:A')} B' : \mathcal{U}_i$.
  - (Π-INTRO-EQ) If $\Gamma \vdash A \equiv A' : \mathcal{U}_i$, $\Gamma, x:A \vdash B : \mathcal{U}_i$ and $\Gamma, x:A \vdash b \equiv b' : B$, and also $\Gamma, x:A' \vdash B : \mathcal{U}_i$ and $\Gamma, x:A' \vdash b' : B$, then $\Gamma \vdash \lambda(x:A).\, b \equiv \lambda(x:A').\, b' : \prod_{(x:A)} B$.
  - (Π-ELIM-EQ) If $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma \vdash f \equiv f' : \prod_{(x:A)} B$ and $\Gamma \vdash a \equiv a' : A$, then $\Gamma \vdash f(a) \equiv f'(a') : B[a/x]$.
- **Dependent pair types.**
  - (Σ-FORM-EQ) If $\Gamma \vdash A \equiv A' : \mathcal{U}_i$ and $\Gamma, x:A \vdash B \equiv B' : \mathcal{U}_i$, and also $\Gamma, x:A' \vdash B' : \mathcal{U}_i$, then $\Gamma \vdash \sum_{(x:A)} B \equiv \sum_{(x:A')} B' : \mathcal{U}_i$.
  - (Σ-INTRO-EQ) If $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma \vdash a \equiv a' : A$ and $\Gamma \vdash b \equiv b' : B[a/x]$, then $\Gamma \vdash (a, b) \equiv (a', b') : \sum_{(x:A)} B$.
  - (Σ-ELIM-EQ) If $\Gamma \vdash A \equiv A' : \mathcal{U}_i$, $\Gamma, x:A \vdash B \equiv B' : \mathcal{U}_i$, $\Gamma, z:\sum_{(x:A)} B \vdash C \equiv C' : \mathcal{U}_j$, $\Gamma, x:A, y:B \vdash g \equiv g' : C[(x, y)/z]$ and $\Gamma \vdash p \equiv p' : \sum_{(x:A)} B$, and also $\Gamma, x:A' \vdash B' : \mathcal{U}_i$, $\Gamma, z:\sum_{(x:A')} B' \vdash C' : \mathcal{U}_j$, $\Gamma, x:A', y:B' \vdash g' : C'[(x, y)/z]$ and $\Gamma \vdash C[p/z] \equiv C'[p'/z] : \mathcal{U}_j$, then $\Gamma \vdash \mathsf{ind}_{\sum_{(x:A)} B}(z.\, C,\, x.y.\, g,\, p) \equiv \mathsf{ind}_{\sum_{(x:A')} B'}(z.\, C',\, x.y.\, g',\, p') : C[p/z]$.
- **Identity types.**
  - (=-FORM-EQ) If $\Gamma \vdash A \equiv A' : \mathcal{U}_i$, $\Gamma \vdash a \equiv a' : A$ and $\Gamma \vdash b \equiv b' : A$, then $\Gamma \vdash (a =_A b) \equiv (a' =_{A'} b') : \mathcal{U}_i$.
  - (=-INTRO-EQ) If $\Gamma \vdash A : \mathcal{U}_i$ and $\Gamma \vdash a \equiv a' : A$, then $\Gamma \vdash \mathsf{refl}_a \equiv \mathsf{refl}_{a'} : a =_A a$.
  - (=-ELIM-EQ) If $\Gamma \vdash A \equiv A' : \mathcal{U}_i$, $\Gamma, x:A, y:A, p:x =_A y \vdash C \equiv C' : \mathcal{U}_j$, $\Gamma, z:A \vdash c \equiv c' : C[z, z, \mathsf{refl}_z / x, y, p]$, $\Gamma \vdash a \equiv a' : A$, $\Gamma \vdash b \equiv b' : A$ and $\Gamma \vdash q \equiv q' : a =_A b$, and also $\Gamma, x:A', y:A', p:x =_{A'} y \vdash C' : \mathcal{U}_j$, $\Gamma, z:A' \vdash c' : C'[z, z, \mathsf{refl}_z / x, y, p]$ and $\Gamma \vdash C[a, b, q / x, y, p] \equiv C'[a', b', q' / x, y, p] : \mathcal{U}_j$, then $\Gamma \vdash \mathsf{ind}_{=_A}(x.y.p.\, C,\, z.\, c,\, a,\, b,\, q) \equiv \mathsf{ind}_{=_{A'}}(x.y.p.\, C',\, z.\, c',\, a',\, b',\, q') : C[a, b, q / x, y, p]$.

Universes have no arguments that vary, so they have no rule. A rule that lifts an equation of types to the next universe is not listed, because it [can be derived](equality-cumulativity-is-derivable.md).

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)

## Proof depends on

None.

## Expansion

- Source check: compare the premises and the treatment of annotations with a published presentation that prints all congruence rules. The two sources below print a part of them.
- Show that the premises after "and also" can be left out in the system of the judgments of this folder, once its substitution rules for typing and for equality are proved admissible.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.2, p. 435, for the principle that every type former and term former preserves judgmental equality in each argument, for the printed rule Π-INTRO-EQ, which has the same annotation on both sides, and for the names Π-FORM-EQ and Π-ELIM-EQ; the other local rules are omitted there. A.2.4, A.2.5 and A.2.10, pp. 436–439, for the rules of which these are the congruence versions.
- A. Abel, J. Öhman and A. Vezzosi, *Decidability of conversion for type theory in type theory*, Proceedings of the ACM on Programming Languages 2 (POPL), Article 23, 2018, <https://doi.org/10.1145/3158111>, Section 2.2, Figure 3, for a rule for $\Pi$-types in which the domain varies, in a system with one universe.
- The list for this fragment is fixed here. Apart from Π-INTRO-EQ with one annotation, its rules are not printed in the book, and the typing premises are a choice of this page.
