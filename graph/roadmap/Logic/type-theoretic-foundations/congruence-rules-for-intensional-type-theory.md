# Congruence rules for judgmental equality in intensional type theory

Over the [raw syntax and capture-avoiding substitution](intensional-type-theory-syntax-and-substitution.md) for the $(\mathcal{U}, \Pi, \Sigma, =)$ fragment of the HoTT book's second presentation, judgmental equality is assumed to be a congruence respected by typing: each type former and term former preserves judgmental equality in each of its arguments (Appendix A.2.2, p. 435).

Appendix A.2.2 (p. 435) prints one representative local congruence rule, Π-INTRO-EQ, corresponding to Π-INTRO:

$$
\frac{\Gamma \vdash A : \mathcal{U}_i \qquad \Gamma, x:A \vdash B : \mathcal{U}_i \qquad \Gamma, x:A \vdash b \equiv b' : B}{\Gamma \vdash \lambda x.\, b \equiv \lambda x.\, b' : \prod_{(x:A)} B}
$$

This printed rule writes both abstractions in the abbreviated notation $\lambda x.\, b$ of Appendix A.2.4 (p. 437), whose omitted domain annotations are to be filled in before type-checking. Appendix A.2.2 (p. 435) names two companion rules for dependent function types, Π-FORM-EQ and Π-ELIM-EQ, states that taken together the local congruence rules at every type imply the global substitution congruence principles $\mathsf{Subst}_2$ and $\mathsf{Subst}_3$, and omits the remaining local congruence rules for brevity.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)

## Proof depends on

None.

## Expansion

Appendix A.2.2 (p. 435) omits the explicit inference-rule tables for all local congruence rules other than Π-INTRO-EQ, and Appendix A.2.3 (p. 436) prints no equality-cumulativity rule corresponding to U-CUMUL. Turning these congruence rules into a complete, unambiguous inductive rule set requires a settling source specifying:

- the exact premises, contexts, and handling of type annotations (whether domain or subscript types vary along judgmental equality) for each type former and term former of the $(\mathcal{U}, \Pi, \Sigma, =)$ fragment: Π-FORM-EQ, annotated Π-INTRO-EQ for $\lambda(x:A).\, b$, Π-ELIM-EQ, Σ-FORM-EQ, Σ-INTRO-EQ, Σ-ELIM-EQ (including the subscript $\sum_{(x:A)} B$), =-FORM-EQ, =-INTRO-EQ, and =-ELIM-EQ (including the subscript $A$);
- whether an equality-cumulativity rule lifting $\Gamma \vdash A \equiv B : \mathcal{U}_i$ to $\Gamma \vdash A \equiv B : \mathcal{U}_{i+1}$ is taken as a primitive rule or left to be derived from the remaining rules.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Appendix A.2.2 (p. 435: general congruence assumption, printed rule Π-INTRO-EQ, named rules Π-FORM-EQ and Π-ELIM-EQ, implication of $\mathsf{Subst}_2$ and $\mathsf{Subst}_3$, and omission of remaining local rules for brevity), A.2.3 (p. 436: U-CUMUL), A.2.4 (pp. 436–437: $\Pi$-rules and $\lambda x.\, b$ abbreviation), A.2.5 (p. 437: $\Sigma$-rules), and A.2.10 (p. 439: $=$-rules).
