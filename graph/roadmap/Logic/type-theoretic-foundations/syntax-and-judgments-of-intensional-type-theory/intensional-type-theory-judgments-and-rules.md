# Context, typing, and equality judgments for intensional type theory

Over the [raw syntax and capture-avoiding substitution](intensional-type-theory-syntax-and-substitution.md) for the $(\mathcal{U}, \Pi, \Sigma, =)$ fragment of the HoTT book's second presentation, the three derivability relations

$$
\Gamma\;\mathsf{ctx}, \qquad \Gamma \vdash a : A, \qquad \Gamma \vdash a \equiv a' : A
$$

are mutually inductively defined as the least relations closed under the inference rules below together with the [congruence rules](explicit-congruence-rules.md) (Appendix A, Preliminaries, p. 428; A.2, pp. 433–434). A *derivation* of a judgment is a finite tree constructed from these inference rules with that judgment at its root; the hypotheses of an inference rule are metatheoretic hypotheses of the deductive system, not internal object-language types (A.2, p. 434).

**Context rules** (Appendix A.2.1, p. 434).

- *Empty context* (ctx-EMP): $\cdot\;\mathsf{ctx}$.
- *Context extension* (ctx-EXT): if $x_1:A_1, \dots, x_{n-1}:A_{n-1} \vdash A_n : \mathcal{U}_i$ and $x_n$ is distinct from $x_1, \dots, x_{n-1}$, then $(x_1:A_1, \dots, x_n:A_n)\;\mathsf{ctx}$.

**Structural rules** (Appendix A.2.2, p. 435).

- *Variables* (Vble): if $(x_1:A_1, \dots, x_n:A_n)\;\mathsf{ctx}$, then $x_1:A_1, \dots, x_n:A_n \vdash x_k : A_k$ for each $1 \le k \le n$.
- *Equivalence*: if $\Gamma \vdash a : A$, then $\Gamma \vdash a \equiv a : A$; if $\Gamma \vdash a \equiv b : A$, then $\Gamma \vdash b \equiv a : A$; if $\Gamma \vdash a \equiv b : A$ and $\Gamma \vdash b \equiv c : A$, then $\Gamma \vdash a \equiv c : A$.
- *Conversion*: if $\Gamma \vdash a : A$ and $\Gamma \vdash A \equiv B : \mathcal{U}_i$, then $\Gamma \vdash a : B$; if $\Gamma \vdash a \equiv b : A$ and $\Gamma \vdash A \equiv B : \mathcal{U}_i$, then $\Gamma \vdash a \equiv b : B$.
- *Congruence*: the [congruence rules](explicit-congruence-rules.md) asserting that each type former and term former preserves judgmental equality in each of its arguments.

**Cumulative universe rules** (Appendix A.2.3, p. 436). For every external natural number $i \in \mathbb{N}$:

- *Universe introduction* (U-INTRO): if $\Gamma\;\mathsf{ctx}$, then $\Gamma \vdash \mathcal{U}_i : \mathcal{U}_{i+1}$.
- *Universe cumulativity* (U-CUMUL): if $\Gamma \vdash A : \mathcal{U}_i$, then $\Gamma \vdash A : \mathcal{U}_{i+1}$.

Universes are formulated à la Russell: there is no separate type-formation judgment or decoding operation; $A$ is a type in context $\Gamma$ when $\Gamma \vdash A : \mathcal{U}_i$ for some $i \in \mathbb{N}$, and two types $A$ and $B$ are judgmentally equal in $\Gamma$ when $\Gamma \vdash A \equiv B : \mathcal{U}_i$ (A.2.1, p. 434; A.2.3, p. 436; Appendix A, Notes, p. 443).

**Type-former rules of the fragment.** Each type former is specified by formation, introduction, elimination, computation, and optional uniqueness rules (A.2.4, p. 436). For an arbitrary context $\Gamma$:

- *Dependent function types ($\Pi$)* (Appendix A.2.4, pp. 436–437):
  - (Π-FORM) if $\Gamma \vdash A : \mathcal{U}_i$ and $\Gamma, x:A \vdash B : \mathcal{U}_i$, then $\Gamma \vdash \prod_{(x:A)} B : \mathcal{U}_i$;
  - (Π-INTRO) if $\Gamma, x:A \vdash b : B$, then $\Gamma \vdash \lambda(x:A).\, b : \prod_{(x:A)} B$;
  - (Π-ELIM) if $\Gamma \vdash f : \prod_{(x:A)} B$ and $\Gamma \vdash a : A$, then $\Gamma \vdash f(a) : B[a/x]$;
  - (Π-COMP) if $\Gamma, x:A \vdash b : B$ and $\Gamma \vdash a : A$, then $\Gamma \vdash (\lambda(x:A).\, b)(a) \equiv b[a/x] : B[a/x]$;
  - (Π-UNIQ) if $\Gamma \vdash f : \prod_{(x:A)} B$, then $\Gamma \vdash f \equiv (\lambda x.\, f(x)) : \prod_{(x:A)} B$, where $\lambda x.\, f(x)$ abbreviates $\lambda(x:A).\, f(x)$ with $x$ not free in $f$.
- *Dependent pair types ($\Sigma$)* (Appendix A.2.5, p. 437):
  - (Σ-FORM) if $\Gamma \vdash A : \mathcal{U}_i$ and $\Gamma, x:A \vdash B : \mathcal{U}_i$, then $\Gamma \vdash \sum_{(x:A)} B : \mathcal{U}_i$;
  - (Σ-INTRO) if $\Gamma, x:A \vdash B : \mathcal{U}_i$, $\Gamma \vdash a : A$, and $\Gamma \vdash b : B[a/x]$, then $\Gamma \vdash (a, b) : \sum_{(x:A)} B$;
  - (Σ-ELIM) if $\Gamma, z:\sum_{(x:A)} B \vdash C : \mathcal{U}_i$, $\Gamma, x:A, y:B \vdash g : C[(x, y)/z]$, and $\Gamma \vdash p : \sum_{(x:A)} B$, then $\Gamma \vdash \mathsf{ind}_{\sum_{(x:A)} B}(z.\, C,\, x.y.\, g,\, p) : C[p/z]$;
  - (Σ-COMP) if $\Gamma, z:\sum_{(x:A)} B \vdash C : \mathcal{U}_i$, $\Gamma, x:A, y:B \vdash g : C[(x, y)/z]$, $\Gamma \vdash a : A$, and $\Gamma \vdash b : B[a/x]$, then $\Gamma \vdash \mathsf{ind}_{\sum_{(x:A)} B}(z.\, C,\, x.y.\, g,\, (a, b)) \equiv g[a, b / x, y] : C[(a, b)/z]$.
- *Identity types ($=$)* (Appendix A.2.10, p. 439):
  - (=-FORM) if $\Gamma \vdash A : \mathcal{U}_i$, $\Gamma \vdash a : A$, and $\Gamma \vdash b : A$, then $\Gamma \vdash a =_A b : \mathcal{U}_i$;
  - (=-INTRO) if $\Gamma \vdash A : \mathcal{U}_i$ and $\Gamma \vdash a : A$, then $\Gamma \vdash \mathsf{refl}_a : a =_A a$;
  - (=-ELIM) if $\Gamma, x:A, y:A, p:x =_A y \vdash C : \mathcal{U}_i$, $\Gamma, z:A \vdash c : C[z, z, \mathsf{refl}_z / x, y, p]$, $\Gamma \vdash a : A$, $\Gamma \vdash b : A$, and $\Gamma \vdash p' : a =_A b$, then $\Gamma \vdash \mathsf{ind}_{=_A}(x.y.p.\, C,\, z.\, c,\, a,\, b,\, p') : C[a, b, p' / x, y, p]$;
  - (=-COMP) if $\Gamma, x:A, y:A, p:x =_A y \vdash C : \mathcal{U}_i$, $\Gamma, z:A \vdash c : C[z, z, \mathsf{refl}_z / x, y, p]$, and $\Gamma \vdash a : A$, then $\Gamma \vdash \mathsf{ind}_{=_A}(x.y.p.\, C,\, z.\, c,\, a,\, a,\, \mathsf{refl}_a) \equiv c[a/z] : C[a, a, \mathsf{refl}_a / x, y, p]$.

**Scope of the fragment.** The only uniqueness principle postulated is Π-UNIQ; no judgmental uniqueness rule is postulated for dependent pair types or identity types, nor is equality reflection (extensional type theory) or a rule forcing every inhabitant of an identity type to be reflexivity (Remark 1.12.1, p. 51; Chapter 1, Notes, p. 54; A.2.5, p. 437; A.2.10, p. 439). Judgmental equality is a metatheoretic judgment generated by the inference rules, distinct from propositional equality $a =_A b$, which is an object-language type inhabited via typing judgments (Remark 1.12.2, p. 54). Coproducts, empty, unit, and natural-number types (A.2.6–A.2.9, pp. 438–439), other inductive types (A.2.9, p. 439), defined constants (A.2.11, p. 440), higher inductive types (A.3.2, p. 441), and the axioms of function extensionality and univalence (A.3.1, pp. 440–441) are outside this fragment.

## Depends on

- [Raw syntax and capture-avoiding substitution for intensional type theory](intensional-type-theory-syntax-and-substitution.md)
- [Explicit congruence rules for intensional type theory](explicit-congruence-rules.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: Remark 1.12.1 (p. 51: non-reflexivity paths not prohibited by path induction), Remark 1.12.2 and Chapter 1, Notes (p. 54: judgmental versus propositional equality and intensional versus extensional Martin-Löf type theory), Appendix A, Preliminaries (p. 428), A.2 (pp. 433–434: the three judgment forms, inference rules, and derivations), A.2.1 (p. 434: ctx-EMP and ctx-EXT), A.2.2 (p. 435: Vble, equivalence, conversion, and congruence), A.2.3 (p. 436: U-INTRO and U-CUMUL), A.2.4 (pp. 436–437: the five kinds of rule and Π-FORM, Π-INTRO, Π-ELIM, Π-COMP, Π-UNIQ), A.2.5 (p. 437: Σ-FORM, Σ-INTRO, Σ-ELIM, Σ-COMP, and absence of judgmental uniqueness), A.2.6–A.2.9 (pp. 438–439: excluded type formers and remark on other inductive types), A.2.10 (p. 439: =-FORM, =-INTRO, =-ELIM, =-COMP), A.2.11 (p. 440), A.3 (pp. 440–441: excluded axioms and higher inductive types), and Appendix A, Notes (p. 443: universes à la Russell).
- The [list of congruence rules](explicit-congruence-rules.md) is a completion fixed in this folder and is not printed in the book. Appendix A.2.2 (p. 435) states the congruence principle, prints only the rule Π-INTRO-EQ, with one annotation on both sides, and omits the others. The varying annotations and the typing premises of the other rules are a choice of the linked page. For the two annotated eliminators $\mathsf{ind}_{\sum_{(x:A)} B}$ and $\mathsf{ind}_{=_A}$ no comparison with rules that keep the annotation fixed is made in this folder.
