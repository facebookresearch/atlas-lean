# Heyting arithmetic

*Heyting arithmetic* HA, here in its expansion by primitive recursive function symbols, is the first-order theory given by the closed axioms below together with intuitionistic natural deduction with equality.

**Language.** The function symbols are those of the language of arithmetic, $0$, $S$, $+$ and $\cdot$, together with one $n$-ary function symbol $\langle c\rangle$ for each $n$-ary [primitive recursive presentation](prcode.md) $c$: a syntax tree built from zero, the successor, the projections, composition and primitive recursion. Different presentations of the same function are different symbols. There are no relation symbols. Formulas are built from $\bot$ and equations $s = t$ between terms with $\to$, $\wedge$, $\vee$, $\forall$ and $\exists$, each a primitive connective; $\neg\varphi$ abbreviates $\varphi \to \bot$.

**Axioms.**

- The axioms of [Peano arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md), carried over formula by formula by the [map from Mathlib's formulas](from-pa.md). Those formulas are built from $\bot$, equations, $\to$ and $\forall$ only, so the negations, conjunctions, disjunctions and existential quantifiers written in them become the classical abbreviations $\varphi \to \bot$, $\neg(\varphi \to \neg\psi)$, $\neg\varphi \to \psi$ and $\neg\forall x\,\neg\varphi$, not the intuitionistic $\wedge$, $\vee$ and $\exists$.
- For every formula $\varphi$ of the language of arithmetic, the [induction formula](induction-formula.md) $\varphi(0) \to \forall x\,(\varphi(x) \to \varphi(Sx)) \to \forall x\,\varphi(x)$, universally closed over its other free variables.
- The [predecessor axiom](predecessor-axiom.md) $\forall x\,(x = 0 \vee \exists y\, x = Sy)$, with the intuitionistic $\vee$ and $\exists$.
- For every formula $\varphi$ of the expanded language, the induction formula for $\varphi$, universally closed over its other free variables.
- The [defining equations](defining-equation.md) of the symbols $\langle c\rangle$, each universally closed: $\langle \mathrm{zero}\rangle = 0$, $\langle \mathrm{succ}\rangle(x) = Sx$, $\langle \mathrm{get}\ i\rangle(\vec x) = x_i$, $\langle \mathrm{comp}\ f\ g\rangle(\vec x) = \langle f\rangle(\langle g_0\rangle(\vec x), \dots, \langle g_{n-1}\rangle(\vec x))$, $\langle \mathrm{prec}\ f\ g\rangle(0, \vec x) = \langle f\rangle(\vec x)$ and $\langle \mathrm{prec}\ f\ g\rangle(Sy, \vec x) = \langle g\rangle(y, \langle \mathrm{prec}\ f\ g\rangle(y, \vec x), \vec x)$.

**Derivability.** [Intuitionistic natural deduction with equality](iderivable.md) derives sequents $\Gamma \vdash \varphi$ with the assumption rule, the use of any axiom in any context, ex falso ($\Gamma \vdash \bot$ gives $\Gamma \vdash \varphi$), introduction and elimination rules for $\to$, $\wedge$ and $\vee$,
($\forall$I) from $\Gamma \vdash \varphi$ infer $\Gamma \vdash \forall x\, \varphi$ if $x$ is not free in $\Gamma$, ($\forall$E) from $\Gamma \vdash \forall x\, \varphi$ infer $\Gamma \vdash \varphi[t/x]$,
($\exists$I) from $\Gamma \vdash \varphi[t/x]$ infer $\Gamma \vdash \exists x\, \varphi$, ($\exists$E) from $\Gamma \vdash \exists x\, \varphi$ and $\Gamma, \varphi \vdash \psi$ infer $\Gamma \vdash \psi$ if $x$ is not
free in $\Gamma$ or $\psi$, and the equality axioms $t = t$ and $s = t \wedge \varphi[s/x] \to \varphi[t/x]$; there is no reductio ad absurdum, so $\varphi \vee \neg\varphi$ and $\neg\neg\varphi \to \varphi$
are not axioms. HA proves a sentence $\varphi$ when $\vdash \varphi$ is derivable from no hypotheses.

## Remarks

Adding these function symbols with their defining equations is a conservative
extension, so it is a technical convenience.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Section 11.4, the definition of HA.
