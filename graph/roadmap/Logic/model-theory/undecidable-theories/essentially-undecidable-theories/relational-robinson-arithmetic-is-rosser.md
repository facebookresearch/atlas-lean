# Relational Robinson arithmetic is a consistent Rosser theory over a weak substructural logic

The relational variant of Robinson's theory R proves every true $\Sigma_1$ instance and strongly separates every pair of disjoint recursively enumerable sets, using only the rules of a weak predicate logic.

Let $\mathrm L_0$ be the propositional logic in the language $\to, \wedge, \vee, \bot$ (with $\neg\varphi = \varphi \to \bot$ and $\varphi \leftrightarrow \psi = (\varphi \to \psi) \wedge (\psi \to \varphi)$) given by the Hilbert system with the axioms $\varphi \to \varphi$, $\varphi \wedge \psi \to \varphi$, $\varphi \wedge \psi \to \psi$, $\varphi \to \varphi \vee \psi$, $\psi \to \varphi \vee \psi$ and the rules (premises before $\rhd$) weakening $\varphi \rhd \psi \to \varphi$, modus ponens $\varphi, \varphi \to \psi \rhd \psi$, assertion $\varphi \rhd (\varphi \to \psi) \to \psi$, transitivity $\varphi \to \psi, \psi \to \chi \rhd \varphi \to \chi$, De Morgan $\neg\varphi \vee \neg\psi \rhd \neg(\varphi \wedge \psi)$, $\chi \to \varphi, \chi \to \psi \rhd \chi \to \varphi \wedge \psi$ and $\varphi \to \chi, \psi \to \chi \rhd \varphi \vee \psi \to \chi$. Let $\mathrm{QL}_0$ be its first-order extension over the language with $0$, successor $S$, binary predicates $=$ and $\le$ and ternary predicates $A$ and $M$: the substitution instances of the axioms and rules of $\mathrm L_0$ together with $(\forall x)\varphi(x) \to \varphi(t)$, $\varphi(t) \to (\exists x)\varphi(x)$, $\chi \to \psi \rhd \chi \to (\forall x)\psi$ and $\psi \to \chi \rhd (\exists x)\psi \to \chi$ (for $t$ substitutable for $x$ and $x$ not free in $\chi$), and the equality axioms $x = x$, $x = y \to y = x$, $x = y \to (y = z \to x = z)$, $x = y \to t(x) = t(y)$ and $x = y \to (\varphi(x) \to \varphi(y))$. Write $\overline n$ for the numeral $S \cdots S(0)$ with $n$ occurrences of $S$. Let $\mathrm R^\sim$ be the theory with the following axioms, for all natural numbers $m, n$ and a variable $x$, where in the first two $m + n$ and $m \cdot n$ stand for the numerals of the sum and the product, and the third is for $m \neq n$:

$$
A(\overline m, \overline n, x) \leftrightarrow \overline{m + n} = x, \quad M(\overline m, \overline n, x) \leftrightarrow \overline{m \cdot n} = x, \quad \overline m \neq \overline n, \quad x \le \overline n \leftrightarrow \bigvee_{k \le n} x = \overline k, \quad x \le \overline n \vee \overline n \le x, \quad x \le \overline n \vee \neg(x \le \overline n).
$$

A theory is *consistent* in a logic if it proves no $\Sigma_1$-formula together with its negation ($\Sigma_1$-consistency, Section 2 of the source), and *essentially undecidable* in that logic if it is consistent and every consistent theory extending it in that logic is undecidable (Definition 2.2).

**Lemma (Badia, Cintula, Hájek and Tedder).** $\mathrm R^\sim$ is consistent in $\mathrm{QL}_0$, and it is Rosser in $\mathrm{QL}_0$: for each pair of disjoint recursively enumerable sets $A, B \subseteq \mathbb N$ there is a $\Sigma_1$-formula $\varphi(x)$ such that $n \in A$ implies $\mathrm R^\sim \vdash \varphi(\overline n)$ and $n \in B$ implies $\mathrm R^\sim \vdash \neg\varphi(\overline n)$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof sketch

Consistency follows from soundness in the standard model of the natural numbers. Every true numerical instance of a $\Sigma_1$-formula is provable in $\mathrm R^\sim$ ($\Sigma_1$-completeness, Theorem 4.8 of the source). Every classical bounded formula is equivalent in the standard model to a bounded formula of the relational language, so disjoint recursively enumerable sets are $A = \{n \mid \mathbb N \models \exists v\, \alpha(n, v)\}$ and $B = \{n \mid \mathbb N \models \exists v\, \beta(n, v)\}$ with bounded $\alpha, \beta$. With $\psi(x, v) = \neg(\neg\alpha(x, v) \vee (\exists u \le v)\beta(x, u))$, the formula $\varphi(x) = (\exists v)\psi(x, v)$ is provable for $n \in A$ by $\Sigma_1$-completeness, and its negation is provable for $n \in B$ from the provable numerical facts about the witness for $B$ (Lemma 4.9).

## Sources

- G. Badia, P. Cintula, P. Hájek and A. Tedder, "How Much Propositional Logic Suffices for Rosser's Essential Undecidability Theorem?", *The Review of Symbolic Logic* 15(2):487–504, 2022 (published online 2020), <https://doi.org/10.1017/S175502032000012X>; numbers from arXiv:2006.12275v1, <https://arxiv.org/abs/2006.12275v1>: Sections 3 and 4, Theorem 4.8 and Lemma 4.9 with their proofs.
