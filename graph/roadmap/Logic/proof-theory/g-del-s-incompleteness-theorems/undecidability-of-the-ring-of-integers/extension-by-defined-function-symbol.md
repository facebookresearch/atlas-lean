# Extension by definition of a function symbol preserves provability and definability

Let $L$ be a first-order language with equality, with formulas built from atomic formulas using $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$ (taking $\wedge$, $\vee$, $\leftrightarrow$ and $\exists$ as the usual classical abbreviations). Let $T$ be a [consistent](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) theory (set of sentences) in $L$, let $n \ge 1$ be a natural number, and let $\psi_f(x_1, \dots, x_n, y)$ be an $L$-formula whose free variables are among the distinct variables $x_1, \dots, x_n, y$ such that $T$ [proves](../../../first-order-logic/first-order-natural-deduction/provable.md)

$$\forall x_1 \cdots \forall x_n\,\exists! y\,\psi_f(x_1, \dots, x_n, y),$$

where $\exists! y\,\psi_f(x_1, \dots, x_n, y)$ abbreviates $\exists y\,\bigl(\psi_f(x_1, \dots, x_n, y) \wedge \forall z\,(\psi_f(x_1, \dots, x_n, z) \to z = y)\bigr)$ for a variable $z$ distinct from $x_1, \dots, x_n, y$ and not occurring in $\psi_f$. Let $f$ be an $n$-ary function symbol not in $L$, put $L^* = L \cup \{f\}$, and let $T^* = T \cup \{\vartheta_f\}$, where $\vartheta_f$ is the defining axiom

$$\forall x_1 \cdots \forall x_n \forall y\,\bigl(f(x_1, \dots, x_n) = y \leftrightarrow \psi_f(x_1, \dots, x_n, y)\bigr).$$

**Lemma.**

1. Every nonempty model $\mathcal{A}$ of $T$ expands uniquely to a model $\mathcal{A}^*$ of $T^*$, with $f^{\mathcal{A}^*}(a_1, \dots, a_n)$ equal to the unique element $b \in |\mathcal{A}|$ such that $\psi_f$ holds in $\mathcal{A}$ under any variable assignment mapping $x_i$ to $a_i$ ($1 \le i \le n$) and $y$ to $b$.
2. For every $L^*$-formula $\varphi$, there is an $L$-formula $\tilde{\varphi}$ whose free variables are among those of $\varphi$, with $\tilde{\varphi} = \varphi$ whenever $f$ does not occur in $\varphi$, such that $T^* \vdash \varphi \leftrightarrow \tilde{\varphi}$, and whenever $T^* \vdash \varphi$ then $T \vdash \tilde{\varphi}$. In particular, $T^*$ is conservative over $T$: for every $L$-sentence $\sigma$, $T^* \vdash \sigma$ if and only if $T \vdash \sigma$.
3. For every nonempty model $\mathcal{A}$ of $T$, every $k \in \mathbb{N}$ and every relation $S \subseteq |\mathcal{A}|^k$, $S$ is $0$-definable in $\mathcal{A}$ if and only if $S$ is $0$-definable in $\mathcal{A}^*$: there is an $L$-formula $\chi(y_1, \dots, y_k)$ (with free variables among the distinct variables $y_1, \dots, y_k$) defining $S$ in $\mathcal{A}$ if and only if there is an $L^*$-formula defining $S$ in $\mathcal{A}^*$ (for $k = 0$, $\chi$ is a sentence and the unique empty tuple belongs to $S$ iff $\chi$ holds in the structure).

## Remarks

The source's claims beyond the statement above. Halbeisen and Krapf state Theorem 6.2 in a syntax with primitive symbols $\neg$, $\wedge$ and $\exists$, require the free variables of $\psi_f$ to be exactly $\{v_1, \dots, v_n, y\}$, and record that the translation $\varphi \mapsto \tilde{\varphi}$ is given by an effective algorithm that leaves formulas without $f$ unchanged and commutes with $\neg$, $\wedge$ and $\exists$ (pp. 71–73 of the ETH lecture notes); they treat $0$-ary function symbols (constants) by the same method in Fact 6.3 (pp. 73–74). Van den Dries writes the defining axiom as $\forall x_1 \cdots \forall x_m\,\varphi(x_1, \dots, x_m, f_\varphi(x_1, \dots, x_m))$, which is equivalent under $\forall x_1 \cdots \forall x_m \exists! y\,\varphi(x_1, \dots, x_m, y)$ to the biconditional form above, states that Proposition 4.5.2 carries over to function symbols (including definability with parameters), and leaves the proof as an exercise (Section 4.5, p. 71, and Exercise (1), p. 73). The page uses $\{\neg, \to, \forall\}$ as primitive connectives and quantifiers and allows free variables of $\psi_f$ to be a subset of $\{x_1, \dots, x_n, y\}$ (van den Dries, Section 2.5, p. 31).

## Depends on

- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [Soundness and completeness for arbitrary languages](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models-general.md)

## Sources

- Lorenz Halbeisen and Regula Krapf, *Gödel's Theorems and Zermelo's Axioms: A Firm Foundation of Mathematics*, Birkhäuser, Basel, 2020 (not read; unverified); read in Lorenz Halbeisen's ETH Zürich lecture notes, Chapter 6 (file dated 2019-10-29), <https://people.math.ethz.ch/~halorenz/4students/LogikGT/Ch06.pdf>: Theorem 6.2 and its proof, pp. 71–73; Fact 6.3, pp. 73–74.
- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 4.5, definition of extension by a definition of a function symbol and remark, p. 71, and Exercise (1), p. 73; Section 2.5, pp. 31–32.
