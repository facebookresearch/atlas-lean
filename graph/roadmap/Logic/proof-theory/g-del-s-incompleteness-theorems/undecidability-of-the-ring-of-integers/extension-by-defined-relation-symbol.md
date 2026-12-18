# Extension by definition of a relation symbol preserves provability and definability

Let $L$ be a first-order language with equality, with formulas built from atomic formulas using $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$ (taking $\wedge$, $\vee$, $\leftrightarrow$ and $\exists$ as the usual classical abbreviations). Let $T$ be a [consistent](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) theory (set of sentences) in $L$, let $n \ge 1$ be a natural number, and let $\psi_R(x_1, \dots, x_n)$ be an $L$-formula whose free variables are among the distinct variables $x_1, \dots, x_n$. Let $R$ be an $n$-ary relation symbol not in $L$, put $L^* = L \cup \{R\}$, and let $T^* = T \cup \{\vartheta_R\}$, where $\vartheta_R$ is the defining axiom

$$\forall x_1 \cdots \forall x_n\,\bigl(R(x_1, \dots, x_n) \leftrightarrow \psi_R(x_1, \dots, x_n)\bigr).$$

**Lemma.**

1. Every nonempty model $\mathcal{A}$ of $T$ expands uniquely to a model $\mathcal{A}^*$ of $T^*$, with $R^{\mathcal{A}^*} = \{(a_1, \dots, a_n) \in |\mathcal{A}|^n : \mathcal{A} \models \psi_R(a_1, \dots, a_n)\}$ (where $\mathcal{A} \models \psi_R(a_1, \dots, a_n)$ means that $\psi_R$ holds in $\mathcal{A}$ under any variable assignment mapping $x_i$ to $a_i$ for $1 \le i \le n$).
2. For every $L^*$-formula $\varphi$, there is an $L$-formula $\tilde{\varphi}$ whose free variables are among those of $\varphi$, with $\tilde{\varphi} = \varphi$ whenever $R$ does not occur in $\varphi$, such that $T^*$ [proves](../../../first-order-logic/first-order-natural-deduction/provable.md) $\varphi \leftrightarrow \tilde{\varphi}$, and whenever $T^* \vdash \varphi$ then $T \vdash \tilde{\varphi}$. In particular, $T^*$ is conservative over $T$: for every $L$-sentence $\sigma$, $T^* \vdash \sigma$ if and only if $T \vdash \sigma$.
3. For every nonempty model $\mathcal{A}$ of $T$, every $k \in \mathbb{N}$ and every relation $S \subseteq |\mathcal{A}|^k$, $S$ is $0$-definable in $\mathcal{A}$ if and only if $S$ is $0$-definable in $\mathcal{A}^*$: there is an $L$-formula $\chi(y_1, \dots, y_k)$ (with free variables among the distinct variables $y_1, \dots, y_k$) defining $S$ in $\mathcal{A}$ if and only if there is an $L^*$-formula defining $S$ in $\mathcal{A}^*$ (for $k = 0$, $\chi$ is a sentence and the unique empty tuple belongs to $S$ iff $\chi$ holds in the structure).

## Remarks

The source's claims beyond the statement above. Halbeisen and Krapf state Theorem 6.1 in a syntax with primitive symbols $\neg$, $\wedge$ and $\exists$, require the free variables of $\psi_R$ to be exactly $\{v_1, \dots, v_n\}$, and record that the translation $\varphi \mapsto \tilde{\varphi}$ is given by an effective algorithm that leaves formulas without $R$ unchanged and commutes with $\neg$, $\wedge$ and $\exists$ (pp. 69–71 of the ETH lecture notes). Van den Dries states Proposition 4.5.2 for any arity $m \in \mathbb{N}$ (nullary relations included), without assuming consistency of $T$, and adds that clause 3 holds for definability with parameters as well as for $0$-definability (p. 71). The page uses $\{\neg, \to, \forall\}$ as primitive connectives and quantifiers, since $\wedge$, $\vee$, $\leftrightarrow$ and $\exists$ are definable from them in classical first-order logic, and follows van den Dries in allowing free variables of $\psi_R$ to be a subset of $\{x_1, \dots, x_n\}$ (Section 2.5, p. 31).

## Depends on

- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [Soundness and completeness for arbitrary languages](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models-general.md)

## Sources

- Lorenz Halbeisen and Regula Krapf, *Gödel's Theorems and Zermelo's Axioms: A Firm Foundation of Mathematics*, Birkhäuser, Basel, 2020 (not read; unverified); read in Lorenz Halbeisen's ETH Zürich lecture notes, Chapter 6 (file dated 2019-10-29), <https://people.math.ethz.ch/~halorenz/4students/LogikGT/Ch06.pdf>: Theorem 6.1 and its proof, pp. 69–71.
- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 4.5, definition of extension by a definition for a relation symbol, remark, and Proposition 4.5.2 with its proof, p. 71; Section 2.3, p. 24; Section 2.5, pp. 31–32.
