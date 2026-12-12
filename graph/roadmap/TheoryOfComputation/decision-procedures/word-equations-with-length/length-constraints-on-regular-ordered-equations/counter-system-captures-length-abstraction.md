# Counter systems capture length abstractions of quadratic equations

The length vectors of the solutions of a quadratic word equation are exactly the initial counter values from which the counter system of the equation can reach the trivial equation.

Let $E$ be a quadratic word equation over a finite alphabet $A$ of constants, with variables $V = \{x_1, \dots, x_k\}$, and let $\mathcal C(E)$ be its [counter system](counter-system-of-a-quadratic-word-equation.md). The *length abstraction* of $E$ is

$$\mathrm{LEN}(E) = \{(|\sigma(x_1)|, \dots, |\sigma(x_k)|) : \sigma : V \to A^* \text{ a solution of } E\} \subseteq \mathbb N^V,$$

where solutions may map variables to the empty word. Then

$$\mathrm{LEN}(E) = \{\mathbf v \in \mathbb N^V : (E, \mathbf v) \in \mathrm{pre}^*_{\mathcal C(E)}(\{\varepsilon = \varepsilon\} \times \mathbb N^V)\}.$$

That is, $\mathbf v$ is the length vector of a solution of $E$ if and only if some run of $\mathcal C(E)$ from the configuration $(E, \mathbf v)$ reaches the control state $\varepsilon = \varepsilon$, with any final counter values.

## Depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Length-directed Levi's lemma](../../string-constraints-and-word-equations/levi-of-le.md)

## Expansion

The source derives the theorem from its Proposition 3.3, that Levi's method generates all solutions, which it states follows from the correctness proof of Levi's method for quadratic equations. Proposition 3.3 is stated for the rewriting annotated with an assignment $\sigma$ of words to the variables, each step updating $\sigma$ according to the operation it applies: the annotated equation $E[\sigma]$ rewrites to $\varepsilon = \varepsilon$ with the empty assignment exactly when $\sigma$ is a solution of $E$. The source also shows that $\mathcal C(E)$ terminates from every configuration (its Lemma 4.2).

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 3.3 with Proposition 3.3 (Levi's method generates all solutions), Section 3.4 (length abstraction) and Section 4 with Theorem 4.1 and Lemma 4.2.
