# If a semigroup equation is derivable from finitely many others, Maddux’s equation holds in every diagonal-free cylindric algebra

Let $n \ge 3$, $k, m \in \mathbb{N}$ and $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$, as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md). If $r \approx s$ is derivable from $p_0 \approx q_0, \dots, p_m \approx q_m$ using the associative law, then [Maddux's equation](maddux-equation-of-semigroup-relations.md) $\mu_n(\bar p, \bar q, r, s)$ holds in every $n$-dimensional [diagonal-free cylindric algebra](diagonal-free-cylindric-algebras.md).

Here an equation holds in an algebra when its two sides take the same value under every assignment of elements of the algebra to the variables.

## Remarks

The source's claims beyond the statement above. Maddux proves that (W0) implies (R) for the varieties $K$ with $\mathrm{RCA}_\alpha \subseteq K \subseteq \mathrm{CA}_\alpha$ and then indicates what changes for the diagonal-free case. As $K$ is a variety, it is enough to check the equation of (R) in the subdirectly irreducible members of $K$, and these are simple since $\alpha$ is finite (Henkin, Monk and Tarski, 2.4.43). The first step uses that $x \neq y$ exactly when $x \oplus y \neq 0$, a Boolean fact, and that $x \neq 0$ exactly when $c_{(\alpha)} x = 1$ in a simple $\mathrm{CA}_\alpha$ (Henkin, Monk and Tarski, 2.3.14), where $u \oplus v$ abbreviates $-u \cdot v + u \cdot -v$ (p. 313). The argument ends with the set $E$ of the pairs $(u, v)$ of terms of $T_n$ such that $ht(u) ; c_1 x = ht(v) ; c_1 x$ for every $x \in A$: since $E$ has the properties (A0)–(A2), it contains every pair derivable from the given equations, and so $(r, s)$ by (W0), which yields $h[(t(r) ; c_1 v_{n+1}) \oplus (t(s) ; c_1 v_{n+1})] = 0$ (p. 314). Since the diagonal elements enter nowhere else, the same argument covers $\mathrm{RDf}_\alpha \subseteq K \subseteq \mathrm{Df}_\alpha$ (p. 314). In Maddux's notation $\alpha$ is the dimension and $n$ the page's $k$.

## Depends on

- [Maddux’s equation of a finite set of semigroup equations](maddux-equation-of-semigroup-relations.md)
- [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md)
- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)

## Proof depends on

- [Every member of a variety is a subdirect product of subdirectly irreducible members](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-representation-in-a-variety.md)
- [Identities are preserved by isomorphic copies, subalgebras, homomorphic images and direct products](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/identities-are-preserved-by-class-operators.md)
- [Subdirectly irreducible diagonal-free cylindric algebras of dimension n ≥ 3 are simple](subdirectly-irreducible-df-algebras-are-simple.md)
- [In a simple diagonal-free cylindric algebra, all cylindrifications together send each nonzero element to 1](cylindrifications-in-simple-df-algebras.md)
- [Maddux’s composition identities in diagonal-free cylindric algebras](maddux-composition-lemma.md)
- [The symmetric difference of two elements is the least element exactly when they are equal](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/symmetric-difference-is-bottom-iff-equal.md)

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 313–314 (the proof that (W0) implies (R), and the diagonal-free case).
