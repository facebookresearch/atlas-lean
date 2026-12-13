# If a semigroup equation is derivable from finitely many others, Maddux’s equation holds in every diagonal-free cylindric algebra

Let $n \ge 3$, $k, m \in \mathbb{N}$ and $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$, as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md). If $r \approx s$ is derivable from $p_0 \approx q_0, \dots, p_m \approx q_m$ using the associative law, then [Maddux's equation](maddux-equation-of-semigroup-relations.md) $\mu_n(\bar p, \bar q, r, s)$ holds in every $n$-dimensional [diagonal-free cylindric algebra](diagonal-free-cylindric-algebras.md).

Here an equation holds in an algebra when its two sides take the same value under every assignment of elements of the algebra to the variables.

## Remarks

The source states: "Suppose (W0) holds. We shall prove (R) under the assumption $\mathrm{RCA}_\alpha \subseteq K \subseteq \mathrm{CA}_\alpha$ and indicate the changes needed for the case $\mathrm{RDf}_\alpha \subseteq K \subseteq \mathrm{Df}_\alpha$. Since $K$ is a variety, it suffices to show that the equation in (R) holds in every subdirectly irreducible algebra in $K$. However, every subdirectly irreducible $\mathrm{CA}_\alpha$ is simple since $\alpha$ is finite [4, 2.4.43], so we need only show the equation in (R) holds in every simple $\mathrm{CA}_\alpha$." (p. 313). The argument ends: "If $u \approx v$ is derivable from $p_0 \approx q_0, \dots, p_m \approx q_m$ using the associative law, then $\langle u, v\rangle \in E$ since $E$ has properties (A0)–(A2). In particular, $\langle r, s\rangle \in E$ by (W0). It follows that $h(t(r) ; c_1 v_{n+1}) = ht(r) ; c_1 h(v_{n+1}) = ht(s) ; c_1 h(v_{n+1}) = h(t(s) ; c_1 v_{n+1})$, so $h[(t(r) ; c_1 v_{n+1}) \oplus (t(s) ; c_1 v_{n+1})] = 0$, which was to be shown." (p. 314), where "$E = \{\langle u, v\rangle : u, v \in T_n$ and $ht(u) ; c_1 x = ht(v) ; c_1 x$ for every $x \in A\}$" (p. 314). Its first step uses: "Now we need two facts: for any $x, y \in A$, $x \neq y$ iff $0 \neq x \oplus y$ and $0 \neq x$ iff $1 = c_{(\alpha)} x$. The first is familiar from Boolean algebra and the second holds in every simple $\mathrm{CA}_\alpha$ [4, 2.3.14]." (p. 313), where $u \oplus v$ abbreviates $-u \cdot v + u \cdot -v$ (p. 313). Of the diagonal-free case it states: "Diagonal elements are not involved in any other way, so the argument applies when $\mathrm{RDf}_\alpha \subseteq K \subseteq \mathrm{Df}_\alpha$." (p. 314).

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
- [The symmetric difference of two elements is the least element exactly when they are equal](../../../../../Order/lattices-boolean-algebras/symmetric-difference-is-bottom-iff-equal.md)

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 313–314 (the proof that (W0) implies (R), and the diagonal-free case).
