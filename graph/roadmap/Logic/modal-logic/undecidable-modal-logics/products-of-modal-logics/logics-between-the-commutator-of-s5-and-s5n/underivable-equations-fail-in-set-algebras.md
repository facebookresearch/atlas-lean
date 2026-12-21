# If an assignment into a semigroup satisfies finitely many semigroup equations but not another, Maddux’s equation fails in a full set algebra

Let $n \ge 3$, $k, m \in \mathbb{N}$ and $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$, as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md). Suppose that $h$ is an assignment of elements of a semigroup $(S, ;)$ to the variables $v_0, \dots, v_k$ with $h(p_i) = h(q_i)$ for every $i \le m$ and $h(r) \neq h(s)$. Let $S' = S$ if $(S, ;)$ has an identity element, and $S' = S \cup \{e\}$ for some $e \notin S$ otherwise. Then [Maddux's equation](maddux-equation-of-semigroup-relations.md) $\mu_n(\bar p, \bar q, r, s)$ fails in the [full diagonal-free cylindric set algebra](representable-diagonal-free-cylindric-algebras.md) on $S'^n = S' \times \cdots \times S'$.

Here $h(u)$ is the value of a term $u \in T_k$ under $h$, with $;$ read as the operation of $S$; a semigroup is a set with an associative binary operation, as on [Semigroup presentations and the word problem](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md); and an equation fails in an algebra when some assignment of elements to its variables gives its two sides different values.

## Remarks

The source's claims beyond the statement above. Maddux proves that the failure of (W1) gives the failure of (R). Given an assignment $h$ into a semigroup $(S, ;)$ that satisfies the equations $p_i \approx q_i$ but not $r \approx s$, he first arranges an identity element $e$: if $S$ has none, he adjoins a new element $e$ and extends the operation so that $e$ acts as an identity (p. 314). He then assigns to the variables the sets $f(v_i) = \{x \in {}^\alpha S : x_1 = x_0 ; h(v_i)\}$ for $i \le n$, $f(v_{n+1}) = \{x \in {}^\alpha S : x_0 = h(r)\}$, $f(v_{n+2}) = D_{12}$ and $f(v_{n+3}) = D_{02}$, the diagonals given by $x_1 = x_2$ and by $x_0 = x_2$, proves by induction the claim (S) that $ft(u) = \{x \in {}^\alpha S : x_1 = x_0 ; h(u)\}$ for every $u \in T_n$, and shows that each $x \in {}^\alpha S$ with $x_0 = e$ lies in $f(t(r) ; c_1 v_{n+1})$ but not in $f(t(s) ; c_1 v_{n+1})$, because $h(r) = e ; h(r)$ and $h(r) \neq h(s) = e ; h(s)$. So $(t(r) ; c_1 v_{n+1}) \oplus (t(s) ; c_1 v_{n+1})$ takes a nonempty value under $f$, and the equation of (R) fails in $\mathfrak{C}$ and in its diagonal-free part $\mathfrak{D}$, the algebra of all subsets of ${}^\alpha S$ (p. 315). In Maddux's notation $\alpha$ is the dimension and $n$ the page's $k$.

## Depends on

- [Maddux’s equation of a finite set of semigroup equations](maddux-equation-of-semigroup-relations.md)
- [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md)
- [Representable diagonal-free cylindric algebras](representable-diagonal-free-cylindric-algebras.md)
- [Semigroup presentations and the word problem](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Proof depends on

None.

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 314–315 (the proof that the failure of (W1) gives the failure of (R)).
