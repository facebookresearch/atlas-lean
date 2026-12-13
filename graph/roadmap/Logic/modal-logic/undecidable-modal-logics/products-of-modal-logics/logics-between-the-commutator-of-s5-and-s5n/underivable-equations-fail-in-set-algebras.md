# If an assignment into a semigroup satisfies finitely many semigroup equations but not another, Maddux’s equation fails in a full set algebra

Let $n \ge 3$, $k, m \in \mathbb{N}$ and $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$, as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md). Suppose that $h$ is an assignment of elements of a semigroup $(S, ;)$ to the variables $v_0, \dots, v_k$ with $h(p_i) = h(q_i)$ for every $i \le m$ and $h(r) \neq h(s)$. Let $S' = S$ if $(S, ;)$ has an identity element, and $S' = S \cup \{e\}$ for some $e \notin S$ otherwise. Then [Maddux's equation](maddux-equation-of-semigroup-relations.md) $\mu_n(\bar p, \bar q, r, s)$ fails in the [full diagonal-free cylindric set algebra](representable-diagonal-free-cylindric-algebras.md) on $S'^n = S' \times \cdots \times S'$.

Here $h(u)$ is the value of a term $u \in T_k$ under $h$, with $;$ read as the operation of $S$; a semigroup is a set with an associative binary operation, as on [Semigroup presentations and the word problem](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md); and an equation fails in an algebra when some assignment of elements to its variables gives its two sides different values.

## Remarks

The source states: "Next we show that if (W1) is false, then so is (R). Suppose there is an assignment $h$ of the variables $v_0, \dots, v_n$ to elements of a semigroup $\langle S, ;\rangle$, such that $h$ satisfies $p_0 \approx q_0, \dots, p_m \approx q_m$, but $h$ does not satisfy $r \approx s$. We may assume $\langle S, ;\rangle$ has an identity element $e$. (If it did not, then choose some $e \notin S$ and consider $h$ as an assignment to the semigroup $\langle S \cup \{e\}, ;'\rangle$, where $x ;' y = x ; y$ whenever $x, y \in S$ and $x ;' e = e ;' x = x$ for every $x \in S \cup \{e\}$.)" (p. 314), followed by the assignment "$f(v_i) = \{x \in {}^\alpha S : x_1 = x_0 ; h(v_i)\}$ for every $i \le n$. $f(v_{n+1}) = \{x \in {}^\alpha S : x_0 = h(r)\}$. $f(v_{n+2}) = D_{12} = \{x \in {}^\alpha S : x_1 = x_2\}$. $f(v_{n+3}) = D_{02} = \{x \in {}^\alpha S : x_0 = x_2\}$." (p. 315), the claim "(S) $ft(u) = \{x \in {}^\alpha S : x_1 = x_0 ; h(u)\}$ for every $u \in T_n$." proved by induction, and: "Choose any $x \in {}^\alpha S$ such that $x_0 = e$. Then $x \in f(t(r) ; c_1 v_{n+1})$ since $h(r) = e ; h(r) = x_0 ; h(r)$, but $x \notin f(t(s) ; c_1 v_{n+1})$ since $h(r) \neq h(s) = x_0 ; h(s)$. Therefore $f((t(r) ; c_1 v_{n+1}) \oplus (t(s) ; c_1 v_{n+1})) \neq \varnothing$ and the equation in (R) fails in both $\mathfrak{C}$ and $\mathfrak{D}$." (p. 315), where $\mathfrak{D} = \langle \mathrm{Sb}({}^\alpha S), \cup, \cap, \sim, \varnothing, {}^\alpha S, C_\kappa\rangle_{\kappa < \alpha}$ (p. 315).

## Depends on

- [Maddux’s equation of a finite set of semigroup equations](maddux-equation-of-semigroup-relations.md)
- [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md)
- [Representable diagonal-free cylindric algebras](representable-diagonal-free-cylindric-algebras.md)
- [Semigroup presentations and the word problem](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Proof depends on

None.

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 314–315 (the proof that the failure of (W1) gives the failure of (R)).
