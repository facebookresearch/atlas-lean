# In a simple diagonal-free cylindric algebra, all cylindrifications together send each nonzero element to 1

Let $n \ge 3$ and let $\mathfrak{A} = (A, +, \cdot, -, 0, 1, c_0, \dots, c_{n-1})$ be a [simple](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/simple-algebras.md) $n$-dimensional [diagonal-free cylindric algebra](diagonal-free-cylindric-algebras.md). Write $c_{(n)} x = c_0 c_1 \cdots c_{n-1} x$. Then, for every $x \in A$,

$$
c_{(n)} x = 1 \quad \text{if and only if} \quad x \neq 0.
$$

## Remarks

Maddux states: "Now we need two facts: for any $x, y \in A$, $x \neq y$ iff $0 \neq x \oplus y$ and $0 \neq x$ iff $1 = c_{(\alpha)} x$. The first is familiar from Boolean algebra and the second holds in every simple $\mathrm{CA}_\alpha$ [4, 2.3.14]." (p. 313), with "If $u, v$ are any terms, then “$c_{(\alpha)} u$”, “$u \oplus v$”, “$u ; v$” and “$u \geq v$” are abbreviations of “$c_0 c_1 \cdots c_{\alpha - 1} u$”, “$-u \cdot v + u \cdot -v$”, “$c_2(c_1(v_{n+2} \cdot c_2 u) \cdot c_0(v_{n+3} \cdot c_2 v))$” and “$u \cdot v \approx v$”, respectively." (p. 313), and: "In the argument above we needed to know that every subdirectly irreducible $\mathrm{CA}_\alpha$ is simple (for finite $\alpha$) and that in every simple $\mathrm{CA}_\alpha$, $c_{(\alpha)} x = 1$ iff $0 \neq x \in A$. $\mathrm{Df}_\alpha$'s also have these properties. The proofs of the relevant theorems in [4] apply to $\mathrm{Df}_\alpha$." (p. 314), where [4] is Henkin, Monk and Tarski, *Cylindric algebras. Part I* (p. 316).

## Depends on

- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)
- [Simple algebras](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/simple-algebras.md)

## Proof depends on

None.

## Expansion

Maddux prints no proof. He cites Henkin, Monk and Tarski, *Cylindric Algebras, Part I* (North-Holland, 1971), 2.3.14 and 2.4.43, says that their proofs apply to $\mathrm{Df}_\alpha$ and that the facts also follow from the results of its §§1.2 and 1.7, and cites P. R. Halmos, "Algebraic logic, I. Monadic Boolean algebras" (*Compositio Mathematica* 12, 1956, pp. 217–249) for $\mathrm{Df}_1$. A good expansion reads one of these proofs and adds a page for each result it uses, such as the correspondence between the [congruences](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md) of a diagonal-free cylindric algebra and its ideals closed under every cylindrification, and lists them under `## Proof depends on`.

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 313 (the abbreviation $c_{(\alpha)}$ and the two facts) and p. 314 (the diagonal-free case).
