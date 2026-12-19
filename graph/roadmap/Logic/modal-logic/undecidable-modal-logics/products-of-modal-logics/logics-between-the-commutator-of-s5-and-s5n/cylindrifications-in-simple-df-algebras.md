# In a simple diagonal-free cylindric algebra, all cylindrifications together send each nonzero element to 1

Let $n \ge 3$ and let $\mathfrak{A} = (A, +, \cdot, -, 0, 1, c_0, \dots, c_{n-1})$ be a [simple](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/simple-algebras.md) $n$-dimensional [diagonal-free cylindric algebra](diagonal-free-cylindric-algebras.md). Write $c_{(n)} x = c_0 c_1 \cdots c_{n-1} x$. Then, for every $x \in A$,

$$
c_{(n)} x = 1 \quad \text{if and only if} \quad x \neq 0.
$$

## Remarks

The source's claims beyond the statement above. Maddux uses the fact for simple $\mathrm{CA}_\alpha$, citing Henkin, Monk and Tarski, 2.3.14, together with the Boolean fact that $x \neq y$ exactly when $x \oplus y \neq 0$; here $c_{(\alpha)} u$ abbreviates $c_0 c_1 \cdots c_{\alpha - 1} u$ and $u \oplus v$ abbreviates $-u \cdot v + u \cdot -v$ (Maddux, p. 313). He adds that the algebras of $\mathrm{Df}_\alpha$ have the same property, since the proofs in Henkin, Monk and Tarski carry over to them (Maddux, p. 314). Maddux also cites Henkin, Monk and Tarski, *Cylindric Algebras, Part I*, 2.4.43. For the one-dimensional case he cites P. R. Halmos, *Algebraic logic, I. Monadic Boolean algebras* (1956). The page states the diagonal-free case, with $n$ for the dimension $\alpha$.

## Depends on

- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)
- [Simple algebras](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/simple-algebras.md)

## Proof depends on

- [When a principal Boolean ideal is a congruence ideal](principal-boolean-ideal-congruence-criterion.md)

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 313 (the abbreviation $c_{(\alpha)}$ and the two facts) and p. 314 (the diagonal-free case).
- P. Jipsen, “Discriminator varieties of Boolean algebras with residuated operators”, *Banach Center Publications* 28 (1993), 239–252. Locators follow the [author’s copy](https://www1.chapman.edu/~jipsen/reslat/jipsendvr3.pdf): §2, Lemma 1 and the criterion for a congruence element, pp. 4–5, for the general result on principal ideals, not its application to cylindrifications.
