# Local–global solvability over algebras of a clean ring

**Theorem (Couchot, §1, Theorem 1.1, (3) ⇒ (2)).** Let $R$ be a clean commutative ring with identity, and let $S$ be a unital $R$-algebra, not necessarily commutative, whose structure map sends $R$ into the center of $S$. Fix positive integers $k,m,n$ and elements $a_1,\ldots,a_m\in S$. Let $f_1,\ldots,f_k$ lie in the free product $S *_R R\langle x_1,\ldots,x_m,y_1,\ldots,y_n\rangle$, where the second factor is the free associative $R$-algebra on the displayed variables. Thus coefficients from $S$ may occur anywhere in a word and need not commute with the variables.

For each maximal ideal $P$ of $R$, write $S_P=(R\setminus P)^{-1}S$ for the localization at the scalars outside $P$. Suppose that for every such $P$ there exist $b_1,\ldots,b_n\in S_P$ such that

$$f_i(a_1,\ldots,a_m,b_1,\ldots,b_n)=0\qquad(1\le i\le k)$$

in $S_P$. Here evaluation is the unique $R$-algebra homomorphism from the free product to $S_P$ extending the canonical map $S\to S_P$, sending $x_1,\ldots,x_m$ to the images of $a_1,\ldots,a_m$ and $y_1,\ldots,y_n$ to $b_1,\ldots,b_n$, respectively.

Then there exist $d_1,\ldots,d_n\in S$ such that

$$f_i(a_1,\ldots,a_m,d_1,\ldots,d_n)=0\qquad(1\le i\le k)$$

in $S$, where evaluation extends the identity on $S$ and sends $x_1,\ldots,x_m$ to $a_1,\ldots,a_m$ and $y_1,\ldots,y_n$ to $d_1,\ldots,d_n$, respectively.

## Depends on

- [Clean commutative ring](clean-decomposition.md)

## Proof depends on

- [Recognizing a clean ring by its maximal spectrum](maximal-spectrum.md)

## Sources

- François Couchot, [*Indecomposable modules and Gelfand rings*](https://arxiv.org/pdf/math/0510068v2), *Communications in Algebra* **35** (2007), no. 1, 231–241, DOI `10.1080/00927870601041615`. Locator in arXiv:math/0510068v2: §1, p. 2, Theorem 1.1, conditions (3) and (2); the proof passes through condition (1).
