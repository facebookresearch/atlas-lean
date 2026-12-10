# Three-variable modal encoding of a Post correspondence instance

An instance of the Post correspondence problem is a list $P=((x_i,y_i))_{i=1}^n$ of pairs of numbers in a base $s\ge2$. For numbers $a,b$ in base $s$, their concatenation is $a\smallfrown b=a s^{\lVert b\rVert}+b$, where $\lVert b\rVert$ is the number of digits of $b$ in base $s$. A solution is a nonempty sequence of indices $i_1,\ldots,i_k$ with $1\le i_j\le n$ and

$$
x_{i_1}\mathbin{\smallfrown}\cdots\mathbin{\smallfrown}x_{i_k}=y_{i_1}\mathbin{\smallfrown}\cdots\mathbin{\smallfrown}y_{i_k}.
$$

Use distinct propositional variables $x,y,z$, separate from the numerical tile entries $x_i,y_i$. The finite set $\Gamma_P$ consists of the following formulas:

1. $\neg\square 0\to(\square p\leftrightarrow\lozenge p)$ for each $p\in\{x,y,z\}$;
2. $\neg\square 0\to(z\leftrightarrow\square z)$;
3. the single disjunction below.

$$
\bigvee_{i=1}^{n}\left((x\leftrightarrow((\square x)^{s^{\lVert x_i\rVert}}z^{x_i}))\wedge(y\leftrightarrow((\square y)^{s^{\lVert y_i\rVert}}z^{y_i}))\right).
$$

The conclusion formula is $\varphi_P=(x\leftrightarrow y)^2\to((x\to xz)\vee z)$. Formula powers denote monoidal products; powers of the base $s$ in the exponents are ordinary numerical powers.

## Depends on

- [Many-valued modal formula](modal-formula.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definition 2.7 and the preceding paragraph (p. 1585); §3, formulas (1)–(3) and the definition of $\varphi_P$ after Theorem 3.2 (p. 1586).
