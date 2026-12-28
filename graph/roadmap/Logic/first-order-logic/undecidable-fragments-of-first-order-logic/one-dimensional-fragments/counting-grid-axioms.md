# Counting axioms for grid encodings

In the relational language with ternary symbol $R$ and unary symbol $E$, interpreted on nonempty domains, let $\eta$ be the conjunction of the following seven sentences. The quantifier $\exists^{=1}u$ requires exactly one domain element to satisfy its scope as the value of $u$.

$$
\begin{aligned}
&\exists x\, E(x),\\
&\forall x\,\exists^{=1}y\,\exists z\,\bigl(R(x,y,z)\land(E(x)\leftrightarrow E(y))\bigr),\\
&\forall x\,\exists^{=1}y\,\exists z\,\bigl(R(x,y,z)\land(E(x)\leftrightarrow\neg E(y))\bigr),\\
&\forall x\,\exists^{=1}z\,\exists y\,R(x,y,z),\\
&\forall x\,\forall y\,\forall z\,\bigl(R(x,y,z)\to(E(x)\leftrightarrow\neg E(z))\bigr),\\
&\forall x\,\exists^{=1}y\,\exists z\,\bigl((E(x)\leftrightarrow E(y))\land(R(z,x,y)\lor R(x,y,z))\bigr),\\
&\forall x\,\exists^{=1}y\,\exists z\,\bigl((E(x)\leftrightarrow\neg E(y))\land(R(z,x,y)\lor R(x,y,z))\bigr).
\end{aligned}
$$

Distinct variable symbols need not take distinct values.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Kieroński and A. Kuusisto, "Complexity and Expressivity of Uniform One-Dimensional Fragment with Equality", Mathematical Foundations of Computer Science 2014 (MFCS 2014), Part I, LNCS 8634 (2014), doi:10.1007/978-3-662-44522-8_31; arXiv:1409.0731v1, Section 5, p. 15, formulas (7)–(13).
