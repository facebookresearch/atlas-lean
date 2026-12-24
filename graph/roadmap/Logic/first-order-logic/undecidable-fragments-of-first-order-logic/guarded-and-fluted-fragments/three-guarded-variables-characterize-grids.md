# Three guarded variables and one functional relation characterize grids

Take a unary symbol $N$, three binary symbols $F,G,D$ and two ternary symbols $T_{FG},T_{GF}$, all distinct. Require $D$ to be a partial function: each input has at most one output. Write $\exists u\,A$ for $\exists u\,(A\land A)$ when $A$ is an atom containing $u$.

Let $\gamma$ be the equality-free [guarded](guarded-fragment.md) sentence with three variable names consisting of the conjunction of

$$
\exists x\,N(x),\qquad
\forall x\,\bigl(N(x)\to (\exists y\,F(x,y)\land\exists y\,G(x,y))\bigr)
$$

and the following two clauses for each $(R,S)\in\{(F,G),(G,F)\}$:

$$
\begin{aligned}
&\forall x y\,\bigl(R(x,y)\to (\exists z\,R(y,z)\land\exists z\,T_{RS}(x,y,z))\bigr),\\
&\forall x y z\,\bigl(T_{RS}(x,y,z)\to (S(y,z)\land D(x,z))\bigr).
\end{aligned}
$$

**Lemma (Grädel).** With the functionality requirement on $D$, this sentence has both properties below:

- For every integer $m\geq 1$, the [square torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md) of side $m$, with $F$ the horizontal successor and $G$ the vertical successor, expands to a model.
- In every model $A$ there is a map $h:\mathbb N^2\to A$ such that, for all $i,j\in\mathbb N$,

    $$
    F^A(h(i,j),h(i+1,j))\quad\text{and}\quad G^A(h(i,j),h(i,j+1)).
    $$

The map need not be injective. Functionality is a condition on the models, not a conjunct of the guarded sentence $\gamma$.

## Depends on

- [Guarded fragment of first-order logic](guarded-fragment.md)
- [The torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md)

## Proof depends on

None.

## Expansion

The remaining prerequisite is a grid homomorphism lemma under three local conditions: some point has successors of both kinds, each $R$-edge extends by another $R$-edge for $R\in\{F,G\}$, and for every pair $F(a,b),G(a,c)$ there is a $d$ with $G(b,d)$ and $F(c,d)$.

## Sources

- E. Grädel, *On the restraining power of guards*, Journal of Symbolic Logic 64(4):1719–1742, 1999, doi:10.2307/2586808; author's July 1998 revision, §5.1, grids and Lemma 5.7, pp. 21–22, and §5.2, the functionality condition and the grid sentence in the proof of Theorem 5.8, p. 23.
