# HyperLTL over one proposition expresses HyperLTL over every finite alphabet

Let $P$ be a finite set and $AP$ a nonempty finite set of atomic propositions. There are

- an injective map $e$ from the traces over $P$ to the traces over $AP$, and
- a computable map $\varphi \mapsto \varphi^*$ from the [HyperLTL](../hyperltl.md) sentences over $P$ to the HyperLTL sentences over $AP$,

such that for every sentence $\varphi$ over $P$ the models of $\varphi^*$ are exactly the sets $e(T) = \{ e(t) : t \in T \}$ of traces for which $T$ is a model of $\varphi$. A trace $t$ is ultimately periodic if and only if $e(t)$ is.

**The code.** Let $P = \{ a_1, \dots, a_r \}$ and choose $p \in AP$. The trace $e(t)$ uses only the letters $\{ p \}$ and $\emptyset$, written as $1$ and $0$. Each letter $A \subseteq P$ of $t$ is replaced by the block

$$
1 \, 1 \, 0 \ \beta_1 \, 0 \ \beta_2 \, 0 \ \cdots \ \beta_r \, 0, \qquad \beta_i = 1 \text{ if } a_i \in A, \quad \beta_i = 0 \text{ otherwise}.
$$

All blocks have the length $2 r + 3$, and two consecutive letters $1$ occur only at the beginning of a block.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)

## Proof depends on

None.

## Expansion

A good expansion translates the temporal operators so that they refer to the beginnings of blocks, and adds one universal quantifier that requires all traces to consist of blocks.

## Sources

The statement and its proof are derived here.
