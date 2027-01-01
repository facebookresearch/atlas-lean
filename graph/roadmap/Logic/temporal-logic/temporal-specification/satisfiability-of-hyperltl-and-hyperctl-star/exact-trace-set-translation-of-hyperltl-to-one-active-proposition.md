# Exact trace-set translation of HyperLTL to one active proposition

Enumerate a finite set $P$ of atomic propositions as $a_1,\ldots,a_r$ without repetition. Let $AP$ be a nonempty finite set of atomic propositions and choose $p\in AP$. Use the [block code](recognizing-and-decoding-synchronized-one-proposition-trace-blocks.md) $e$ of length $d=2r+3$, its marker $M$ and its range test $D$.

Use the [HyperLTL](../hyperltl.md) grammar with indexed atoms as the only base case. Every sentence has a nonempty trace prefix, and there are no sentences over the empty set of propositions. For a sentence $\varphi=Q_1\pi_1\cdots Q_m\pi_m.\,\psi$ over $P$, with trace quantifiers $Q_j\in\{\exists,\forall\}$ and quantifier-free matrix $\psi$, choose a fresh trace variable $u$. Write $M_u,D_u$ for the formulas obtained by indexing every atom of $M,D$ by $u$, using $p_u\lor\neg p_u$ for truth. Translate the matrix by commuting with Boolean operations and setting

$$
\begin{aligned}
((a_i)_\pi)^*&=\mathbf X^{2i+1}p_\pi,\\
(\mathbf X F)^*&=\mathbf X^d F^*,\\
(F\mathbin{\mathbf U}H)^*&=(\neg M_u\lor F^*)\mathbin{\mathbf U}(M_u\land H^*).
\end{aligned}
$$

The until operator permits its right operand to hold at the present time. Append the universal quantifier after the entire original prefix:

$$
\varphi^*=Q_1\pi_1\cdots Q_m\pi_m.\,\forall u.\,(D_u\land\psi^*).
$$

This gives a computable map to HyperLTL sentences over $AP$. For every set $S\subseteq(2^{AP})^\omega$, including the empty set,

$$
S\models\varphi^*\quad\Longleftrightarrow\quad
\exists T\subseteq(2^P)^\omega,\quad T\models\varphi\ \land\ S=\{e(t):t\in T\}.
$$

Thus only $p$ can be true on traces in a model, even when $AP$ contains other propositions.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Block code, marker and range test](recognizing-and-decoding-synchronized-one-proposition-trace-blocks.md)

## Proof depends on

- [Recognizing and decoding synchronized one-proposition trace blocks](recognizing-and-decoding-synchronized-one-proposition-trace-blocks.md)

## Expansion

Separate truth of the matrix at block starts from the transport of trace quantifiers. Account for sets containing a trace outside the code range and for the empty set.

## Sources

The translation and the model equivalence are derived here.
