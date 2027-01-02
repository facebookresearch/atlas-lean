# Cog extraction in ordered-atom tuple spaces

Let $K$ be any field with trivial atom action and let $k\ge 1$ be an integer.
Let $T_k$ be the strictly increasing $k$-tuples of rational atoms. The group
of order automorphisms of $(\mathbb Q,<)$ acts on
$\operatorname{Lin}_K(T_k)$ by renaming the coordinates of the basis tuples.
For interleaved atoms $a_1<b_1<\cdots<a_k<b_k$, write $t_I\in T_k$ for the
tuple that uses $b_i$ when $i\in I$ and $a_i$ otherwise, where
$I\subseteq\{1,\ldots,k\}$. A *cog* is the vector

$$
\sum_{I\subseteq\{1,\ldots,k\}}(-1)^{|I|} e_{t_I}.
$$

Every nonzero invariant subspace of $\operatorname{Lin}_K(T_k)$ contains a
cog. This applies also in characteristic two, with the signs interpreted in
$K$.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)

## Proof depends on

- [Extension of finite partial order isomorphisms](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-05/exists-order-iso-extend-partial-iso.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §4.1, Eq. (3), the definition of a cog, and Claim 4.6.
