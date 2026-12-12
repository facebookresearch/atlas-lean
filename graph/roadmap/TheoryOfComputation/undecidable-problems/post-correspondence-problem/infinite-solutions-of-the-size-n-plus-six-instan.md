# Infinite solutions of the size-$(n+6)$ instance and infinite derivations

Let $T = (\{a, b\}, R)$ be a semi-Thue system with $n$ rules $t_i = (u_i, v_i)$, both sides in $(abb^*a)^*$, let
$u \in \{a, b\}^*$, and let $(h, g)$ be the
[size-$(n+6)$ instance built from $T$ and $u$](the-size-n-plus-six-instance-of-a-semi-thue-syst.md). Let

$$\alpha : \{a_1, a_2, b_1, b_2, d\}^* \to \{a, b\}^*$$

be the morphism that deletes the letter $d$ and the indices, that is, $\alpha(z_i) = z$ for $z \in \{a, b\}$ and
$i \in \{1, 2\}$, and $\alpha(d) = \varepsilon$.

**Lemma (Halava and Harju).** Every infinite solution of $(h, g)$ has the form

$$d w_1 \# w_2 \# w_3 \# \cdots, \qquad w_j = x_j t_{i_j} y_j \ \text{ with } \ t_{i_j} \in R, \ x_j \in \{a_1, b_1\}^*, \ y_j \in \{a_2, b_2\}^* ,$$

and, writing $u_j = \alpha(g(w_j))$, a word of that form is an infinite solution of $(h, g)$ if and only if

$$u = u_1 \to_T u_2 \to_T u_3 \to_T \cdots .$$

In particular $(h, g)$ has an infinite solution if and only if there is an infinite derivation of $T$ starting from
$u$.

The two indexed copies of the letters are what fixes the shape: $g$ sends every word to one of the form
$r_{d^2}(v)$, so between two separators $\#$ exactly one rule letter occurs, a separator is followed by letters of
$\{a_1, b_1\}$ until that rule letter and by letters of $\{a_2, b_2\}$ after it, and each solution has infinitely
many separators, since $h(d)$ contains one and $g(d)$ none while later separators come from $\#$ under both
morphisms. For a block $w_j$ one has $\alpha(g(w_j)) = \alpha(x_j) u_{i_j} \alpha(y_j)$ and
$\alpha(h(w_j)) = \alpha(x_j) v_{i_j} \alpha(y_j)$, and $h$ runs one block ahead of $g$.

The domain of $\alpha$ is printed as $\{a_1a_2, b_1, b_2, d\}^*$ in the source.

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [The size-$(n+6)$ instance built from a semi-Thue system](the-size-n-plus-six-instance-of-a-semi-thue-syst.md)
- [Derivations in a string rewriting system](../string-rewriting-systems/derives.md)

## Proof depends on

None.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: the proof of Lemma 2 (the form (3) of the infinite solutions and the shape (4) of its blocks, the mapping $\alpha$, the identities $\alpha(g(w_j)) = \alpha(x_j) u_{i_j} \alpha(y_j)$ and $\alpha(h(w_j)) = \alpha(x_j) v_{i_j} \alpha(y_j)$, and the equivalence with the infinite derivation $u = u_1 \to u_2 \to \cdots$). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
