# Gordon's form of the Adian–Rabin construction

Let $P = \langle X \mid R \rangle$ be a finite [group](../../../group-basics/group.md) presentation, with $X = \{x_1, \ldots, x_m\}$, and let $w$ be a word over $X \cup X^{-1}$. Let $a$, $b$ and $c$ be three letters not in $X$, and let $P(w)$ be the finite presentation with generators $X \cup \{a, b, c\}$ whose relations are those of $R$ together with

$$
a^{-1} b a = c^{-1} b^{-1} c b c, \qquad a^{-2} b^{-1} a b a^{2} = c^{-2} b^{-1} c b c^{2}, \qquad a^{-3} [w, b] a^{3} = c^{-3} b c^{3}
$$

and $a^{-(3+i)} x_i b a^{3+i} = c^{-(3+i)} b c^{3+i}$ for $i = 1, \ldots, m$, where $[w, b]$ is the commutator of $w$ and $b$, for which the source fixes no convention. Write $\overline{P}$ and $\overline{P(w)}$ for the [groups given by these generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md).

**Theorem (Adian and Rabin, in a form due to Gordon).** Sending each generator in $X$ to itself induces a homomorphism $\overline{P} \to \overline{P(w)}$. If $w$ does not represent the identity of $\overline{P}$, this homomorphism is injective; if it does, the group $\overline{P(w)}$ is trivial.

## Remarks

The source's claims beyond the statement above.

The source notes that this presentation is not the original construction of Adian or of Rabin: Gordon found this version later, and, without details, that Gordon's proof builds $\overline{P(w)}$ from $\overline{P}$ and a free group by amalgamated free products and HNN extensions (pp. 6 and 11).

## Depends on

- [Group](../../../group-basics/group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The source states the theorem without proof (pp. 5–6); the proof is in Gordon's paper cited below, which was not read here. A good expansion records a proof.

## Sources

- M. Chiodo, *Finding non-trivial elements and splittings in groups*, Journal of Algebra 331 (2011), no. 1, 271–284, doi:[10.1016/j.jalgebra.2010.12.013](https://doi.org/10.1016/j.jalgebra.2010.12.013) (not read; unverified); read in arXiv:1002.2786v3, <https://arxiv.org/abs/1002.2786v3>, by the same author with the same title, whose numbering and pagination are used: Theorem 2.4 and the presentation after it (pp. 5–6), and the remark before Corollary 6.3 (p. 11).
- C. Gordon, *Some embedding theorems and undecidability questions for groups*, in *Combinatorial and geometric group theory (Edinburgh, 1993)*, London Mathematical Society Lecture Note Series 204, Cambridge University Press, 1995, pp. 105–110 (not read; unverified).
- S. I. Adian, *Finitely presented groups and algorithms*, Doklady Akademii Nauk SSSR 117 (1957), 9–12, and M. O. Rabin, *Recursive unsolvability of group theoretic problems*, Annals of Mathematics 67 (1958), 172–194 (both not read; unverified).
