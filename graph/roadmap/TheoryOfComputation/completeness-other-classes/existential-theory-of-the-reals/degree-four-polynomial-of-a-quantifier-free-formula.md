# A degree-4 polynomial whose real zeros project onto the solutions of a formula

Take a quantifier-free formula $\Phi(x)$, with free variables $x = (x_1, \dots, x_n)$, in the [first-order theory of the reals](existential-theory-of-the-reals-and-the-class-er.md), and write $|\Phi|$ for its length. In time polynomial in $|\Phi|$ one can construct, for some $m = O(|\Phi|)$, a polynomial $F : \mathbb{R}^{n+m} \to \mathbb{R}$ of degree $4$, with coefficients of bit length $O(|\Phi|)$, such that

$$
\{x \in \mathbb{R}^n : \Phi(x)\} = \{x \in \mathbb{R}^n : F(x, y) = 0 \text{ for some } y \in \mathbb{R}^m\}.
$$

## Expansion

The proof is in Schaefer and Štefankovič's paper (Theory of Computing Systems, 2017) (not read; unverified); Abrahamsen, Adamaszek and Miltzow state the result as their Lemma 8 and credit it there.

## Depends on

- [The problem ETR and the class $\exists\mathbb{R}$](existential-theory-of-the-reals-and-the-class-er.md)

## Proof depends on

Dependencies not recorded.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: Lemma 8, p. 12, credited there to Schaefer and Štefankovič. <https://arxiv.org/abs/1704.06969v4>
- M. Schaefer and D. Štefankovič, *Fixed points, Nash equilibria, and the existential theory of the reals*, Theory of Computing Systems 60(2) (2017), 172–193, as credited by Abrahamsen, Adamaszek and Miltzow, Lemma 8, p. 12 (not read; unverified).
