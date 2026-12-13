# The identity of the cube for biadditive maps

Let $M$ and $N$ be commutative monoids and
$P$ an abelian group, all written additively, and $B \colon M \times N \to P$ a biadditive map. For
$x = (x_1, x_2, x_3) \in M^3$, $y = (y_1, y_2, y_3) \in N^3$ and $I \subseteq \{1, 2, 3\}$ write
$x_I = \sum_{i \in I} x_i$ and $y_I = \sum_{i \in I} y_i$ (so $x_\emptyset = 0$). Then

$$\sum_{I \subseteq \{1, 2, 3\}} (-1)^{\# I} \, B(x_I, y_I) = 0.$$

This declaration states only the identity over all subsets. The version over the nonempty $I$ is
a separate corollary, obtained by dropping the term of $I = \emptyset$, which is $0$.

When $M$ and $N$ are abelian groups, in the notation of
`MathlibExt/Algebra/Group/CrossEffect.lean` the identity reads
`crossEffect 3 (fun z : M × N => B z.1 z.2) (fun i => (x i, y i)) = 0`: there
$\mathcal{D}_3(f)(z) = \sum_{\emptyset \ne I} (-1)^{3 + \# I} f(z_I)$, which for
$f(z) = B(z_1, z_2)$ is minus the sum above, as $B(0, 0) = 0$. Its diagonal case, $M = N$ and
$x = y$, is `AddMonoidHom.isPointedOfDegree_two_apply_self`: the map $x \mapsto B(x, x)$ is
pointed of degree $2$.

This is the case of three variables of `AddMonoidHom.sum_neg_one_pow_card_smul_eq_zero`. It gives
the step of the converse part of the proof of Proposition 2.1 of Chapter II of L. Moret-Bailly,
*Pinceaux de variétés abéliennes*, Astérisque 129 (1985), p. 49, where, for a metric $v_1$ whose
curvature form is translation invariant, "la norme $\mathcal{D}_3(v_1)$ est encore à courbure
constante"; there the biadditive map is that curvature form, a translation-invariant form, read
on the tangent space at the origin.
