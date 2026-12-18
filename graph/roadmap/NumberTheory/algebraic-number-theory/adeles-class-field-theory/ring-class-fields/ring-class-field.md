# Ring Class Field

The ring class field of `𝒪` over `K`: the subfield of `ℂ` generated over the subfield `K` by
the $j$-invariants `PeriodPair.jInvariant L` of the period pairs `L` whose lattice $\Lambda$ is
contained in `K` and has endomorphism ring
$\{\lambda \in \mathbb{C} : \lambda \Lambda \subseteq \Lambda\}$ equal to `𝒪`
(`L.IsProperIdeal 𝒪`). The definition is made for every subfield `K` and subring `𝒪`.

When `K` is an imaginary quadratic field and `𝒪` an order in `K`, the lattices contained in `K`
with endomorphism ring `𝒪` are the nonzero proper fractional `𝒪`-ideals (Lecture 17,
Definition 17.2, p. 2, and §17.3, p. 4). Each of them is $\lambda \mathfrak{a}$ for a proper
`𝒪`-ideal $\mathfrak{a}$ (Lemma 17.9, p. 4), with the same $j$-invariant as $\mathfrak{a}$
(Lecture 15, Theorem 15.5, p. 4). The $j(\mathfrak{a})$ are the $j$-invariants of the elliptic
curves over $\mathbb{C}$ with complex multiplication by `𝒪`, the roots of the Hilbert class
polynomial $H_D$ (Lecture 20, §20.3, p. 5). So in that case `ringClassField K 𝒪` is the
splitting field of $H_D$ over `K`, the ring class field of `𝒪` (Lecture 21, Definition 21.3,
p. 4). That a single one of these $j$-invariants generates it, the second description in
Definition 21.3, is Corollary 21.2 (Lecture 21, p. 4). These identifications are not proved
here.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, Lecture 21, Definition 21.3, p. 4, with Lecture 15, Theorem 15.5; Lecture 17, Definition 17.2, §17.3 and Lemma 17.9; Lecture 20, §20.3; and Lecture 21, Corollary 21.2.
