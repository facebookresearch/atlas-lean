# The two orientations of the smash square of complex cobordism

Write $u:\mathbb S\to MU$ for the unit and $D=MU\wedge MU$. The two
maps $1\wedge u$ and $u\wedge 1$ from $MU$ to $D$ induce the left and
right units $\eta_L,\eta_R:MU_*\to\Gamma=\pi_*D$, respectively. They
send the universal orientation $x$ of $MU$ to classes $x_L,x_R$ in
$\widetilde D^2(\mathbb{CP}^\infty)$. Both restrict on
$\mathbb{CP}^1$ to the suspended unit of $D$.

Let $b_i\in\Gamma_{2i}$ be the images under the stable map representing
$x$ of the $MU$-homology classes dual to $x^{i+1}$. Put

$$
g(T)=T+\sum_{i\geq 1} b_i T^{i+1}.
$$

Then $x_R=g(x_L)$. On $\mathbb{CP}^n$ for $n\geq 1$ this reads
$x_R=\sum_{i=0}^{n-1}b_i x_L^{i+1}$, with $b_0=1$.

Let $F$ be the tensor product law for $x$ and let $F_L,F_R$ be obtained
by applying $\eta_L,\eta_R$ to its coefficients. The same series $g$
is a strict isomorphism **from $F_L$ to $F_R$**:

$$
g(F_L(X,Y))=F_R(g(X),g(Y)).
$$

## Depends on

- [Complex cobordism](../complex-cobordism.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Formal group law of a complex orientation](../orientation-formal-group-law.md)
- [Strict isomorphisms of formal group laws](../formal-group-isomorphisms.md)
- [Polynomial generators for the homology of complex cobordism](polynomial-generators.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md), for the calculation one skeleton at a time.
- [Milnor exact sequence for a CW union](../../stable-homotopy-theory/milnor-exact-sequence.md), for passage to the power series.

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., revision of 29 April 2026, Lemma 4.1.8 and its finite-stage proof, Corollary 4.1.9 (pp. 106–107) with $E=MU$, and the identification of the two unit maps in the proof of Theorem 4.1.11 (p. 108).
- Jacob Lurie, [*The Homology of MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture7.pdf), Harvard Math 252x, Lecture 7 (9 February 2010), Claim 4 and Proposition 5, pp. 2–3, for the change from the $E$-orientation to the $MU$-orientation.
