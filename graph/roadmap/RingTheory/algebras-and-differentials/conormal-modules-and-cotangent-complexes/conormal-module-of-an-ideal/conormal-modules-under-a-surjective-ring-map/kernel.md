# The kernel on conormal modules is the image of the intersection of ideals

Let $\pi:A\to B$ be a surjective homomorphism of commutative rings with identity, with kernel $K$. Suppose $J$ is an ideal of $A$, $I$ is an ideal of $B$, and $\pi^{-1}(I)=K+J$. Write $q:J\to J/J^2$ for the quotient map. Let $u:J/J^2\to I/I^2$ send $q(x)$ to $\pi(x)+I^2$, with $A$ acting on the target through $\pi$.

Then, as submodules of $J/J^2$,

$$\ker u=q(K\cap J).$$

Thus a class lies in the kernel exactly when it has a representative in $J$ that maps to zero in $B$. The formula takes the image of the intersection modulo $J^2$; it does not identify the kernel with the intersection in $A$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, §(4.6), p. 19, for the projection onto a quotient module and its kernel. The intersection formula for the induced map is the pinned Mathlib result below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.mapCotangent_ker_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L418 "Ideal.mapCotangent_ker_of_surjective").
