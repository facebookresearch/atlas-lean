# Normalizing opposite root vectors to the coroot

Let $\mathfrak g$ be a finite-dimensional simple complex Lie algebra with Cartan subalgebra $\mathfrak h$. For a complex linear functional $\lambda$ on $\mathfrak h$, write $\mathfrak g_\lambda=\{x\in\mathfrak g:[h,x]=\lambda(h)x\text{ for all }h\in\mathfrak h\}$. Let $\alpha$ be a root, so $\alpha\ne 0$ and $\mathfrak g_\alpha\ne\{0\}$, and let $\alpha^\vee$ be its coroot. Write $B(x,y)=\operatorname{tr}(\operatorname{ad}(x)\circ\operatorname{ad}(y))$ for the Killing form, where $\operatorname{ad}(x)(z)=[x,z]$, and let $H_\alpha\in\mathfrak h$ satisfy $B(H_\alpha,h)=\alpha(h)$ for every $h\in\mathfrak h$. For each nonzero $e\in\mathfrak g_\alpha$, the set of $f\in\mathfrak g_{-\alpha}$ with $[e,f]=\alpha^\vee$ is nonempty and consists exactly of those satisfying

$$B(e,f)=\frac{2}{B(H_\alpha,H_\alpha)}.$$

## Depends on

- [Simple Lie algebra](../../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Cartan subalgebra](../../../../Algebra/nonassociative-algebras/cartan-subalgebra.md)
- [The coroot of a Lie algebra root](cartan-coroot.md)

## Proof depends on

- [The bracket of vectors in opposite root spaces](opposite-root-bracket.md)
- [Nonvanishing of the squared Killing length of a root dual](cartan-root-dual-nonvanishing.md)

## Sources

- A. Kirillov Jr., Introduction to Lie Groups and Lie Algebras, author-hosted PDF, https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf (SHA-256 prefix e7749a6a1af956f8), Theorem 6.30(4), p. 96; §6.6, Lemmas 6.41 and 6.42(2) and equation (6.5), p. 99.
