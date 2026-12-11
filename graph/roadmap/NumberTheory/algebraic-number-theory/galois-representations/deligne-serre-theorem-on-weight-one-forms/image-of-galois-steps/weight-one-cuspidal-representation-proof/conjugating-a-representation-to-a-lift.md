# Conjugating a representation to a lift with the same characteristic polynomials

Let $H$ be a finite group, $\mathcal{O}$ a commutative local ring with residue field $k$ in which $|H|$ is invertible, $n$ a finite type,
and $\sigma \colon H \to \mathrm{GL}_n(\mathcal{O})$ and $r \colon H \to \mathrm{GL}_n(k)$ homomorphisms, where $\mathrm{GL}_n$ is the group of
invertible matrices with rows and columns indexed by $n$; write $\bar\sigma(h)$ for the reduction of $\sigma(h)$ modulo the maximal ideal of
$\mathcal{O}$. Suppose that $\det(T - \bar\sigma(h)) = \det(T - r(h))$ for every $h \in H$. Then there is $P \in \mathrm{GL}_n(\mathcal{O})$ such
that the reduction of $P \sigma(h) P^{-1}$ is $r(h)$ for every $h \in H$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 (states, "par un argument standard", that the identity
  representation of the group $G_\ell$ there, of order prime to $\ell$, into $\mathrm{GL}_2(\mathbb{F}_\ell)$ is the reduction of a
  representation into $\mathrm{GL}_2$ over the ring of the valuation $\lambda$); the source does not state this conjugation statement.
