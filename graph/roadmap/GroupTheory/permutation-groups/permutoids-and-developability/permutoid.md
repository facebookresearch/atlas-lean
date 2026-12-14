# Permutoids and their developments

A *partial permutation* of a set $X$ is a bijection $p$ between two non-empty subsets $\mathrm{dom}(p)$ and $\mathrm{ran}(p)$ of $X$; $q$ *extends* $p$ if $\mathrm{dom}(p) \subseteq \mathrm{dom}(q)$ and $q(x) = p(x)$ for all $x \in \mathrm{dom}(p)$. The composition $p \cdot q$ of two partial permutations is the map $x \mapsto p(q(x))$ on $q^{-1}(\mathrm{ran}(q) \cap \mathrm{dom}(p))$; it is defined when this set is non-empty. A *permutoid* $(\Pi; X)$ is a set $\Pi$ of partial permutations of $X$ such that $\Pi$ contains the identity map $1_X$ of $X$, and for all $p, q \in \Pi$ there is at most one $r \in \Pi$ that extends $p \cdot q$, when that composition is defined. It is *finite* if $X$ is finite and *trivial* if $\Pi = \{1_X\}$.

A *morphism* $(\phi, \Phi) \colon (\Pi; X) \to (\Pi'; X')$ is a pair of maps $\phi \colon \Pi \to \Pi'$ and $\Phi \colon X \to X'$ such that $\phi(1_X) = 1_{X'}$; $\Phi(\mathrm{dom}(p)) \subseteq \mathrm{dom}(\phi(p))$ and $\phi(p)(\Phi(x)) = \Phi(p(x))$ for all $p \in \Pi$ and $x \in \mathrm{dom}(p)$; and $\phi(r)$ extends $\phi(p) \cdot \phi(q)$ whenever $r$ extends $p \cdot q$. It is a *quotient map* if $\phi$ and $\Phi$ are surjective, and an *extension* if $\Phi$ is injective; an extension is *complete* if every element of $\Pi'$ is a permutation of $X'$. A finite permutoid is *developable* if it has a finite complete extension, called a development.

In an extension only $\Phi$ must be injective: $\phi$ fails to be injective exactly when $\Pi$ contains two distinct restrictions of some element of $\Pi'$.

## Depends on

- [Action of a monoid or a group on a set](../group-actions/group-action.md)

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups", Forum of Mathematics, Sigma 5 (2017), article e10, https://doi.org/10.1017/fms.2017.6; read in arXiv:1405.4368v2 (with an appendix by B. Steinberg) (Definition 2.1 and Remarks 2.2).
