# Permutoids and their developments

A permutoid on a set consists of partial permutations of it, including the identity, such that each defined composition has at most one extension among them; a finite permutoid is developable when it extends, compatibly with these compositions, to permutations of a finite set.

A *partial permutation* of $X$ is a bijection $p$ from a non-empty subset $\mathrm{dom}(p)$ of $X$ onto a subset $\mathrm{ran}(p)$ of $X$. A partial permutation $q$ *extends* $p$ if $\mathrm{dom}(p) \subseteq \mathrm{dom}(q)$ and $q(x) = p(x)$ for every $x \in \mathrm{dom}(p)$. For partial permutations $p, q$ of $X$ such that $\mathrm{ran}(q) \cap \mathrm{dom}(p)$ is non-empty, the *composition* $p \cdot q$ is the partial permutation $x \mapsto p(q(x))$ with domain $q^{-1}(\mathrm{ran}(q) \cap \mathrm{dom}(p))$; otherwise $p \cdot q$ is undefined.

A *permutoid* $(\Pi; X)$ consists of a set $X$ together with partial permutations of $X$, collected in a set $\Pi$, such that:

1. $\Pi$ contains the identity map $1_X$ of $X$;
2. for all $p, q \in \Pi$ with $p \cdot q$ defined, at most one $r \in \Pi$ extends $p \cdot q$.

It is *finite* if $X$ is finite, and *trivial* if $\Pi = \{1_X\}$.

A *morphism* $(\phi, \Phi)\colon (\Pi; X) \to (\Pi'; X')$ of permutoids is a pair of maps $\phi\colon \Pi \to \Pi'$ and $\Phi\colon X \to X'$ such that $\phi(1_X) = 1_{X'}$; for every $p \in \Pi$, $\Phi(\mathrm{dom}(p)) \subseteq \mathrm{dom}(\phi(p))$ and $\phi(p)(\Phi(x)) = \Phi(p(x))$ for all $x \in \mathrm{dom}(p)$; and $\phi(r)$ extends $\phi(p) \cdot \phi(q)$ whenever $p, q, r \in \Pi$ and $r$ extends $p \cdot q$. The morphism is a *quotient map*, and $(\Pi'; X')$ is then a *quotient permutoid* of $(\Pi; X)$, if $\phi$ and $\Phi$ are both surjective. It is an *isomorphism* when both $\phi$ and $\Phi$ are bijections and $\phi(p) = \Phi \circ p \circ \Phi^{-1}$ for every $p \in \Pi$. It is called an *extension* when the point map $\Phi$ is injective, and an extension is *complete* if every element of $\Pi'$ is a permutation of $X'$, that is, has domain and range all of $X'$.

A finite permutoid $(\Pi; X)$ is *developable* if it has a complete extension $(\Pi; X) \to (\Pi'; X')$ with $X'$ finite, and such a $(\Pi'; X')$ is a *development* of it. Only the map $\Phi$ on points has to be injective: two distinct elements of $\Pi$ may have the same image under $\phi$.

## Depends on

- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

None.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Section 2 (p. 2) for partial permutations, extension and composition, Definition 2.1 (pp. 2–3), and Remarks 2.2(2) (p. 3) on the non-injectivity of $\phi$. The source's text requires $\mathrm{ran}(p) \cap \mathrm{dom}(q)$ to be non-empty for $p \cdot q$ to be defined, while its formula defines $p \cdot q$ on $q^{-1}(\mathrm{ran}(q) \cap \mathrm{dom}(p))$; the page uses the condition that matches the formula.
