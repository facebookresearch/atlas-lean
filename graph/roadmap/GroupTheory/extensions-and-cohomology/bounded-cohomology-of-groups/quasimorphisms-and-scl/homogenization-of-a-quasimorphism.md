# Homogenization of a quasimorphism

Every real quasimorphism $\phi \in Q(G)$ has a unique homogeneous quasimorphism $\bar{\phi} \in Q^h(G)$ at bounded distance from $\phi$, given by $\bar{\phi}(g) = \lim_{n \to \infty} \phi(g^n)/n$, with $\|\bar{\phi} - \phi\|_\infty \le D(\phi)$ and $D(\bar{\phi}) \le 2 D(\phi)$.

**Theorem.** Let $G$ be a group and let $\phi \in Q(G)$ be a real quasimorphism.

1. For every $g \in G$, the limit $\bar{\phi}(g) = \lim_{n \to \infty} \phi(g^n)/n$ exists and defines a homogeneous quasimorphism $\bar{\phi} \in Q^h(G)$, called the **homogenization** of $\phi$.
2. $\bar{\phi}$ is the unique element of $Q^h(G)$ at finite supremum distance from $\phi$, and it satisfies $|\bar{\phi}(g) - \phi(g)| \le D(\phi)$ for all $g \in G$.
3. The defect of the homogenization satisfies $D(\bar{\phi}) \le 2 D(\phi)$.

In summary, the homogenization $\bar{\phi}$ is characterized by

$$
\bar{\phi}(g) = \lim_{n \to \infty} \frac{\phi(g^n)}{n}, \qquad \|\bar{\phi} - \phi\|_\infty \le D(\phi), \qquad D(\bar{\phi}) \le 2\,D(\phi).
$$

**Proof outline.** Repeatedly applying $|\phi(g^{m+k}) - \phi(g^m) - \phi(g^k)| \le D(\phi)$ yields $|\phi(g^{mn}) - n\phi(g^m)| \le (n - 1)D(\phi)$, so $|\phi(g^n)/n - \phi(g^m)/m| \le (1/n + 1/m)D(\phi)$ is Cauchy; taking $m = 1$ gives $|\bar{\phi}(g) - \phi(g)| \le D(\phi)$. Homogeneity $\bar{\phi}(g^k) = k\bar{\phi}(g)$ follows for $k \in \mathbb{Z}$ from $|\phi(g^n) + \phi(g^{-n})| \le |\phi(1)| + D(\phi)$, and uniqueness follows because any bounded homogeneous quasimorphism vanishes identically. For the sharp bound $D(\bar{\phi}) \le 2 D(\phi)$ (Calegari Lemma 2.58 and Corollary 2.59), note that the antisymmetrization $f(g) = \frac{1}{2}(\phi(g) - \phi(g^{-1}))$ has $D(f) \le D(\phi)$ and $\bar{f} = \bar{\phi}$, and evaluating $f$ on $a^{2n}b^{2n}(ab)^{-2n}$ (a product of $n$ commutators) gives $|f(a^{2n}b^{2n}(ab)^{-2n})| \le (4n - 1)D(\phi)$; dividing by $2n$ and letting $n \to \infty$ yields $D(\bar{\phi}) \le 2 D(\phi)$.

## Depends on

- [Quasimorphism and defect](quasimorphism-and-defect.md)
- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)

## Proof depends on

- [Quasimorphism and defect](quasimorphism-and-defect.md)
- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Lemma 2.21, Lemma 2.58, and Corollary 2.59.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Proposition 2.10 (with constant $4$ for the defect of homogenization).
