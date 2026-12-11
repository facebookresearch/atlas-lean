# Koenigsmann's Lemma 17(b)

Let $\Delta$ be a nonempty set of primes. The set of rationals
$x$ such that $x y \ne 1$ for every $y \in \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$
(`Rat.idealAtPrimes Δ`, the Jacobson radical of $R = \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$
by `Rat.image_jacobson_integralAtPrimesSubring`) is

$$\tilde R = \bigcup_{\ell \in \Delta} \mathbb{Z}_{(\ell)}.$$

The source assumes $\Delta$ finite; the proof does not use it. Nonemptiness is needed: for
$\Delta = \emptyset$ the left side is $\{0\}$ and the right side is empty.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, <https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2, p. 15, Step 4: "Let $R$ be a semilocal subring of $\mathbb{Q}$, i.e., $R = \bigcap_{l \in \Delta} \mathbb{Z}_{(l)}$ for some finite $\Delta \subseteq \mathbb{P}$. Define $\tilde R := \{x \in \mathbb{Q} \mid \neg\exists y \in J(R) \text{ with } x \cdot y = 1\}$", and Lemma 17(b): "$\tilde R = \bigcup_{l \in \Delta} \mathbb{Z}_{(l)}$, provided $\Delta \ne \emptyset$, i.e., provided $R \ne \mathbb{Q}$."
