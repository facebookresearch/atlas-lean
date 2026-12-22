# Landau–Russell operator-Chernoff tail bound for random Cayley graphs

For any finite group $G$ ($|G| \ge 2$), $\varepsilon \in (0, 1/2]$, and $b > 0$, choosing $k = \lceil (2\ln 2 / \varepsilon)^2 (\log_2 \Sigma(G) + b + 1) \rceil$ uniform random generators gives $\mathbb{P}[\lambda(X(G, S)) > \varepsilon] \le 2^{-b}$, where $\Sigma(G) = \sum_{\rho \in \widehat{G}} \dim \rho$.

Let $G$ be a finite group of order $|G| \ge 2$, and let

$$\Sigma(G) := \sum_{\rho \in \widehat{G}} \dim_{\mathbb{C}} \rho \le |G|$$

be the sum of the degrees of all pairwise non-isomorphic complex irreducible representations of $G$. Let $\varepsilon \in (0, 1/2]$, let $b > 0$, and let $k = \bigl\lceil (2 \ln 2 / \varepsilon)^2 (\log_2 \Sigma(G) + b + 1) \bigr\rceil$. If $s_1, \dots, s_k \in G$ are chosen independently and uniformly at random and $S = \{s_1, s_1^{-1}, \dots, s_k, s_k^{-1}\}$, then the largest nontrivial normalized eigenvalue modulus $\lambda(X(G, S))$ of the Cayley multigraph $X(G, S)$ satisfies

$$\mathbb{P}\bigl[\lambda(X(G, S)) > \varepsilon\bigr] \le 2^{-b}.$$

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Sum of squares of the Wedderburn block sizes](../../../RepresentationTheory/finite-group-representations/characters-of-representations/wedderburn-sum-sq-eq-card.md)
- [Decomposition of the regular representation of a finite group](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/regular-representation-decomposition.md)
- [The uniform distribution has zero Fourier transform at non-trivial irreducibles](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-uniform-eq-zero.md)

## Expansion

Decompose into: (1) the Ahlswede–Winter operator Chernoff inequality (Landau–Russell Proposition 1) for sums of independent operator-valued random variables $p_i(\rho) = \frac{1}{2}(I + \frac{1}{2}(\rho(s_i) + \rho(s_i^{-1})))$ satisfying $0 \le p_i(\rho) \le I$ and $\mathbb{E}[p_i(\rho)] = \frac{1}{2} I$ with $\varepsilon \in (0, 1/2]$, (2) block decomposition of the normalized adjacency matrix on $\mathbf{1}^\perp$ over nontrivial irreps $\rho \in \widehat{G} \setminus \{1\}$, and (3) union bound over all nontrivial irreps weighted by $\dim \rho$ yielding total failure probability $\le \sum_{\rho \ne 1} (d_\rho / \Sigma(G)) 2^{-b} \le 2^{-b}$.

- Define the regular representation $R \colon G \to U(\mathbb{C}[G])$ by $R(g) h = gh$ on $\mathbb{C}[G]$ with orthonormal basis $\{g : g \in G\}$, the Fourier transform $\widehat{a}(\rho) = \sum_{g \in G} a_g \rho(g)$ for $a = \sum_{g \in G} a_g g \in \mathbb{C}[G]$ and a unitary representation $\rho$, and for independent uniform random elements $s_1, \dots, s_k \in G$ the elements $a_i = \frac{1}{2}(s_i + s_i^{-1})$, $p_i = \frac{1}{2}(1 + a_i)$, and $s = \frac{1}{k} \sum_{i=1}^k a_i$ in $\mathbb{C}[G]$ (Landau and Russell, 2004, Section 2, pp. 3–4, and Section 3, proof of Theorem 2, p. 5).
- Prove that the regular representation of $G$ over $\mathbb{C}$ decomposes into copies of the pairwise inequivalent complex irreducible representations as $R \cong \bigoplus_{\rho \in \widehat{G}} \rho^{\oplus d_\rho}$, where $d_\rho = \dim_{\mathbb{C}} \rho$ ([Decomposition of the regular representation of a finite group](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/regular-representation-decomposition.md)).
- Prove that the decomposition $R = \bigoplus_{\rho \in \widehat{G}} \rho^{\oplus d_\rho}$ of the regular representation on $\mathbb{C}[G]$ into copies of the pairwise inequivalent unitary irreducible representations $\rho \in \widehat{G}$ is an orthogonal direct sum with respect to the standard inner product on $\mathbb{C}[G]$ (stated without proof in Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5, and Section 2, p. 3).
- Prove that the normalized adjacency matrix $A$ of the Cayley multigraph $X(G, S)$, whose edges join $\alpha$ and $\alpha s$ for $s \in S$, satisfies $A = J\,\widehat{s}(R)\,J$ in the basis $\{g : g \in G\}$ of $\mathbb{C}[G]$, where $J$ is the unitary involution $J g = g^{-1}$, which fixes the constant vector (stated without proof in Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5, which identifies $A$ with $\widehat{s}(R)$; the conjugation by $J$ is added here).
- Prove that the trivial summand $1$ in $R$ corresponds to the constant-vector eigenspace of $\widehat{s}(R)$ with eigenvalue $1$ (stated without proof in Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove that $\lambda(X(G, S)) = \max_{\rho \in \widehat{G} \setminus \{1\}} \|\widehat{s}(\rho)\|$ (stated without proof in Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove that for each nontrivial unitary irreducible representation $\rho \in \widehat{G} \setminus \{1\}$ and each $1 \le i \le k$, the operator $\widehat{a}_i(\rho) = \frac{1}{2}(\rho(s_i) + \rho(s_i)^{-1})$ is self-adjoint (Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove that for each nontrivial unitary irreducible representation $\rho \in \widehat{G} \setminus \{1\}$ and each $1 \le i \le k$, $\|\widehat{a}_i(\rho)\| \le 1$ (stated without proof in Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove that for each nontrivial unitary irreducible representation $\rho \in \widehat{G} \setminus \{1\}$ and each $1 \le i \le k$, the operator $\widehat{p}_i(\rho) = \frac{1}{2}(I + \widehat{a}_i(\rho))$ satisfies $0 \le \widehat{p}_i(\rho) \le I$ (Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove that for each nontrivial complex irreducible representation $\rho \in \widehat{G} \setminus \{1\}$, $\mathbb{E}_{g \in G}[\rho(g)] = \frac{1}{|G|} \sum_{g \in G} \rho(g) = 0$ ([The uniform distribution has zero Fourier transform at non-trivial irreducibles](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-uniform-eq-zero.md)).
- Prove that for each nontrivial unitary irreducible representation $\rho \in \widehat{G} \setminus \{1\}$ and each $1 \le i \le k$, $\mathbb{E}[\widehat{p}_i(\rho)] = \frac{1}{2} I$ (Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove the operator Chernoff inequality: if $V$ is a $d$-dimensional Hilbert space and $A_1, \dots, A_k$ are i.i.d. random variables taking values in the cone $P(V)$ of positive self-adjoint operators on $V$ with $A_i \le I$ and $\mathbb{E}[A_i] = M \ge \mu I$, then for all $\varepsilon \in [0, 1/2]$, $\mathbb{P}\bigl[\frac{1}{k}\sum_{i=1}^k A_i \notin [(1 - \varepsilon)M, (1 + \varepsilon)M]\bigr] \le 2d \exp\bigl(-\frac{\varepsilon^2 \mu k}{2 \ln 2}\bigr)$ (used without proof in Landau and Russell, 2004, Section 2, Proposition 1, p. 4, citing Ahlswede and Winter, 2001, Strong converse for identification via quantum channels).
- Prove that for every $\rho \in \widehat{G} \setminus \{1\}$, applying the operator Chernoff inequality to $\widehat{p}_1(\rho), \dots, \widehat{p}_k(\rho)$ with $M = \frac{1}{2} I$ ($\mu = \frac{1}{2}$), $\varepsilon \in (0, 1/2]$, and $k = \lceil (2 \ln 2 / \varepsilon)^2 (\log_2 \Sigma(G) + b + 1) \rceil$ gives $\mathbb{P}\bigl[\frac{1}{k}\sum_{i=1}^k \widehat{p}_i(\rho) \notin [\frac{1-\varepsilon}{2} I, \frac{1+\varepsilon}{2} I]\bigr] \le 2 d_\rho \exp\bigl(-\frac{k \varepsilon^2}{4 \ln 2}\bigr) \le \frac{d_\rho}{\Sigma(G)} 2^{-b}$ (stated without proof in Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).
- Prove that $\lambda(X(G, S)) > \varepsilon$ holds if and only if $\frac{1}{k}\sum_{i=1}^k \widehat{p}_i(\rho) \notin [\frac{1-\varepsilon}{2} I, \frac{1+\varepsilon}{2} I]$ for some $\rho \in \widehat{G} \setminus \{1\}$ (Landau and Russell, 2004, Section 3, proof of Theorem 2, p. 5).

## Remarks

Landau and Russell (2004, Corollary 3) deduce that for every $\varepsilon \in (0, 1/2]$, choosing $k = \bigl((2 \ln 2)/\varepsilon + o(1)\bigr)^2 \log_2 \Sigma(G)$ independent uniform generators yields $\mathbb{E}[\lambda(X(G, S))] \le \varepsilon$.

## Sources

- Z. Landau and A. Russell, *Random Cayley graphs are expanders: a simple proof of the Alon–Roichman theorem*, Electron. J. Combin. 11(1) (2004), #R62, Theorem 2 and Corollary 3, [DOI: 10.37236/1815](https://doi.org/10.37236/1815).
