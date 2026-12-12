# Barak–Impagliazzo–Wigderson: extracting randomness from few independent sources

Barak, Impagliazzo and Wigderson used the finite-field sum-product theorem to extract nearly uniform bits from a constant number of independent sources, each of linear min-entropy.

**Theorem (Barak–Impagliazzo–Wigderson, 2006).** A random variable $X$ on $\{0,1\}^n$ has min-entropy at least $k$ if $\Pr[X = x] \le 2^{-k}$ for every $x$. For every constant $\delta \in (0, 1)$ there are $\ell = \mathrm{poly}(1/\delta)$, a constant $c > 0$ and a polynomial-time computable function $\mathrm{Ext} : (\{0,1\}^n)^{\ell} \to \{0,1\}^n$ such that for all independent random variables $X_1, \ldots, X_\ell$ on $\{0,1\}^n$, each of min-entropy at least $\delta n$, the distribution of $\mathrm{Ext}(X_1, \ldots, X_\ell)$ is within statistical distance $2^{-c n}$ of the uniform distribution on $\{0,1\}^n$.

## Expansion

The main construction works over a prime field. Using some of the independent sources together with a seeded disperser, it first finds, except with exponentially small probability, a prime $P \in [2^n, 2^{n+1})$, and embeds the inputs into $\mathbb{F}_P$. A prime field has no proper subfields, which matters: over $\mathbb{F}_{2^n}$ with $n$ even, independent uniform samples from the subfield $\mathbb{F}_{2^{n/2}}$ have entropy rate $1/2$, and $X Y + Z$ stays in that subfield, so the entropy does not grow.

The basic step uses the map $(x, y, z) \mapsto x \cdot y + z$. Every source of min-entropy $k$ is a convex combination of flat sources, so it suffices to treat flat sources. The sum-product theorem in $\mathbb{F}_P$ gives growth of $|A \cdot A + A|$ for sets $A$ of intermediate size, and Lemma 3.1 of the source upgrades it to a distributional statement with a smoothing loss: for independent sources $X, Y, Z$ of min-entropy $m$, the distribution of $X Y + Z$ is close (with error exponentially small in $m$) to a source of min-entropy at least $\min\{(1 + \varepsilon) m,\ 0.9 \log_2|\mathbb{F}_P|\}$, for an absolute constant $\varepsilon > 0$, independent of $\delta$. Iterating this step in a ternary tree of depth $i = \lceil \log_{1+\varepsilon}(1/\delta) \rceil$, which is logarithmic in $1/\delta$, with fresh independent sources at the $3^{i} = \mathrm{poly}(1/\delta)$ leaves, raises the entropy to $0.9\log_2|\mathbb{F}_P|$. Lemma 3.2 of the source then combines nine independent inputs of min-entropy at least $0.9\log_2|\mathbb{F}_P|$ in a two-source-type extractor $\mathrm{Ext}_2$, whose output is within distance $|\mathbb{F}_P|^{-0.01} \le 2^{-n/100}$ of uniform on $\mathbb{F}_P$. *Conversion to $n$ bits.* A single near-uniform element of $\mathbb{F}_P$ cannot simply be truncated: if $P = 2^n + r$, the uniform distribution on $\{0, \dots, P-1\}$ reduced modulo $2^n$ is at distance $r(2^n - r)/(P \cdot 2^n)$ from uniform, which can be a constant. Instead, condition on the prime $P$, which is a function of source blocks set aside for the prime search, so that the remaining sources stay independent with their min-entropy. Run the field extractor twice, on two disjoint groups of fresh sources, to get independent $a, b \in \mathbb{F}_P$ identified with $\{0, \dots, P-1\}$, and output $(P a + b) \bmod 2^n$. If $a, b$ were exactly uniform, $Pa + b$ would be uniform on $\{0, \dots, P^2 - 1\}$, and reducing a uniform element of $[M]$ modulo $q$ is at distance at most $q/(4M)$ from uniform, here $2^n/(4P^2) \le 2^{-n}/4$. *Error accounting.* Lemma 3.2's bound $|\mathbb{F}_P|^{-0.01} \le 2^{-n/100}$ applies to nine independent inputs that each **have** min-entropy at least $0.9 \log_2 P$, whereas Lemma 3.1 only makes the tree outputs **close** to such sources; the source handles this by a union bound, and so does the analysis here. Fix $\delta$ and the prime. At every node of a growth tree the inputs have min-entropy at least $\delta n$ (until the cap $0.9\log_2 P$ is reached, after which no growth step is needed), so the one-step smoothing error of Lemma 3.1 is at most $2^{-a\delta n}$ for the source's absolute growth constant $a > 0$. Replacing, level by level, each node's output by an independent witness of the guaranteed min-entropy and telescoping in total variation with the data-processing inequality charges at most $3^{i} \cdot 2^{-a\delta n}$ per tree, where $3^{i} = \mathrm{poly}(1/\delta)$ bounds its number of nodes. With two groups of nine trees, the actual output is therefore at distance at most

$$
18 \cdot 3^{i} \cdot 2^{-a\delta n} + 2 \cdot 2^{-n/100} + \frac{2^{-n}}{4} + p_{\mathrm{prime}}
$$

from uniform on $\{0,1\}^n$, where $p_{\mathrm{prime}}$ is the exponentially small failure probability of the prime search. For fixed $\delta$ this is $2^{-\Omega_\delta(n)}$, which is the displayed theorem with a constant $c = c(\delta) > 0$ depending on $\delta$, as its quantification $\forall \delta\, \exists c$ allows; no absolute exponent is claimed. The conversion doubles the number of sources, so $\ell = \mathrm{poly}(1/\delta)$ still holds. Section 3 of the source also mentions, in a footnote, a different route via leftover hashing that yields about $0.8 \log_2 P$ bits; it is not used here. (Section 3.4 of the source sketches an alternative route in characteristic two, based on a separate growth lemma, Lemma 3.14; it is not the construction described here.)

Key unstated prerequisites needed before this node is ready for formalization:

- Min-entropy, statistical distance, flat sources and independent-source extractors.
- Finding a prime in $[2^n, 2^{n+1})$ from independent sources with a seeded disperser.
- The sum-product theorem in prime fields and its distributional form for $X \cdot Y + Z$ with entropy bound $\min\{(1+\varepsilon)m, 0.9\log_2|\mathbb{F}|\}$ (Lemma 3.1).
- The final extractor on nine high-entropy inputs (Lemma 3.2), entropy amplification by iterated combination of independent sources, and the $n$-bit output map $(P a + b) \bmod 2^n$ applied to two independent field outputs, with the bound $q/(4M)$ for reducing a uniform element of $[M]$ modulo $q$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Barak, R. Impagliazzo and A. Wigderson, "Extracting randomness using few independent sources", SIAM Journal on Computing 36(4) (2006), 1095–1118, [doi:10.1137/S0097539705447141](https://doi.org/10.1137/S0097539705447141) (Theorem 1.1 and §1.4.1 for the main extractor; Section 3, Lemmas 3.1 and 3.2 with the absolute constant $\varepsilon$ and the recursion depth $\log_{1+\varepsilon}(1/\delta)$, for the prime-field construction, entropy growth and the final extractor; §3.4 for finding the prime; §3.4 and Lemma 3.14 for the alternative characteristic-two growth lemma).
