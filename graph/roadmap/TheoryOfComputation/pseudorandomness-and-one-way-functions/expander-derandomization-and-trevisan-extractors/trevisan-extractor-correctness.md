# Trevisan's list-decoding reconstruction theorem for extractors

Given an $(\varepsilon/m, (m/\varepsilon)^2)$-list-decodable code and an $(\ell, a)$-design with $m \cdot 2^a \le k/2$ and $k/2 > 2 + 3\log_2(m/\varepsilon)$, Trevisan's construction is a $(k, 2\varepsilon)$-extractor via hybrid reconstruction.

## Statement

Let $n, k, m, d, \ell, a \ge 1$ and $\varepsilon \in (0, 1/4)$. Suppose $\mathrm{Enc} : \{0,1\}^n \to \{0,1\}^{2^\ell}$ is $(\varepsilon/m, L)$-list-decodable with $L \le (m / \varepsilon)^2$ (every Hamming ball of radius $1/2 - \varepsilon/m$ contains at most $(m/\varepsilon)^2$ codewords), and $S_1, \dots, S_m \subseteq [d]$ is an $(\ell, a)$-design ($|S_i| = \ell$ and $|S_i \cap S_j| \le a$ for all $i \ne j$) satisfying

$$
m \cdot 2^a \le \frac{k}{2} \qquad \text{and} \qquad \frac{k}{2} > 2 + 3 \log_2(m / \varepsilon).
$$

Then Trevisan's construction $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is a $(k, 2\varepsilon)$-extractor: for every random variable $X$ on $\{0,1\}^n$ with min-entropy $H_\infty(X) \ge k$ and independent uniform $Y \sim U_d$,

$$
\Delta\bigl(\mathrm{Ext}(X, Y),\; U_m\bigr) \le 2\varepsilon.
$$

## Proof

Fix any statistical test $T : \{0,1\}^m \to \{0,1\}$ and call a source $x \in \{0,1\}^n$ *bad* if $|\Pr_Y[T(\mathrm{Ext}(x, Y)) = 1] - \Pr[T(U_m) = 1]| > \varepsilon$. By Yao's hybrid argument (Trevisan, Lemma 10), for each bad $x$ there exist a hybrid index $i \in [m]$, a sign bit, and fixed values for the bits of $Y$ outside $S_i$ together with the lookup tables of $\overline{x}(y|_{S_j})$ for $j < i$ ($(i - 1) 2^a$ bits) and the $m - i$ fixed later outputs ($m - i$ bits), defining a next-bit predictor $P$ whose output agrees with $\mathrm{Enc}(x)$ on at least a $1/2 + \varepsilon / m$ fraction of $\{0,1\}^\ell$. Counting choices of $i$ and the advice ($\log_2 m + (i - 1)2^a + (m - i) < \log_2 m + m \cdot 2^a$ bits, as in Trevisan's proof of Lemma 10) and sign/complement bits ($2$ bits) yields at most $2^{m \cdot 2^a + \log_2 m + 2}$ distinct predictors. By list decodability (Lemma 6 and Lemma 11), each predictor covers at most $L \le (m / \varepsilon)^2$ bad sources, so the total number of bad sources is at most

$$
2^{2 + 3\log_2 m + 2\log_2(1/\varepsilon) + m \cdot 2^a} = 2^{(2 + 3\log_2(m/\varepsilon)) + m \cdot 2^a - \log_2(1/\varepsilon)} < \varepsilon \cdot 2^k,
$$

using $m \cdot 2^a \le k/2$ and $2 + 3\log_2(m/\varepsilon) < k/2$. Since $H_\infty(X) \ge k$, bad sources carry probability mass at most $\varepsilon$ (contributing at most $\varepsilon$ to the test advantage), while good sources each contribute at most $\varepsilon$, bounding $|\Pr[T(\mathrm{Ext}(X, Y)) = 1] - \Pr[T(U_m) = 1]| \le 2\varepsilon$.

## Depends on

- [Trevisan's seeded randomness extractor construction](trevisan-extractor-construction.md)
- [Guessing probability, min-entropy and collision probability](../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Proof depends on

- [Trevisan's seeded randomness extractor construction](trevisan-extractor-construction.md)
- [Next-bit predictors and distinguishers: exact transfer and the positional sum bound](../../../ComputerScience/cryptography/security-games/computational-indistinguishability-of-ensembles/predictor-distinguisher-correspondence.md)
- [Guessing probability, min-entropy and collision probability](../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Sources

- L. Trevisan, "Extractors and pseudorandom generators", *Journal of the ACM* 48(4):860–879, 2001, Lemma 6, Lemma 10, Lemma 11, and Theorem 12, [https://doi.org/10.1145/502090.502099](https://doi.org/10.1145/502090.502099).
