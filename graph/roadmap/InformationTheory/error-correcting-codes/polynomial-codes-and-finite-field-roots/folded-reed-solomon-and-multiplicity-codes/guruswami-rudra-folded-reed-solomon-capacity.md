# Guruswami-Rudra: folded Reed-Solomon codes achieve list-decoding capacity

For $0<R<1$ and $0<\varepsilon<1-R$, there is a family of $s$-folded Reed-Solomon codes of rate at least $R$ and unbounded folded block length $n$. They list decode from a fraction $1-R-\varepsilon$ of errors in time $n^{O(1/\varepsilon)}$, with output lists of size $n^{O(1/\varepsilon)}$ and alphabet size $n^{O(1/\varepsilon^2)}$. For sufficiently large $n$ at each fixed $R$ and $\varepsilon$, the constants in these exponents and in $s=\Theta(1/\varepsilon^2)$ are independent of $R$ as $\varepsilon\to0^+$.

## Proof sketch

For $t$ interpolation variables, fit $Q(X,Y_1,\ldots,Y_t)$ at the evaluation point and the $t$ consecutive received symbols of each window within a folded block. Sufficient agreement forces $Q(X,f(X),f(\gamma X),\ldots,f(\gamma^{t-1}X))$ to vanish identically (Lemma 4.1). After removing common factors of $X^{q-1}-\gamma$ and reducing modulo that polynomial, the identity $f(\gamma X)\equiv f(X)^q$ turns candidate recovery into root finding for a nonzero univariate polynomial of degree at most $q^t$ (Section 4, after Lemma 4.1).

## Depends on

- [Folded Reed-Solomon codes](folded-reed-solomon-codes.md)

## Proof depends on

- [Guruswami–Sudan list decoding](../../list-decoding-bounds/list-decoding/exists-interpolant-dvd.md)
- [List-decoding capacity, achievability](../../list-decoding-bounds/list-decoding/exists-encoding-list-decodable.md)

## Sources

- Venkatesan Guruswami, Atri Rudra, "Explicit codes achieving list decoding capacity: error-correction with optimal redundancy", IEEE Transactions on Information Theory 54(1) (2008), STOC (2006); numbering of arXiv:cs/0511072v2: Lemma 4.1 and the root-finding step after it, Theorem 4.4, and Theorem 4.3 with $\lceil 2/\varepsilon \rceil$ interpolation variables and $\delta = \varepsilon/2$ for bounds that do not depend on $R$.
