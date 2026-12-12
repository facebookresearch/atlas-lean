# Kopparty–Saraf–Yekhanin high-rate locally decodable multiplicity codes

Multivariate multiplicity codes, which evaluate a polynomial together with all its low-order derivatives, achieve rate arbitrarily close to one while being locally correctable with n to the epsilon queries.

**Theorem (Kopparty–Saraf–Yekhanin, 2014).** For integers $m \ge 1$, $s \ge 1$, a prime power $q$ and $0 \le d < sq$, the multiplicity code $\mathrm{Mult}^{m}_{s}(d, q)$ maps a polynomial $f \in \mathbb{F}_q[X_1, \ldots, X_m]$ of total degree at most $d$ to the table, indexed by $a \in \mathbb{F}_q^m$, of the tuples $(f^{(\mathbf{i})}(a))_{|\mathbf{i}| < s}$ of all Hasse derivatives of order less than $s$; its alphabet is $\Sigma = \mathbb{F}_q^{\binom{m+s-1}{m}}$, its length is $n = q^m$, its rate is $\binom{d+m}{m} / \bigl(\binom{m+s-1}{m} q^m\bigr)$, and its relative distance is at least $1 - d/(sq)$. For every $\epsilon > 0$ and $\alpha > 0$ there are $\delta > 0$ and, for infinitely many $n$, choices of $m$, $s$, $q$ and $d$ such that $\mathrm{Mult}^{m}_{s}(d, q)$ has length $n$, rate at least $1 - \alpha$, and is locally correctable from a $\delta$ fraction of errors with $O(n^{\epsilon})$ queries: there is a randomized algorithm that, given $a \in \mathbb{F}_q^m$ and oracle access to any $w \in \Sigma^n$ within relative distance $\delta$ of a codeword $c$, reads $O(n^{\epsilon})$ symbols of $w$ and outputs the symbol $c_a$ with probability at least $2/3$, in time $n^{O(\epsilon)}$.

## Expansion

Restricting $f$ to a line through $a$ in direction $b$ gives a univariate polynomial whose Hasse derivatives along the line, up to order $s - 1$, are linear combinations of the derivatives of $f$ at the points of the line, so the restriction of a multiplicity codeword to a line is a univariate multiplicity codeword. The local corrector picks random directions, decodes each restricted univariate multiplicity code (of length $q$) from its noisy values, and solves the resulting linear system for all derivatives of order less than $s$ at $a$. Taking $m$ about $1/\epsilon$ makes the $O(q)$ queries per line of order $n^{\epsilon}$; taking $s$ large with $d = (1 - \tau) s q$ makes the rate $\binom{d+m}{m}/(\binom{m+s-1}{m} q^m) \to (1-\tau)^m$, which is close to $1$ for small $\tau$, while the distance stays at least $\tau$. Local correction of codeword symbols, not decoding of message symbols, is what is claimed.

Key unstated prerequisites needed before this node is ready for formalization:

- Hasse derivatives of multivariate polynomials over finite fields and the multiplicity Schwartz–Zippel lemma giving the distance bound.
- Restriction of multiplicity codewords to lines and decoding of univariate multiplicity codes.
- The rate formula of multiplicity codes and the choice of parameters.

## Depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Univariate multiplicity codes](../../folded-reed-solomon-and-multiplicity-codes/univariate-multiplicity-codes.md)

## Proof depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Univariate multiplicity codes](../../folded-reed-solomon-and-multiplicity-codes/univariate-multiplicity-codes.md)
- [Local decoding of Reed-Muller codes from punctured lines](../../reed-muller-codes-and-local-decoding/local-decoding-of-reed-muller-codes-along-lines.md)
- [Self-correction of Reed-Muller codes by interpolation along lines](../../reed-muller-codes-and-local-decoding/self-correction-of-reed-muller-codes.md)

## Sources

- S. Kopparty, S. Saraf and S. Yekhanin, "High-rate codes with sublinear-time decoding", *Journal of the ACM* 61(5) (2014), Article 28, [doi:10.1145/2629416](https://doi.org/10.1145/2629416) (main theorem).
