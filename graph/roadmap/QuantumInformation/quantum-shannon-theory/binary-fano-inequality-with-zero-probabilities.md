# Binary Fano inequality with zero probabilities

Let $X$ and $Y$ be classical registers with state set $\Sigma=\{0,1\}$. Let $q$ be their joint probabilistic state: $q(a,b)\ge 0$ for every $a,b\in\Sigma$ and

$$
\sum_{a\in\Sigma}\sum_{b\in\Sigma}q(a,b)=1.
$$

Assume that $X$ is uniform, meaning

$$
q[X](0)=q[X](1)=\frac12,
$$

where $q[X](a)=\sum_{b\in\Sigma}q(a,b)$. Let $\lambda\in[0,1]$ satisfy

$$
q(0,0)+q(1,1)=\lambda.
$$

Then

$$
I(X:Y)\ge 1-h_2(\lambda).
$$

Here $I(X:Y)$ is mutual information in bits and $h_2(\lambda)=H(\lambda,1-\lambda)$ is binary entropy. The state $q$ may have zero entries, and the interval for $\lambda$ includes both endpoints.

## Depends on

- [Shannon entropy](../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Binary entropy in bits](../../InformationTheory/error-correcting-codes/asymptotic-bounds-and-linear-code-existence/asymptotic-binary-code-rate/binary-entropy-bits.md)
- [Mutual information of a finite joint law](../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Conditional entropy of a finite joint law](../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)
- [Chain rule for entropy](../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Subadditivity of entropy](../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-le-add.md)
- [Mutual information in terms of entropies](../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-eq.md)
- Watrous, Lemma 5.54: the exclusive-OR register construction (5.301), its entropy (5.302), and the conditional-entropy identity (5.303).
- Watrous, equation (5.7): the identity relating mutual information and conditional Shannon entropy.
- Watrous, the text following Definition 5.1, p. 251: the entropy of a uniform binary register is one bit.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.3, Lemma 5.54, equations (5.300)–(5.305), pp. 304–305. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
