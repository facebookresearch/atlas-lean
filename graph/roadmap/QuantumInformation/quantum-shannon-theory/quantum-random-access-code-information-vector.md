# Information revealed by a quantum random access code

**Definition (Watrous, §5.3, equations (5.287)–(5.289), pp. 302–303).** Consider a quantum random access code with $n$ input coordinates, input alphabet $\Sigma$, output alphabet $\Gamma$, encodings $\rho_x$ for $x=(x_1,\ldots,x_n)\in\Sigma^n$, and coordinate measurements $\mu_1,\ldots,\mu_n$. The input coordinates are independent and have common law $r$ on $\Sigma$. Write $w(x)=\prod_{j=1}^n r(x_j)$ and let $\eta(x)=w(x)\rho_x$ be the corresponding weighted ensemble.

For each $k\in\{1,\ldots,n\}$, the joint law of the input string $X=(X_1,\ldots,X_n)$ and the outcome $Z_k$ of measurement $\mu_k$ is

$$q_k(x,b)=\operatorname{Tr}\bigl(\mu_k(b)\,\eta(x)\bigr),\qquad x\in\Sigma^n,\ b\in\Gamma.$$

The vector of amounts of information revealed is $(\alpha_1,\ldots,\alpha_n)$, where

$$\alpha_k=I(X_k:Z_k)=H(X_k)+H(Z_k)-H(X_k,Z_k).$$

Here $H$ is Shannon entropy, using base-$2$ logarithms and omitting zero-probability terms. The entropies use the joint and marginal laws of $(X_k,Z_k)$ induced by $q_k$, so $\alpha_k$ is classical mutual information in bits (Watrous, Definition 5.1 and equation (5.6)). Each entry uses the law for its own measurement; no joint law of all the decoder outcomes is needed.

## Depends on

- [Quantum random access codes](quantum-random-access-codes.md)
- [Positive-operator-valued measurements and the Born rule](../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Shannon entropy](../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Mutual information of a finite joint law](../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.3, equations (5.287)–(5.289), pp. 302–303; §5.1.1, Definition 5.1, equation (5.1) and logarithm convention, pp. 250–251, and equation (5.6), p. 253. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
