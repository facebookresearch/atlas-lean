# Nayak's bound for quantum random access codes

Let $n$ be a positive integer, let $m$ be a nonnegative integer, and let $p\in[1/2,1]$. Let $\mathcal{Y}$ be a complex Euclidean space of dimension $2^m$, and let $\rho_x$ be a density operator on $\mathcal{Y}$ for each string $x=(x_1,\ldots,x_n)\in\{0,1\}^n$. For each $i\in\{1,\ldots,n\}$, let $\mu_i$ be a positive-operator-valued measurement on $\mathcal{Y}$ with outcomes $0$ and $1$.

Suppose that each bit can be recovered with success probability at least $p$, averaged over uniformly random strings and the measurement outcome: for every $i\in\{1,\ldots,n\}$,

$$
2^{-n}\sum_{x\in\{0,1\}^n}\operatorname{Tr}\bigl(\mu_i(x_i)\rho_x\bigr)\ge p,
$$

where $\operatorname{Tr}$ denotes the trace. Then

$$
m\ge (1-h_2(p))n,
$$

where $h_2$ is the binary entropy function in bits. The case $m=0$ is included through $\dim(\mathcal{Y})=1$.

## Expansion

- A stated source result establishing this averaged-success formulation. Watrous, Corollary 5.55, equation (5.308), instead assumes success at least the threshold for every string and every measured index.
- A stated result for the monotonicity of binary entropy on $[1/2,1]$, used in the proof of Watrous, Corollary 5.55, p. 306.
- The definitions of a quantum random access code and its vector of amounts of information revealed, referenced by Watrous, Theorem 5.53.

## Depends on

- [Binary entropy in bits](../../InformationTheory/error-correcting-codes/asymptotic-bounds-and-linear-code-existence/asymptotic-binary-code-rate/binary-entropy-bits.md)
- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Holevo's theorem](holevo-s-theorem.md)
- [Binary Fano inequality with zero probabilities](binary-fano-inequality-with-zero-probabilities.md)
- [Holevo information as classical-quantum mutual information and its bounds](classical-quantum-information/holevo-information-properties.md)
- Watrous, Theorem 5.53, equations (5.291)–(5.292): the bound on the total information revealed by a quantum random access code.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §15.2, Theorem 4. <https://arxiv.org/pdf/1907.09415v6>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.3, Theorem 5.53, Lemma 5.54, and Corollary 5.55, pp. 303–306. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
