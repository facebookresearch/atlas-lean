# Approximation of the lower joint spectral radius of tropical matrices

There is an algorithm that, given a finite nonempty set $\Gamma$ of square matrices of a common positive dimension over $\mathbb Z_{\max}$ and a positive integer $n$, returns a value $\alpha\in\mathbb Q\cup\{-\infty\}$ such that

$$
\alpha-\frac1n\ \le\ \rho(\Gamma)\ \le\ \alpha+\frac1n.
$$

Here $\rho(\Gamma)$ is the lower joint spectral radius.

## Depends on

- [Lower joint spectral radius of tropical matrices](lower-joint-spectral-radius.md)
- [Turing computable equals recursive](../../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [Word values with every state initial and final](all-states-word-value.md)
- [Translation of the lower joint spectral radius](translation-of-the-lower-joint-spectral-radius.md)

## Expansion

Isolate the approximation of the infimum of word value divided by word length for automata with nonpositive weights, used in the proof of Theorem 10. The cited distance-automata theorem is phrased as approximate comparison of two functions, not as this normalized infimum.

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §4.4, Theorem 10 and its proof, p. 19:10.
- T. Colcombet and L. Daviaud, “[Approximate comparison of distance automata](https://doi.org/10.4230/LIPIcs.STACS.2013.574)”, *STACS 2013*, LIPIcs 20, p. 575, Theorem 4.
