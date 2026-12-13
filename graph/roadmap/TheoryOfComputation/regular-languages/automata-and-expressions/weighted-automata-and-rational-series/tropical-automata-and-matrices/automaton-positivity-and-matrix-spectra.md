# Automaton nonnegativity and tropical matrix spectra

Let $\mathcal A$ be a max-plus automaton with a positive number of states over a finite nonempty alphabet $\Sigma$. Suppose every state is both initial and final, with initial weight $0$ and final weight $0$ at every state. Let $f_{\mathcal A}(w)$ be the value of a nonempty word, and let $\Gamma_{\mathcal A}=\{\mu(a):a\in\Sigma\}$ be the set of letter transition matrices. The following are equivalent:

1. $f_{\mathcal A}(w)\ge 0$ for every $w\in\Sigma^+$.
2. $\|M\|_\infty\ge 0$ for every $M\in\langle\Gamma_{\mathcal A}\rangle$.
3. $\rho(M)\ge 0$ for every $M\in\langle\Gamma_{\mathcal A}\rangle$.
4. $\rho(\Gamma_{\mathcal A})\ge 0$.

Here $\langle\Gamma_{\mathcal A}\rangle$ is the generated matrix submonoid, $\|M\|_\infty$ is the largest entry, $\rho(M)$ is the spectral radius of one matrix, and $\rho(\Gamma_{\mathcal A})$ is the lower joint spectral radius.

## Depends on

- [Weighted automata over a semiring](../weighted-automata-over-a-semiring.md)
- [Products of matrices over the integer max-plus semiring](max-plus-matrix-products.md)
- [Spectral radius of a tropical matrix](tropical-matrix-spectral-radius.md)
- [Lower joint spectral radius of tropical matrices](lower-joint-spectral-radius.md)

## Proof depends on

- [Word values with every state initial and final](all-states-word-value.md)
- [Product formulas for the lower joint spectral radius](product-formulas-for-the-lower-joint-spectral-radius.md)

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §4.3, Lemma 7, pp. 19:8–19:9; §2.1, p. 19:3, and §2.2, p. 19:4, for the notation.
