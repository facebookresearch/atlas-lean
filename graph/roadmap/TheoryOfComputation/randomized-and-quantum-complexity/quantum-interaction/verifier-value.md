# Value of a quantum verifier

Fix a verifier $V$ and an input $x$ in a finite-message quantum interaction. For each compatible prover $P$, let $p_{\mathrm{acc}}(V,P;x)$ be the probability that $V$ accepts after interacting with $P$ on $x$. The value at this input is

$$
\omega(V;x)=\sup_{P} p_{\mathrm{acc}}(V,P;x).
$$

The message spaces and the verifier's operations are fixed. The supremum ranges over **both** the prover's finite-dimensional private memory spaces and its channels with those message interfaces. It is not an optimization over channels on just one prescribed prover workspace. With no messages, the value is the acceptance probability of the verifier alone.

## Depends on

- [Turns in a quantum interaction](turns.md)
- [Acceptance probability for a fixed prover](acceptance-probability.md)

## Proof depends on

None.

## Sources

- G. Gutoski and J. Watrous, “Toward a general theory of quantum games,” STOC 2007, [arXiv:quant-ph/0611234v2](https://arxiv.org/abs/quant-ph/0611234v2), §3, Definitions 3–4 (compatible strategies, unrestricted finite memory, and empty messages), and §4, Theorem 9 (optimization of a designated outcome over all compatible strategies).
- J. Watrous, “Quantum computational complexity,” *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [arXiv:0804.3401v1](https://arxiv.org/abs/0804.3401v1), §§VI.1–2 (arbitrary provers, verifier's final measurement, and the zero-message case).
