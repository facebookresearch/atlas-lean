# IP is contained in QIP

Every language with a classical interactive proof belongs to $\mathsf{QIP}$:
$\mathsf{IP} \subseteq \mathsf{QIP}$. In particular, the soundness bound of $1/3$ in the
quantum proof must hold against every quantum prover, not just those sending classical replies.

## Expansion

The bound for a fixed classical game addresses the prover's power. A separate step is needed
for the verifier: give a uniform circuit implementation of the classical transcript game with
private coins and dephased messages. Account for the length cap, the treatment of invalid
encodings and the zero-round case. Relate the optimum over classical strategies to the
transcript functions quantified over in the definition of $\mathsf{IP}$.

## Depends on

- [The class IP](../../complexity-classes/time-and-space-complexity-classes/ip.md)
- [QIP for decision problems](qip-for-decision-problems.md)

## Proof depends on

- [Interactive-proof game](../../complexity-classes/time-and-space-complexity-classes/ipgame.md)
- [Quantum interaction semantics](quantum-interaction-semantics.md)
- [Quantum provers against a classical verifier](quantum-provers-against-a-classical-verifier.md)

## Sources

- John Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1),
  arXiv:0804.3401v1 (2008), §VI.1, pp. 25–26 (thresholds and prover quantifiers), and
  §VI.2, p. 26, opening paragraph (simulation of classical proofs).
- Thomas Vidick and John Watrous, [*Quantum Proofs*](https://arxiv.org/abs/1610.01664v1),
  *Foundations and Trends in Theoretical Computer Science* 11(1–2) (2015), arXiv:1610.01664v1,
  §4.1.3, pp. 73–74, Definition 4.1 and (4.9)–(4.10) (inclusion with the same bounds).
