# Undecidable nonnegativity for binary all-initial-and-final max-plus automata

Consider a max-plus automaton $\mathcal A$ on a two-letter alphabet $\Sigma$. The automaton has a positive number of states. Every state is both initial and final, with initial and final weights equal to $0$. Each transition weight lies in $\{-1,0,1\}$. There is no algorithm that decides, given such an automaton, whether the word value satisfies $f_{\mathcal A}(w)\ge 0$ for every nonempty word $w\in\Sigma^+$.

## Depends on

- [Weighted automata over a semiring](../weighted-automata-over-a-semiring.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Comparison of max-plus automata is undecidable with weights ±1](comparison-of-max-plus-automata-is-undecidable-w.md)

## Expansion

Separate the binary alphabet encoding that the source combines with its construction making every state initial and final. The preceding comparison theorem gives three letters under this state restriction, not two.

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §3.2, Theorem 5, first assertion, p. 19:7; the problem $\mathrm{Pos}_k(S)$ is defined in §3.1, p. 19:5, and the endpoint weights in §2.2, p. 19:4.
