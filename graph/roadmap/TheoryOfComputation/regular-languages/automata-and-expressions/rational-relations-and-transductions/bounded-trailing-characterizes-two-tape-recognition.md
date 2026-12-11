# Bounded trailing characterizes deterministic two-tape recognition

Let $T$ be a finite-valued nondeterministic finite transducer that reads one input letter per step. Its input and output alphabets are $\Sigma$ and $\Gamma$. Then $T$ has bounded trailing if and only if there exists a deterministic two-tape finite automaton $A$ such that $L(A)=L(T)$ as subsets of $\Sigma^*\times\Gamma^*$.

The two directions use different hypotheses. Bounded trailing suffices for **any** such transducer, without a bound on the number of outputs per input (Theorem 14). Conversely, if the transducer is **finite-valued** and a deterministic two-tape automaton recognizes its relation, then it has bounded trailing (Theorem 15).

## Depends on

- [Finite-valued nondeterministic transducers](finite-valued-nondeterministic-transducers.md)
- [Bounded trailing of a transducer](bounded-trailing.md)
- [Deterministic two-tape finite automata](deterministic-two-tape-finite-automata.md)

## Proof depends on

- [Shortening trail blocks gives distinct outputs on one input](shortening-trail-blocks-gives-distinct-outputs.md). In the output-head-first case of the necessity proof, Claim 16 at $i=k$ gives $k+1$ outputs of different lengths on one input, contradicting the bound $k$. The input-head-first case instead pumps an output loop while leaving the input unchanged.

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section IV, Theorem 14 (sufficiency), and Section V, Theorem 15 (necessity).
