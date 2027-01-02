# Bounded trailing characterizes deterministic two-tape verification

Let $T$ be a [nondeterministic finite transducer](finite-valued-transducers.md) with input alphabet $\Sigma$ and
output alphabet $\Gamma$. For **finite-valued** $T$, the following are equivalent:

1. $T$ has [bounded trailing](bounded-trailing.md).
2. Some [deterministic two-tape automaton](deterministic-two-tape-automata.md) $A$ over $\Sigma,\Gamma$ accepts
   exactly the pairs in $L(T)$, including agreement on the empty input.

The implication from 1 to 2 holds for **every** $T$, without the finite-valued hypothesis.

## Depends on

- [Finite-valued, functional and unambiguous transducers](finite-valued-transducers.md)
- [Deterministic two-tape automata on finite words](deterministic-two-tape-automata.md)
- [Bounded trailing of a transducer](bounded-trailing.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Given a trailing bound, the construction in §IV keeps a window of
the proposed output and a set of possible transducer states with offsets into that window. The window length need not
exceed the trailing bound plus a bound on the number of letters emitted in one step. In the reverse direction the hypothesis
matters: Example 12 gives a transducer with unbounded trailing for the relation of pairs $(0^n,0^m)$ with
$n,m\in\mathbb N$ and $m\le 2n$, which a deterministic two-tape automaton accepts.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §III, Example 12; §IV, construction and Theorem 14; §V, Theorem 15 with Claim 16.
