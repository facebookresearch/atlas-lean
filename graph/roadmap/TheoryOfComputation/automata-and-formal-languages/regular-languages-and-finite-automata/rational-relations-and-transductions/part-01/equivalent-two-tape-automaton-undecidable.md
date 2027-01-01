# Whether a finite-valued transducer has an equivalent deterministic two-tape automaton is undecidable

Given a [finite-valued nondeterministic finite transducer](finite-valued-transducers.md) $T$ by its finite
description, it is undecidable whether there exists a [deterministic two-tape automaton](deterministic-two-tape-automata.md)
$A$ over the same input and output alphabets $\Sigma,\Gamma$ such that

$$
\forall x\in\Sigma^*,\ \forall y\in\Gamma^*,\qquad (x,y)\in L(A)\iff (x,y)\in L(T).
$$

The question remains undecidable under either stronger promise on $T$: functionality or unambiguity.
The automaton is not part of the input. It must verify the given pair, not produce the output from the input.

## Depends on

- [Finite-valued, functional and unambiguous transducers](finite-valued-transducers.md)
- [Deterministic two-tape automata on finite words](deterministic-two-tape-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded trailing characterizes deterministic two-tape verification](bounded-trailing-criterion.md)
- [Bounded trailing is undecidable even for unambiguous transducers](bounded-trailing-undecidable.md)

## Remarks

The source's claims beyond the statement above. Burjons, Frei and Raszyk (§I, Figure 1 and the discussion of
decidability; §VII) distinguish the theorem from the earlier result of Fischer and Rosenberg for nondeterministic
two-tape automata, whose reduction used relations that were not finite-valued. They contrast verification with
[determinization of a transducer](subsequentiality-of-a-rational-function-is-decidable.md): for functional NFTs
Choffrut's twinning property gives a criterion testable in polynomial time.

For the comparison of expressive power, the authors discard pairs with empty input. On nonempty inputs the
relations of finite-valued deterministic two-tape automata form a proper subclass of the finite-valued NFT
relations. The analogous inclusion is strict for functional relations, even with unambiguous NFTs on the
transducer side (§I, Figure 1; §VI, discussion before Claim 21; §VII). The equality in the decision problem
above has no such restriction.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, [LICS 2021](https://lics.siglog.org/lics21/program/index.html), read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §I, Figure 1 and discussion; §§IV–V, Theorems 14–15; §VI, Claims 21–22 and Theorem 23; §VII, conclusion.
