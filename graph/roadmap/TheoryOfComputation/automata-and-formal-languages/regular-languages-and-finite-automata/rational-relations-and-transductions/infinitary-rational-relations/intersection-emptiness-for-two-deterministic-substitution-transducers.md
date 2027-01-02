# Intersection emptiness for two deterministic substitution transducers

No algorithm decides, given two deterministic two-tape transducers $T$ and $T'$ with end markers over the same finite alphabets, whether their relations on finite words satisfy

$$
R(T)\cap R(T')=\varnothing.
$$

This remains undecidable under all of the following restrictions. Neither machine has $\varepsilon$-transitions. The first alphabet $I$ is a finite index set supplied with the machines, and the second is $B=\{0,1\}$. Each relation is the graph of a function $f:I^+\to B^*$ satisfying $f(uv)=f(u)f(v)$ for all nonempty words $u,v$. Here $I^+$ consists of all nonempty words over $I$. Images of individual letters may be empty.

## Depends on

- [Deterministic binary transducer with an end marker](deterministic-transducers-with-an-end-marker.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recognizing the graph of a finite word substitution on two tapes](recognizing-the-graph-of-a-finite-word-substitution-on-two-tapes.md)
- [Finite PCP solutions in the morphism presentation](../../../../undecidable-problems/post-correspondence-problem/pcp-iff-exists-nonempty-word.md)
- [The Post correspondence problem is undecidable over the binary alphabet](../../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Sources

- The result is derived here from the Post correspondence problem. C. Löding and C. Spinrath, "Decision
  Problems for Subclasses of Rational Relations over Finite and Infinite Words", *Discrete Mathematics &
  Theoretical Computer Science* 21(3), 2019, Article 4,
  doi:[10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), Proposition 1 in the numbering of arXiv:1803.06140v5,
  quote it from Rabin and Scott and from Berstel (not read; unverified).
