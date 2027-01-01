# Deatomization preserves the pebble bound

Let $A$ be a countably infinite alphabet of atoms and $\Sigma,\Gamma$ finite ordinary alphabets. Fix a pebble bound $k$. A function $f\colon(\Sigma\sqcup A)^*\to(\Gamma\sqcup A)^*$ is computed by a [$k$-pebble transducer with atoms](pebble-transducers-with-atoms.md) **if and only if** it is atom-oblivious and its [deatomization](atom-oblivious-functions-have-unique-deatomization.md) is computed by a [$k$-pebble transducer over finite alphabets](pebble-transducer-stack-discipline.md) on encoded inputs. The same $k$ occurs on both sides.

In the forward direction, an atom is copied by scanning its whole encoded block, without using another pebble. The reverse direction must show that allowing the finite-alphabet machine to inspect block lengths gives it no advantage under the atom-obliviousness hypothesis.

## Depends on

- [Pebble transducers with atoms](pebble-transducers-with-atoms.md)
- [Stack discipline for MSO pebble transducers](pebble-transducer-stack-discipline.md)
- [An atom-oblivious function has a unique deatomization](atom-oblivious-functions-have-unique-deatomization.md)

## Proof depends on

None.

## Expansion

The reverse implication needs the proof stages in Appendix D: normalization so an atom-producing run has full stack height and visits only a bounded number of blocks (Lemma D.1); reduction to one contributing block using the affine dependence on block lengths; and extraction of the atom machine from the normalized transducer (Lemma D.12).

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Theorem 3.10 and Appendix D, Sections D.0.1–D.0.3.
