# Quadratic polyregular functions escape every pebble bound

**Theorem (Bojańczyk).** For every pebble bound $k$, there is a polyregular function between words over finite alphabets of quadratic growth that no [$k$-pebble transducer](pebble-transducer-stack-discipline.md) computes. Here quadratic means that the maximum output length on inputs of length at most $n$ is $\Theta(n^2)$. The claim is about a function chosen for each bound, not a single function beyond all pebble transducers. By the [equivalence of the pebble models](classical-and-mso-pebble-models-agree.md), the separation also holds for the classical model (with the head counted).

The lower-bound examples are obtained by encoding the atoms in [alternating squaring](alternating-square-on-atom-labelled-trees.md). At tree height $h \ge 1$, the [atom-machine lower bound](alternating-squaring-pebble-lower-bound.md) and [deatomization theorem](deatomization-preserves-pebble-bound.md) give a finite-alphabet witness that needs at least $2h+1$ pebbles, so taking $2h \ge k$ rules out any prescribed bound $k$. Those results also give a finite-alphabet pebble transducer for the witness with $2h+1$ pebbles, hence an MSO interpretation. Encoding does not change the quadratic order for this family: each input label block is copied at most linearly many times in the number of input nodes, and constant-length blocks give inputs with a linear number of leaves and a quadratic number of leaf pairs.

By the [growth–dimension theorem](growth-rate-equals-mso-interpretation-dimension.md), the witnesses have least MSO dimension two. Thus dimension two already contains functions outside every fixed pebble bound, even though the levels agree at one: stack discipline imposes no restriction in dimension one. This corrects Lhote's LICS 2020 Theorem 10, which asserted that growth $O(n^k)$ sufficed for a $k$-pebble transducer.

## Depends on

- [Stack discipline for MSO pebble transducers](pebble-transducer-stack-discipline.md)
- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-string-to-string-mso-interpretations.md)
- [Growth rate of a polyregular function equals its MSO interpretation dimension](growth-rate-equals-mso-interpretation-dimension.md)

## Proof depends on

- [Classical and MSO pebble transducers compute the same functions at each level](classical-and-mso-pebble-models-agree.md)
- [Alternating squaring at height $k$ needs $2k+1$ pebbles with atoms](alternating-squaring-pebble-lower-bound.md)
- [Deatomization preserves the pebble bound](deatomization-preserves-pebble-bound.md)

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 1, Theorems 2.3 and 3.3, and the proof of Theorem 3.3 at the end of Section 3.2.
- N. Lhote, “Pebble minimization of polyregular functions”, LICS 2020, 703–712, [doi:10.1145/3373718.3394804](https://doi.org/10.1145/3373718.3394804); author's version [arXiv:2006.16645v1](https://arxiv.org/abs/2006.16645v1), Section 2, Theorem 10 (the statement corrected by Bojańczyk).
