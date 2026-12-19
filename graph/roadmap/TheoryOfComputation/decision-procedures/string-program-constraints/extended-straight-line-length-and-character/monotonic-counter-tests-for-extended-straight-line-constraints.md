# Counter data and terminal tests for the extended straight-line core

For a concatenation-free extended straight-line constraint, consider the solution transducer for its string part, with one track for each string variable. The monotonic-counter construction in §5.1.4 uses a counter $C_{x,a}$ for each letter count on the track of $x$, an integer counter $I_u$ for each integer variable $u$, and two counters $P_t,F_t$ for each distinct character term $t=x[u]$ (with constants replaced by variables). The intended meanings of $P_t$ and $F_t$ are a guessed position on the track of $x$ and its completion flag. The flag is initially zero and is set to one when the position has been selected; the position counter no longer advances after that flag is set. The character at a selected position is taken from a fixed table of desired letters for the terms.

The terminal arithmetic test is the conjunction of the original integer constraint with $u$, $|x|$, and $|x|_a$ interpreted as $I_u$, $\sum_{a\in\Sigma} C_{x,a}$, and $C_{x,a}$ respectively, and, for every $t=x[u]$, the conditions

$$
I_u=P_t,\qquad F_t=1.
$$

This is a test on the counter vector at an accepting configuration. It is not itself a test for reachability. In the construction the table of desired letters comes from an assignment satisfying the character constraint.

## Depends on

- [Monotonic counter machines](monotonic-counter-machines.md)
- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)
- [Acyclic transducer constraints are PSPACE-complete](../acyclic-transducer-constraints-are-pspace-complete.md) (the multitrack solution relation used in Proposition 14, not the hardness result).

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.4, the counter list and meanings, the completion flag, and the definition of $\varphi'_{\mathrm{int}}$ preceding Lemma 15. This page specifies the counters and terminal test, not a per-configuration equivalence.
