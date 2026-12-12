# Alternating squaring at height $k$ needs $2k+1$ pebbles with atoms

For each integer $k \ge 1$, the [$k$-alternating square](alternating-square-on-atom-labelled-trees.md) is a word function of quadratic growth that is computed by a [pebble transducer with atoms](pebble-transducers-with-atoms.md) using $2k+1$ pebbles, but not by any such transducer with at most $2k$ pebbles. Quadratic means that the maximum output length over words of length at most $n$ grows as $\Theta(n^2)$.

The output tree has at most one node per ordered pair of input nodes. A family of height-$k$ trees with a linear number of leaves gives the matching lower bound by taking all leaf pairs. For the pebble upper bound, $2k$ nested loops maintain the alternating choice of the two paths. At depth $2k$, the head is on the second coordinate of the leaf label, the one that just advanced. The extra pebble copies the first atom without losing that head position. For the lower bound, choose input trees of arbitrarily large degree, labelled by distinct atoms. The [subrun bound](bounded-output-subtrees-of-pebble-subruns.md) at height $2k$ applies to each positive-height stretch. With $m$ dimension-zero states there are at most $m+1$ stretches, and the intervening configurations contribute only bounded output. Summing these bounds prevents a transducer with $2k$ pebbles from touching all output subtrees immediately below the root.

## Depends on

- [Alternating squaring of atom-labelled trees](alternating-square-on-atom-labelled-trees.md)
- [Pebble transducers with atoms](pebble-transducers-with-atoms.md)

## Proof depends on

- [Bounded-height pebble subruns touch few output subtrees](bounded-output-subtrees-of-pebble-subruns.md)

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 3.1.2, Lemma 3.5 and its proof using Lemma 3.6.
