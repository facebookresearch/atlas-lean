# Nisan–Wigderson generator

The Nisan–Wigderson generator evaluates one Boolean function on many sets of seed bits (in its analysis, the nearly disjoint sets of a design), one output bit per set.

**Definition.** Let $\ell, n, m$ be positive integers, let $S_1, \dots, S_m \subseteq \{1, \dots, \ell\}$ be sets with $|S_i| = n$ for every $i$, and let $f : \{0,1\}^n \to \{0,1\}$. For $z \in \{0,1\}^\ell$ and a set $S = \{j_1 < \dots < j_n\} \subseteq \{1, \dots, \ell\}$, write $z|_S = (z_{j_1}, \dots, z_{j_n}) \in \{0,1\}^n$ for the bits of $z$ indexed by $S$. The *Nisan–Wigderson generator* based on $f$ and $S_1, \dots, S_m$ is the map $\mathrm{NW}^f : \{0,1\}^\ell \to \{0,1\}^m$,

$$
\mathrm{NW}^f(z) = \bigl(f(z|_{S_1}), f(z|_{S_2}), \dots, f(z|_{S_m})\bigr).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. P. Vadhan, *Pseudorandomness*, *Foundations and Trends in Theoretical Computer Science* 7(1–3):1–336 (volume dated 2011, published 2012), doi:[10.1561/0400000010](https://doi.org/10.1561/0400000010); [published version](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), §7.4.2, Construction 7.23 (p. 234), with designs in Definition 7.21 (p. 233).
- N. Nisan and A. Wigderson, "Hardness vs randomness", *Journal of Computer and System Sciences* 49(2):149–167, 1994, doi:[10.1016/S0022-0000(05)80043-1](https://doi.org/10.1016/S0022-0000(05)80043-1): Section 2.3, "The Main Lemma", in the [authors' version](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NOAM/HARDNESS/final.pdf).
