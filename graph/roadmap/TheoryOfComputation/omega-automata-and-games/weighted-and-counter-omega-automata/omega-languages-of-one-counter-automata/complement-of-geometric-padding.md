# One counter detects errors in geometric padding

Let $\Gamma$ be a finite alphabet, $D\subseteq\Gamma$ a set of data letters,
$z\in\Gamma\setminus D$ a marker and $m\ge 2$ an integer. For
$x=x_1x_2\cdots\in D^\omega$, define

$$
P_{m,z}(x)=x_1z^m x_2z^{m^2}x_3z^{m^3}\cdots .
$$

There is an algorithm that constructs a real-time Büchi one-counter automaton
for $\Gamma^\omega\setminus P_{m,z}(D^\omega)$ from $\Gamma,D,z,m$. The
alphabets are given as lists of distinct letters and the automaton by its finite
states, initial state, accepting states and transition table.

More precisely, the automaton can accept by reaching an accepting sink upon
witnessing any of the following errors, and accepts no other words:

1. The word does not start with a data letter, or a letter outside $D\cup\{z\}$ occurs.
2. The first data letter is followed by a gap of length different from $m$.
3. Two consecutive gaps have lengths $r,s$ with $r$ finite and $s\ne mr$.

For words starting in $D$ and using only $D\cup\{z\}$, the gap after a data
letter consists of the markers up to the next data letter. Its length is zero for
adjacent data letters and infinite if there is no next data letter. An infinite
gap exceeds every finite bound. An overrun is witnessed by the first marker past
the bound, not by the end of the gap.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [Computable maps on coded sets](../../../degrees-and-hierarchies/many-one-reducible-mk.md), using primitive recursive encodings and decodings of finite lists and tables.

## Proof depends on

None.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001), in the numbering of arXiv:0901.0373v1, Lemmas 3.7 and 3.8 (not read; unverified), for the use of the complement of a set of codes. The statement is derived here.
