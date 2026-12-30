# Binary tag systems that halt when a cyclic tag system uses an appendant

There is an algorithm that takes a [cyclic tag system](cyclic-tag-systems.md) with $m$ appendants, an index $h$ with $0 < h < m$ and a tape $w$, and returns an integer $\beta \ge 2$ and a word $u = u_0 u_1 \cdots u_\ell$ over $\{b, c\}$ with $\ell \ge \beta - 1$, such that the following are equivalent:

1. the run of the cyclic tag system from phase $0$ and tape $w$ reaches a configuration with phase $h$ whose tape begins with $Y$;
2. the [tag system](tag-systems-and-cyclic-tag-systems.md) with alphabet $\{b, c\}$, deletion number $\beta$ and rules $b \to b$ and $c \to u b$ halts on the word $u_{\beta-1} u_\beta \cdots u_\ell\, b$.

## Depends on

- [Tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Cyclic tag systems](cyclic-tag-systems.md)

## Proof depends on

None.

## Expansion

This node is still to be broken down. A good expansion follows Section 3 of the source below (Lemma 8, Table 2 and the proof of Lemma 9), and has pages for

- the words over $\{b, c\}$ that encode a tape and a phase of the cyclic tag system;
- the word $u$ for given appendants, with its length and the choice of $\beta$;
- the simulation of one step of the cyclic tag system by steps of the tag system, for each of the two letters;
- the behaviour of the tag system after the appendant with the index $h$ has been used, up to its halt.

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.649/LIPIcs.STACS.2015.649.pdf>, Section 3, with Lemma 8, Lemma 9 and its proof, and Table 2, pp. 651–656.
