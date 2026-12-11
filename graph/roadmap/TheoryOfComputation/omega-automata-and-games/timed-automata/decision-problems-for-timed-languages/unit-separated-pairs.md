# Unit-separated pairs in a finite timed word

Fix an integer $n\ge 2$, a finite alphabet $\Sigma$, and a letter $a\in\Sigma$. Let $A_n$ consist of the finite timed words over $\Sigma$ in which every letter is $a$ and there are at least $n$ distinct pairs of positions exactly one time unit apart.

More precisely, write the word as $(t_1,a)\cdots(t_k,a)$, where $k\ge 0$ and the $t_i$ are strictly positive delays between successive events, measured from time zero for the first event. A pair is an ordered pair of indices $1\le i<j\le k$ satisfying

$$
t_{i+1}+\cdots+t_j=1.
$$

The count is of pairs of positions, not of adjacent events. A word containing a letter other than $a$ does not belong to $A_n$.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md) (finite words in delay notation)

## Proof depends on

None.

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §2 and §4, first paragraph of the proof of Theorem 2 (the language $A_n$).
