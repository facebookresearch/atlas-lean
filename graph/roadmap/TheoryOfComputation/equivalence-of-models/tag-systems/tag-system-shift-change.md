# Shift change across a tag-system word

Let $T$ be a tag system over an alphabet $\Sigma$ with deletion number $\beta$. In a round through a word, a symbol is *read* when it is the leftmost symbol of a step. A word is entered with shift $z$ if its first symbol read is at position $z$, counting from zero, with $0\le z<\beta$.

Suppose $rv\in\Sigma^*$, $|v|\ge\beta$, and $r$ has shift change $s$: that is, $|r|=y\beta-s$ for some integer $y>0$ and $0\le s<\beta$. After a round of $T$ on $r$ entered with shift $z$, the word $v$ is entered with shift $(z+s)\bmod\beta$.

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)

## Sources

- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, §2.1, p. 651, the definitions of a round and a shift, and Lemma 2 (shift change).
