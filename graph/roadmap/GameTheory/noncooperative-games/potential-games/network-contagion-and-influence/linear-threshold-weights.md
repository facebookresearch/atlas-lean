# Linear threshold weights

Let $G$ be a directed graph on a finite vertex set $V$, and write $N^-(v)$ for the
set of in-neighbours of $v$. A linear threshold weight model is a function
$w:V\times V\to\mathbb R$ with $w(u,v)\ge 0$ for every ordered pair, and with
$\sum_{u\in N^-(v)} w(u,v)\le 1$ for every $v$. Only incoming edges contribute
to this sum; an empty sum is zero.

## Related topics

- [Linear weights as threshold scores](linear-threshold-score.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Maximizing the Spread of Influence through a Social Network”, KDD 2003, the definition of the linear threshold model in §1, <https://www.cs.cornell.edu/home/kleinber/kdd03-inf.pdf>.
