# Reduced cogrowth of a free presentation

Fix a free basis $X$ of size $m\ge 2$ in the free group $F_m$ and a normal subgroup $N\trianglelefteq F_m$. For $w\in F_m$ write $|w|_X$ for the length of its reduced word in the letters $X^{\pm1}$. The **reduced cogrowth** of the presentation $F_m/N$ with this basis is

$$
\gamma_X(N)=\limsup_{n\to\infty} a_n^{1/n},\qquad
a_n=\#\{w\in N: |w|_X=n\}\quad(n\ge 1).
$$

Use zero for the root of a zero count. The count is on a sphere in the free group: it counts reduced words mapping to the identity, not all strings that can be shortened by cancellations. Letters are distinguished in the free basis even when their images in the quotient coincide.

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Limit superior of the termwise roots](../../../../Analysis/sequences-and-series/convergence/convergence-tests/limsup-root-test/root-limsup.md), with term of index $j$ equal to $a_{j+1}$

## Proof depends on

None.

## Sources

- R. Szwarc, [*A short proof of the Grigorchuk–Cohen cogrowth theorem*](https://www.math.uni.wroc.pl/~szwarc/pdf/cogrowth.pdf), *Proc. Amer. Math. Soc.* 106 (1989), no. 3, pp. 663–665, p. 663, opening paragraph after the abstract (length, kernel spheres and their exponential rate).
