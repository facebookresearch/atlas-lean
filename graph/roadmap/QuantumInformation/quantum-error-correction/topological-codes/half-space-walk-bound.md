# The half-space walk bound

Write $h_n$ for the number of length-$n$ half-space walks from the origin on the square
lattice and $\mu$ for its connective constant. There is a real $A>0$ such that for every
integer $n\ge 1$,

$$
h_n \le \exp(A\sqrt n)\,\mu^n.
$$

## Expansion

Define a bridge and the lists of bridges with strictly decreasing heights and total
length $n$. Separate the bound for the number of such lists (Lemma 2.1(2)) from the
injection of half-space walks into them (proof of Lemma 2.2). The former uses the count
of partitions into distinct parts to bound the number of ways to cut a bridge.

## Depends on

- [Half-space walks on the square lattice](square-lattice-half-space-walks.md)
- [The connective constant of the square lattice](square-lattice-connective-constant.md)

## Proof depends on

- [Growth rate of square-lattice walks](growth-rate-of-square-lattice-walks.md)

## Sources

- H. Duminil-Copin, S. Ganguly, A. Hammond and I. Manolescu, [*Bounding the number of self-avoiding walks: Hammersley–Welsh with polygon insertion*](https://arxiv.org/abs/1809.00760v2), Ann. Probab. 48 (2020), 1644–1692, arXiv version 2, §§2.1–2.2, pp. 6–8, Lemmas 2.1(2) and 2.2.
