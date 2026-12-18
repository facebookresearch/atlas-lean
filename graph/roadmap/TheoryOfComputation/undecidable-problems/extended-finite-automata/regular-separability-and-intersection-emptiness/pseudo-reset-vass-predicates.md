# Numerical predicates presented by binary reset VASS

A set $P\subseteq\mathbb N$ is a *pseudo-$\mathcal R$ predicate* if there is a reset VASS over
$\{0,1\}$ with language $L$ such that

$$
P=\nu(L)=\{\nu(w): w\in L\}.
$$

Here $\nu(\varepsilon)=0$, $\nu(w0)=2\nu(w)$ and $\nu(w1)=2\nu(w)+1$. No unique representation of
each number is required: $P$ is the image of the accepted words. The machine for $L$ is a finite
description of $P$.

## Depends on

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Binary value of a word](../../../complexity-classes/weisfeiler-leman-complexity/binary-value.md)

## Proof depends on

None.

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, §2 (the map $\nu$), §3 (pseudo-predicates) and §4, p. 51:5.
