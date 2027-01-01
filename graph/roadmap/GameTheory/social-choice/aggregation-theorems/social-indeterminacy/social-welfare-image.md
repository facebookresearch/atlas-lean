# Image of the social welfare function

Let $N$ be a set of voters and $A$ a set of alternatives. A game $v$ assigns a real worth to each coalition $S\subseteq N$, with $v(\emptyset)=0$. The **image** of the social welfare function $F_v$ on $A$ consists of all relations $T$ on $A$ for which some profile of strict linear orders $(R_i)_{i\in N}$ on $A$ satisfies

$$
a\,T\,b \quad\Longleftrightarrow\quad v(\{i\in N : a\,R_i\,b\})=1
$$

for every $a,b\in A$. Here $a\,R_i\,b$ means that voter $i$ prefers $a$ to $b$. For a strong simple game these relations are [tournaments](social-preference-tournament.md).

## Sources

- Background for strong simple games: G. Kalai, [“Social Indeterminacy”](https://doi.org/10.1111/j.1468-0262.2004.00543.x), *Econometrica* 72(5) (2004), 1565–1581, Section 1 (neutral social welfare functions), Definition 1.4 (not read; unverified).
