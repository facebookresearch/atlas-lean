# Random covering bound for an arbitrary test set

Let $p$ be a finite source law, $W$ a channel to a finite alphabet and $q=pW$ its output law.
Independently of $X\sim p$, sample $M$ words independently from $q$. For any set $F$ of
input-output pairs, the probability that none of these words pairs with $X$ in $F$ is at most
$e^{-M/\gamma}$ plus the joint probability under $pW$ of being outside $F$ or having
$W(y\mid x)>\gamma q(y)$, for every $\gamma>0$. The very same random-codebook law works for
every $F$; an empty codebook misses every pair.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §25.2, proof of Theorem 25.5, pp. 498–499. For an i.i.d. block source the proof displays the miss-probability bound with γ > M before taking a limit. Here the bound is proved for any finite joint law, any codebook size (including zero) and every γ > 0. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
