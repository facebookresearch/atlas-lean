# Conditional sampling extends a nearly typical finite-alphabet word

A fixed word of positive length $n$ has $m_a$ occurrences of each context $a$ in a finite
alphabet. In those positions draw new symbols independently from a row law $K_a$ on a finite
alphabet. Compare the resulting joint frequencies with $q_aK_a(x)$ for a target context law
$q$. Their expected total variation is at most the TV of the original context frequencies
from $q$, plus $\sum_{a,x}\sqrt{m_a K_a(x)(1-K_a(x))}/(2n)$. The extra term is at most the
product of the two alphabet sizes divided by $2\sqrt n$. Contexts may themselves be pairs.
The same inequality between half-sums of absolute differences also holds for arbitrary real
reference context weights.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §25.2, Proposition 25.7 and proof, pp. 501–502, for asymptotic joint typicality in expected total variation under conditional sampling. The fixed-count bound with its explicit variance and alphabet-size terms, also valid for real reference weights, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
