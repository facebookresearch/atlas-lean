# Equal capability indices and different defect probabilities

For specification limits $[7,13]$, consider two discrete distributions on the real line:

- $P$ assigns mass $1/32$ to each of $6$ and $14$, and mass $15/16$ to $10$.
- $Q$ assigns mass $1/2$ to each of $9$ and $11$.

Both are probability laws with finite second moment, mean $10$, variance $1$ and population
capability indices $C_p = C_{pk} = 1$. Their defect probabilities differ: for the set
$D = \{x \in \mathbb{R} : x < 7 \text{ or } x > 13\}$, we have $P(D) = 1/16$ and $Q(D) = 0$.

## Sources

- NIST/SEMATECH *e-Handbook of Statistical Methods*, Section 6.1.6, process capability indices $C_p$ and $C_{pk}$ and $C_{pk} = C_p(1 - k)$.
