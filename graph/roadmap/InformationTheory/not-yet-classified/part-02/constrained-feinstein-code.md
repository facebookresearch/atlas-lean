# Feinstein packing with an input constraint

Let $W$ be a channel on finite alphabets,
$p$ any input law, $q=pW$ its output law and $F$ a nonempty set of permitted inputs. At
threshold $\gamma>0$ and message count $M \in \mathbb{N}$, there are a deterministic encoder into $F$
and a decoder whose error for every message, multiplied by $p(F)$, is at most
$\Pr[W(Y\mid X)\lt \gamma q(Y)]+M/\gamma$ under the joint law $pW$. A decoder failure counts
as an error. The input law need not be supported on $F$. The cited Theorem 20.7 of Polyanskiy and Wu takes $M \ge 1$; the construction for all
$M \in \mathbb{N}$ (including $M = 0$) is proved here.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §20.2, Theorem 20.7, pp. 397–398, for finite alphabets. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
