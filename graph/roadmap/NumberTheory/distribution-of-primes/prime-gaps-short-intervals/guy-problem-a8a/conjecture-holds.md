# Conjecture holds

Resolved true: Ford-Green-Konyagin-Tao prove G(X) >= f(X) log X loglog X loglogloglog X /
(logloglog X)^2 with f tending to infinity, where G(X) is the largest prime gap below X. For any
c>0 and large X, take the maximal gap below X, at index n with p_n <= X, so n <= X. Since the
comparison function E is eventually increasing, the gap at n is > c E(X) >= c E(n). This gives
infinitely many n, matching the Lean target. primeGap (n-1) is the source's d_n under the
zero-based Nat.nth indexing, as documented. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: K. Ford, B. Green, S. Konyagin, T.
Tao, Large gaps between consecutive prime numbers, Ann. of Math. 183 (2016) 935-974,
arXiv:1408.4505, https://arxiv.org/abs/1408.4505; Erdos Problems #4,
https://www.erdosproblems.com/4. Moved from `OpenConjectures/NumberTheory/GuyProblemA8a`.
