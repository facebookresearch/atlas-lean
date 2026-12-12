# Levenshtein asymptotic bounds for deletion-correcting codes

For a fixed number s of deletions, the largest binary code of length n correcting s deletions has size between a constant times 2^n over n^(2s) and asymptotically s factorial times 2^n over n^s.

**Theorem (Levenshtein, 1965).** For integers $1 \le s \le n$ and $x \in \{0,1\}^n$ let $D_s(x)$ be the set of words of length $n - s$ obtained from $x$ by deleting exactly $s$ symbols. A code $\mathcal{C} \subseteq \{0,1\}^n$ corrects $s$ deletions if the sets $D_s(x)$, $x \in \mathcal{C}$, are pairwise disjoint; such a code also corrects any $t \le s$ deletions (since $D_s(x) = D_{s-t}(D_t(x))$) and, by Levenshtein, any combination of at most $s$ insertions and deletions. For fixed $s \ge 1$ let $D_s(n)$ denote the maximum size of a binary code of length $n$ correcting $s$ deletions. Then there is a constant $c_s > 0$ such that for all $n \ge s$,

$$
c_s \frac{2^n}{n^{2s}} \le D_s(n), \qquad \text{and} \qquad D_s(n) \le (1 + o(1))\, \frac{s!\, 2^n}{n^{s}} \quad (n \to \infty).
$$

## Expansion

Lower bound: two words conflict if their $s$-deletion sets intersect; a word $x$ conflicts with at most $\lvert D_s(x) \rvert \cdot \max_y \lvert I_s(y) \rvert = O(n^{2s})$ words, where $I_s(y)$ is the set of length-$n$ supersequences of $y$, so a greedy choice gives $2^n / O(n^{2s})$ codewords. Upper bound: the sets $D_s(x)$ for codewords are disjoint subsets of the output space $\{0,1\}^{n-s}$ of size $2^{n-s}$. If $x$ has $r(x)$ runs, then $\lvert D_s(x) \rvert \ge \binom{r(x) - s + 1}{s}$. Codewords with $r(x) \ge n/2 - n^{2/3}$ have $\lvert D_s(x) \rvert \ge (1 - o(1)) (n/2)^s / s!$, so there are at most $(1 + o(1))\, 2^{n-s} s! \, 2^s / n^s = (1 + o(1))\, s!\, 2^n/n^s$ of them; the number of words with fewer runs is $2^n e^{-\Omega(n^{1/3})} = o(2^n/n^s)$, since the run count of a uniform word is one plus a binomial variable with parameters $n - 1$ and $1/2$.

Key unstated prerequisites needed before this node is ready for formalization:

- Deletion balls $D_s(x)$, insertion balls, and the equivalence of deletion correction with combined insertion and deletion correction.
- The lower bound $\lvert D_s(x) \rvert \ge \binom{r(x) - s + 1}{s}$ in terms of the number of runs.
- Concentration of the number of runs of a uniformly random binary word.

## Depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)

## Proof depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [Gilbert–Varshamov bound](../exists-code-pow-le-card-mul-sum.md)
- [Levenshtein single-deletion correction by Varshamov–Tenengolts codes](levenshtein-vt-single-deletion.md)

## Sources

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals", *Soviet Physics Doklady* 10(8) (1966), 707–710 (translated from *Doklady Akademii Nauk SSSR* 163(4) (1965), 845–848) (main theorems).
- A. A. Kulkarni and N. Kiyavash, "Nonasymptotic upper bounds for deletion correcting codes", *IEEE Transactions on Information Theory* 59(8) (2013), 5115–5130, [doi:10.1109/TIT.2013.2257917](https://doi.org/10.1109/TIT.2013.2257917) (introduction, statement of Levenshtein's asymptotic bounds; main theorems for the nonasymptotic upper bounds).
