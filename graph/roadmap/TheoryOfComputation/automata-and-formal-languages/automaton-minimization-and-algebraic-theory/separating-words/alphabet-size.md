# Alphabet size does not change worst-case word separation

Let $n \ge 1$ be an integer and $\Sigma$ a finite alphabet with at least two letters. Write
$\operatorname{sep}_\Sigma(w,x)$ for the least number of states of a complete deterministic
finite automaton over $\Sigma$ that accepts $w$ and rejects $x$. Then

$$
\max_{w,x\in\Sigma^n,\ w\ne x}\operatorname{sep}_\Sigma(w,x) = S(n),
$$

where $S(n)$ is the corresponding maximum over the binary alphabet $\{0,1\}$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)
- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*,
  DCFS 2011, LNCS 6808, pp. 147–157, author version arXiv:1103.4513v1, §2, Proposition 2 (p. 3).
