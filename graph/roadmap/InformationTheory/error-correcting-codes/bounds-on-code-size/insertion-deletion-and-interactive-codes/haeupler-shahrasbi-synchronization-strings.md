# Haeupler–Shahrasbi synchronization strings

Synchronization strings reduce insertion–deletion errors to ordinary symbol errors and erasures, giving efficiently decodable codes that correct a delta fraction of insertions and deletions at rate approaching 1 minus delta over constant-size alphabets.

**Theorem (Haeupler–Shahrasbi, 2021).** For strings over an alphabet $\Sigma$, the insertion–deletion distance is the minimum number of single-symbol insertions and deletions transforming one string into the other (a substitution counts as one deletion plus one insertion). For every $\delta \in (0, 1)$ and $\epsilon > 0$ there is a finite alphabet $\Sigma$, whose size depends only on $\epsilon$ and is $\exp(\mathrm{poly}(1/\epsilon))$, and an explicit family of codes $C_n \subseteq \Sigma^n$ of rate at least $1 - \delta - \epsilon$ such that, from any string within insertion–deletion distance $\delta n$ of a codeword, the codeword can be recovered in time polynomial in $n$. The rate $1 - \delta$ cannot be exceeded by codes correcting a $\delta$ fraction of deletions over any alphabet.

## Expansion

An $\epsilon$-synchronization string $S \in \Sigma_S^n$ has the property that for all $i < j < k$ the edit distance between $S[i, j)$ and $S[j, k)$ is at least $(1 - \epsilon)(k - i)$; such strings exist over alphabets of size $\mathrm{poly}(1/\epsilon)$ and can be constructed efficiently. Attaching $S_i$ to the $i$-th symbol of a codeword of a near-MDS outer code over a large alphabet, the receiver re-aligns positions by a global repositioning algorithm using the synchronization string, turning $\delta n$ insertions and deletions into a pattern of symbol errors and erasures with weighted size $2 \cdot (\text{errors}) + (\text{erasures}) \le (\delta + O(\epsilon)) n$, which the outer code, of relative distance about $\delta + O(\epsilon)$, corrects. The rate upper bound holds because the decoder must recover the codeword from a fixed subsequence of length $(1 - \delta) n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Edit distance and the insertion–deletion error model.
- Synchronization strings, their existence and efficient construction.
- Near-MDS codes correcting errors and erasures efficiently.

## Depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [Singleton bound](../singleton-bound.md)

## Proof depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [Singleton bound](../singleton-bound.md)
- [Reed-Solomon codes meet the Singleton bound](../../reed-solomon-codes/min-dist-code-eq-singleton.md)
- [Berlekamp-Welch corrects every error of weight at most $\lfloor (n-k)/2 \rfloor$](../../reed-solomon-codes/decode-encode-add.md)

## Sources

- B. Haeupler and A. Shahrasbi, "Synchronization strings: codes for insertions and deletions approaching the Singleton bound", *Journal of the ACM* 68(5) (2021), Article 36, [doi:10.1145/3468265](https://doi.org/10.1145/3468265) (main theorem).
