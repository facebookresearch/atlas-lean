# Valiant's theorem: context-free recognition in the time of Boolean matrix multiplication

Context-free grammar recognition reduces to Boolean matrix multiplication, breaking the $O(n^3)$ cubic barrier of Cocke–Younger–Kasami (CYK) parsing whenever subcubic Boolean matrix multiplication is available.

**Theorem (Valiant, 1975).** Let $G = (V, \Sigma, R, S)$ be a fixed context-free grammar in Chomsky normal form, and let $M(n)$ be the time on a random-access machine (RAM) required to multiply two $n \times n$ Boolean matrices, assuming $M(2n) \ge 2^{2+\varepsilon} M(n)$ for some constant $\varepsilon > 0$ (respectively $M(n) = O(n^2)$). Then membership of an input string $w \in \Sigma^n$ in $L(G)$ can be decided deterministically on a RAM in time $O(M(n))$ (respectively $O(n^2 \log n)$ when $M(n) = O(n^2)$).

In particular, for any exponent $\alpha > 2$ such that $n \times n$ Boolean matrices can be multiplied in time $O(n^\alpha)$, context-free recognition runs in time $O(n^\alpha)$.

## Depends on

- [Context-free languages](context-free-grammars/context-free-languages.md)
- [Chomsky normal form](chomsky-normal-form/is-chomsky-normal-form.md)

## Proof depends on

- [Correctness of the CYK recognizer](cyk-algorithm/the-cocke-younger-kasami-recognizer/cyk-accepts-iff.md)

## Expansion

Define the non-associative grammar product $A \star B$ on upper-triangular $n \times n$ matrices whose entries are subsets of nonterminals $2^V$, reducing one $n \times n$ product to $|R|$ Boolean matrix multiplications. Prove Valiant's recursive transitive-closure lemma: computing the least fixpoint $A^+ = A \cup (A^+ \star A^+)$ of an upper-triangular matrix $A$ reduces in $O(M(n))$ RAM time to computing the closure of two half-size diagonal blocks plus one rectangular closure of the upper-right quadrant. Show that the $(1, n)$-entry of $A^+$ matches the CYK parse table entry for $w$ ([CYK correctness](cyk-algorithm/the-cocke-younger-kasami-recognizer/cyk-accepts-iff.md)).

## Sources

- L. G. Valiant, "General context-free recognition in less than cubic time", *Journal of Computer and System Sciences* 10(2) (1975), 308–315.
