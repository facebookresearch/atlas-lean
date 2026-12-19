# Valiant's theorem: context-free recognition in the time of Boolean matrix multiplication

Context-free grammar recognition reduces to Boolean matrix multiplication, breaking the $O(n^3)$ cubic barrier of Cocke–Younger–Kasami (CYK) parsing whenever subcubic Boolean matrix multiplication is available.

**Theorem (Valiant, 1975, Theorems 1–3).** Let $G = (V, \Sigma, R, S)$ be a fixed context-free grammar in Chomsky normal form (allowing $S \to \varepsilon$ for the empty word), and let $BM(n)$ denote the worst-case number of elementary bit operations required to multiply two $n \times n$ Boolean matrices. Assume $BM$ (and the induced recursive closure time $T_2$) is well-behaved in Valiant's sense (Theorem 2): $BM(2^{\lceil \log_2 n \rceil}) = O(BM(n))$ for padding to powers of two, and $BM(2^{m+1}) \ge 2^\gamma BM(2^m)$ for all $m$ and some constant $\gamma \ge 2$. Then membership of an input string $w \in \Sigma^n$ in $L(G)$ can be decided deterministically in $O(BM(n))$ elementary bit operations when $\gamma > 2$, and in $O(BM(n) \log n)$ bit operations when $\gamma = 2$.

In particular, for any achievable exponent $\alpha > 2$ such that $n \times n$ Boolean matrices can be multiplied in $O(n^\alpha)$ bit operations, context-free recognition runs in $O(n^\alpha)$ bit operations (and in $O(n^2 \log n)$ bit operations if $BM(n) = O(n^2)$).

## Depends on

- [Context-free languages](context-free-grammars/context-free-languages.md)
- [Chomsky normal form](chomsky-normal-form/is-chomsky-normal-form.md)

## Proof depends on

- [Correctness of the CYK recognizer](cyk-algorithm/the-cocke-younger-kasami-recognizer/cyk-accepts-iff.md)

## Expansion

Handle the empty word $w = \varepsilon$ directly via $S \to \varepsilon$. For $w = w_1 \cdots w_n \in \Sigma^n$ ($n \ge 1$), form the $(n+1) \times (n+1)$ strictly upper-triangular matrix $b$ indexed by boundary positions $1, \dots, n+1$ with $b_{i, i+1} = \{A \in V : (A \to w_i) \in R\}$ for $1 \le i \le n$ and $b_{i, j} = \emptyset$ otherwise, and define the non-associative grammar product $(a \cdot b)_{i, j} = \bigcup_k a_{i, k} \star b_{k, j}$ on matrices over $2^V$. Prove Valiant's three reductions (Theorems 1–3): (1) $w \in L(G) \iff S \in b^+_{1, n+1}$, giving recognition time $R(n) \le T(n+1) + O(n^2)$ (Theorem 1, matching [CYK correctness](cyk-algorithm/the-cocke-younger-kasami-recognizer/cyk-accepts-iff.md)); (2) compute the non-associative transitive closure $b^+$ via Valiant's overlapping recursive procedures $P_2, P_3, P_4$ and power-of-two padding (Theorem 2); and (3) reduce one $n \times n$ grammar-matrix product to Boolean matrix multiplication via $M(n) = O(BM(n))$ (Theorem 3).

## Sources

- L. G. Valiant, "General context-free recognition in less than cubic time", *Journal of Computer and System Sciences* 10(2) (1975), 308–315, Theorems 1–3 (technical report: CMU-CS, January 1974).
