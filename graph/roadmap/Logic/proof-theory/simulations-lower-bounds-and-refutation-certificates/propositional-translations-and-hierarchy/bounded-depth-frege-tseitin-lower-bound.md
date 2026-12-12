# Bounded-depth Frege lower bounds for Tseitin contradictions

Constant-depth Frege refutations of Tseitin contradictions require size $\exp(\Omega(n^{c^{-d}}))$ on constant-degree expanders (Ben-Sasson) and $\exp(\Omega(n^{1/(58(d+1))}))$ on the odd $n \times n$ torus (Håstad, Theorem 6.5), forcing depth $\Omega(\log n / \log \log n)$ for polynomial-size proofs.

Let $\mathrm{Tseitin}(G, f)$ denote the unsatisfiable Tseitin contradiction on an undirected graph $G = (V, E)$ with odd total vertex charge.

**Theorem (Ben-Sasson; Håstad).**

1. *Constant-degree expanders (Ben-Sasson 2002):* On constant-degree expander graphs $G$ on $n$ vertices, every depth-$d$ Frege refutation of $\mathrm{Tseitin}(G, f)$ requires size $\exp(\Omega(n^{c^{-d}}))$ for an absolute constant $c > 1$, showing that polynomial-size Frege proofs require depth $\Omega(\log \log n)$.
2. *Odd $n \times n$ torus (Håstad 2020, Theorem 6.5 and Section 1):* On the $n \times n$ torus $G_n$ with $n$ odd and every vertex charge equal to $1$, for all sufficiently large $n$ and every depth $d \le \log n / (59 \log \log n)$, every depth-$d$ Frege refutation of the Tseitin contradiction on $G_n$ requires size

    $$
    \exp\Bigl(\Omega\bigl(n^{1 / (58(d+1))}\bigr)\Bigr).
    $$

    In particular (Section 1), any polynomial-size Frege refutation of the Tseitin contradiction on $G_n$ requires formula depth $\Omega(\log n / \log \log n)$.

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- E. Ben-Sasson, "Hard examples for the bounded depth Frege proof system", *Computational Complexity* 11(3–4):109–136, 2002, [doi:10.1007/s00037-002-0172-5](https://doi.org/10.1007/s00037-002-0172-5) (Theorem 1.1: exponential depth-$d$ Frege lower bound for Tseitin on expanders).
- J. Håstad, "On small-depth Frege proofs for Tseitin for grids", *Journal of the ACM* 68(1):1–31, 2020, [doi:10.1145/3425606](https://doi.org/10.1145/3425606), author's copy [https://people.kth.se/~johanh/jhgridfull.pdf](https://people.kth.se/~johanh/jhgridfull.pdf) (Section 2: odd $n \times n$ torus with unit charges; Theorem 6.5: $\exp(\Omega(n^{1/(58(d+1))}))$ size bound for $d \le \log n / (59 \log \log n)$ and sufficiently large $n$; Section 1: $\Omega(\log n / \log \log n)$ depth bound).
