# Axler's upper bound for the $n$th prime

For every integer $n \ge 46254381$, the $n$th
prime $p_n$ (so that $p_1 = 2$) satisfies
$p_n < n \left(\log n + \log\log n - 1 + \frac{\log\log n - 2}{\log n} -
\frac{(\log\log n)^2 - 6 \log\log n + 10.667}{2 \log^2 n}\right)$.

## Informally uses

- [Axler's parametric upper bound for the $n$th prime](axler-nth-prime-bounds-proof/parametric-upper-bound.md)
  (Proposition `prop301`), applied with $A_0 = 0.87$ and $A_1 = 155.32$ in two steps: first with
  $a_0(n) = -(\log\log n)^2 + 6\log\log n$ and $N_2 = 688383$, then with $a_0(n) = 10.641$ and
  $N_2 = 39529802$, each followed by a computer check of finitely many cases (lines 571–645)
- [$\log n \ge 0.87 \log p_n$ for large $n$](axler-nth-prime-bounds-proof/log-ge-eighty-seven-hundredths-log-nth-prime.md)
  (Lemma `lem303`), for $N_0 = 1338564587$
- [Nonnegativity of $F_1$](axler-nth-prime-bounds-proof/f1-nonnegative.md) (Lemma `lem304`), for
  $N_1 = 100720878$

The first step's choice $N_2 = 688383$ rests on Dusart's upper bound for $p_n$, which the source
cites as its (1.10) (lines 147–152).

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Theorem `thm101`, equation (1.12), lines 160–166 of https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex. Context at lines 148–158 distinguishes this refinement from the weaker earlier Dusart bound.
