# Every partial recursive function is computed by a two-counter program

Let $f : \mathbb{N} \rightharpoonup \mathbb{N}$ be a partial recursive function. There is a deterministic [two-register Minsky program](two-register-minsky-programs-and-reachability.md) with designated start and halt labels such that, for every $x, y \in \mathbb{N}$, the program started at the start label with register values $(2^x, 0)$ reaches the halt label with register values $(2^y, 0)$ exactly when $f(x)$ is defined and equal to $y$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)

## Proof depends on

- [Every partial recursive function is URM-computable](../partrec-to-urm.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../../turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290), Theorem Ia, pp. 449–450 (the two-integer instruction set and the input-output convention $S_1 = 2^x, S_2 = 0 \mapsto S_1 = 2^{f(x)}, S_2 = 0$).
