# Additive RAM simulation of a multitape Turing machine

Let $A$ be a language over a finite alphabet. Suppose a multitape Turing machine recognizes $A$ within $T(n)$ steps, where $T(n)\ge n$ for every input length $n$. For every cost function $l$ that is positive, nondecreasing on the positive integers, symmetric and subadditive, there is a fixed-program Cook–Reckhow RAM with cost function $l$ that recognizes $A$ within time $O(T(n)\,l(T(n)))$.

## Depends on

- [Multitape recognizers in the Cook–Reckhow simulation](cook-reckhow-multitape-recognizers.md)
- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)

## Proof depends on

- [Tape arrays in the RAM simulation](interleaved-array-access.md)

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §4, Theorem 2(b), p. 361, and the first paragraph of its proof on p. 362; §1, p. 355 (assumptions on $l$).
