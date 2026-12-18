# Forbes–Kelley: pseudorandom generators for read-once branching programs in any order

Forbes and Kelley gave explicit pseudorandom generators with polylogarithmic seed length for polynomial-size read-once branching programs that read their input bits in an unknown order.

**Theorem (Forbes–Kelley, 2018).** For every constant $c \ge 1$ there is an explicit pseudorandom generator $G : \{0,1\}^{\ell} \to \{0,1\}^n$ with seed length $\ell = O(\log^3 n)$, the constant depending on $c$, such that for every read-once branching program $B$ of width at most $n^{c}$ that reads its $n$ input bits once each in an order $x_{\pi(1)}, \dots, x_{\pi(n)}$ for an arbitrary permutation $\pi$ unknown to $G$, $|\Pr[B(G(U_\ell)) = 1] - \Pr[B(U_n) = 1]| \le n^{-c}$. For read-once branching programs of constant width $w$ in any order, with error $n^{-c}$, the seed length is $\tilde{O}(\log^2 n)$, by a separate argument bounding Fourier mass.

## Expansion

Following the bounded-independence-plus-noise paradigm of Haramaty, Lee and Viola, the generator outputs the XOR of a $k$-wise independent string with a sparse random restriction-like noise vector, and iterates this $O(\log n)$ times to fix all coordinates. Forbes and Kelley prove an improved bound on how well such distributions fool a read-once branching program in any order, by analysing the Fourier weight of the program's restrictions level by level and showing that the noise damps high-level Fourier coefficients while bounded independence handles low levels.

Key unstated prerequisites needed before this node is ready for formalization:

- Read-once branching programs and their Fourier weight on low levels.
- Bounded-independence-plus-noise distributions and iterated pseudorandom restrictions.

## Depends on

- [Nisan's generator for read-once branching programs](nisan-generator.md)

## Proof depends on

- [Nisan's generator for read-once branching programs](nisan-generator.md)

## Sources

- M. A. Forbes and Z. Kelley, "Pseudorandom generators for read-once branching programs, in any order", 59th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2018), 946–955, [doi:10.1109/FOCS.2018.00093](https://doi.org/10.1109/FOCS.2018.00093) (main theorem, stated in the abstract and Section 1).
