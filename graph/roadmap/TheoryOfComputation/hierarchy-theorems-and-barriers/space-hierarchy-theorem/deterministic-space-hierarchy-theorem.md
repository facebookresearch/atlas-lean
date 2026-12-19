# Deterministic space hierarchy theorem

Let $f,g:\mathbb N\to\mathbb N$. Suppose that $g$ is space-constructible, that
$g(n)\ge \lceil\log_2 n\rceil$ for all sufficiently large $n\ge 2$, and that
$f(n)=o(g(n))$: for every $\varepsilon>0$, eventually $f(n)\le\varepsilon g(n)$.
Then

$$
\mathsf{DSPACE}(f)\subsetneq\mathsf{DSPACE}(g).
$$

Space-constructibility here means that on unary input $1^n$ a single deterministic
machine halts with the binary encoding of $g(n)$, using at most $a g(n)+b$ work
cells for fixed constants $a,b$. The lower bound $f$ need not be constructible.
For a bound $s$, a language of binary strings belongs to $\mathsf{DSPACE}(s)$
if a finite-state deterministic machine halts on every input with its one-bit
membership answer and visits at most $c s(n)+d$ work cells on inputs of length
$n$, for fixed natural numbers $c,d$. The input tape is read-only with end
markers, the output is write-only, and distinct cells visited are summed over
finitely many two-way binary work tapes. Input and output do not count as space.

**Proof idea.** Since $f(n)\le g(n)$ eventually, an additive constant covers
the finitely many exceptions and gives the inclusion. For strictness, compute
$g(n)$ and simulate a fixed universal interpreter $U$ on the input word itself.
Stop if the interpreter uses more than $g(n)$ work cells. For this fixed $U$,
a halting run within that budget takes at most $(n+2)A2^{B g(n)}$ steps for
constants $A,B$ independent of the encoded machine. Counting up to this limit
costs $O(\log(n+2)+g(n))=O(g(n))$ space, so even a looping simulation ends.
Flip a valid one-bit answer; reject on a cutoff or a malformed answer.

If this language belonged to $\mathsf{DSPACE}(f)$, choose a code for a machine
$M$ deciding it in $O(f(n)+1)$ space. On arbitrarily long padded descriptions
of $M$, the interpreter $U$ simulates $M$ on that **same** word. Its workspace
is at most a constant depending on $M$ times $f(n)+1$, hence less than $g(n)$
for all sufficiently large lengths. Neither cutoff applies there, so the decider
gives the opposite of $M$'s answer on the same input.

## Depends on

- [Space-constructibility in the function-computation sense](../../randomized-and-quantum-complexity/interactive-proofs/quantum-interactive-proofs-in-polynomial-space/is-space-constructible.md)
- [Deterministic space classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dspace.md)

## Proof depends on

- [Monotonicity of deterministic space classes under affine bounds](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dspace-mono.md)
- [DSPACE over codes](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/mem-dspace-iff-exists-code.md)
- [Universal simulation on padded descriptions in linear workspace](space-efficient-universal-simulation.md)
- [Uniform constants for the exponential time-from-space bound](../../complexity-classes/containments-between-time-and-space-classes/exists-exponential-time-bound.md)

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013, Definition 9.1, Theorem 9.3 and Corollary 9.4 (only the upper bound need be constructible).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, §4.1, Definition 4.1 (space accounting) and Theorem 4.8 (the two-constructible-bounds form).
- R. E. Stearns, J. Hartmanis and P. M. Lewis II, “Hierarchies of memory limited computations,” *6th Annual Symposium on Switching Circuit Theory and Logical Design*, 1965, pp. 179–190, <https://doi.org/10.1109/FOCS.1965.11> (original hierarchy theorem).
