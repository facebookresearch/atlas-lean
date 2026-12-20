# Chandra–Kozen–Stockmeyer alternation theorem ($\mathsf{APTIME} = \mathsf{PSPACE}$ and $\mathsf{ALOGSPACE} = \mathsf{P}$)

Alternating Turing machines trade deterministic space for alternating time, shifting the standard time–space hierarchy by one exponential level.

**Theorem (Chandra, Kozen, and Stockmeyer, 1981).** Let $S(n) \ge \log n$ and $T(n) \ge n$ be space- and time-constructible functions, respectively, on multi-tape alternating Turing machines (where each non-halting state is labeled existential or universal and acceptance is defined inductively on the computation tree). Then:

$$
\mathsf{ASPACE}(S(n)) = \bigcup_{c > 0} \mathsf{DTIME}(c^{S(n)}), \qquad \mathsf{ATIME}(T(n)) \subseteq \mathsf{DSPACE}(T(n)) \subseteq \mathsf{ATIME}(T(n)^2).
$$

In particular, specializing to logarithmic space, polynomial time, and polynomial space yields:

$$
\mathsf{ALOGSPACE} = \mathsf{P}, \qquad \mathsf{APTIME} = \mathsf{PSPACE}, \qquad \mathsf{APSPACE} = \mathsf{EXP}.
$$

Here $\mathsf{ALOGSPACE} = \mathsf{ASPACE}(O(\log n))$, $\mathsf{APTIME} = \bigcup_{k \ge 1} \mathsf{ATIME}(n^k)$, and $\mathsf{APSPACE} = \bigcup_{k \ge 1} \mathsf{ASPACE}(n^k)$.

## Depends on

- [Polynomial time on multi-tape machines](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)
- [Polynomial space on multi-tape machines](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/pspace.md)
- [Deterministic time classes on multi-tape machines](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Deterministic space classes on multi-tape machines](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)
- [The class EXP](../time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Relates In Steps split](savitch-s-midpoint-recursion-for-bounded-reachab/relates-in-steps-split.md)

## Expansion

Add planned prerequisite pages for multi-tape alternating Turing machines, alternating time/space complexity classes $\mathsf{ATIME}(T)$ and $\mathsf{ASPACE}(S)$, and least-fixed-point evaluation on the $2^{O(S)}$-vertex alternating configuration graph. Prove the four inclusions: (1) $\mathsf{ATIME}(T) \subseteq \mathsf{DSPACE}(T)$ by depth-first evaluation of the alternating computation tree; (2) $\mathsf{DSPACE}(T) \subseteq \mathsf{ATIME}(T^2)$ for $T(n) \ge n$ (the ordinary multi-tape range of Theorem 3.1; sublinear bounds require indexed input as on p. 124) by midpoint guessing and universal branch verification on the configuration graph ([Savitch midpoint splitting](savitch-s-midpoint-recursion-for-bounded-reachab/relates-in-steps-split.md)); (3) $\mathsf{ASPACE}(S) \subseteq \mathsf{DTIME}(2^{O(S)})$ by fixed-point evaluation on the $2^{O(S)}$-vertex configuration graph; and (4) $\mathsf{DTIME}(2^{O(S)}) \subseteq \mathsf{ASPACE}(S)$ by recursively verifying individual tableau cells from their predecessors using existential guesses and universal checks.

## Sources

- A. K. Chandra, D. C. Kozen, and L. J. Stockmeyer, "Alternation", *Journal of the ACM* 28(1) (1981), 114–133, Section 3 (Theorems 3.1–3.4 and Corollaries 3.5–3.6).
