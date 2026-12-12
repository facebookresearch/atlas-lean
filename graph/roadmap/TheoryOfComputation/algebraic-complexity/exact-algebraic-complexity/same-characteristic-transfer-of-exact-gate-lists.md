# Same-characteristic transfer of exact gate lists

Let $p$ be a natural number, let $F$ and $K$ be fields of characteristic $p$ with $K$ algebraically closed, let $X$ be a set of variables, and let $q\in\mathbb Z[X]$ be a polynomial with integer coefficients. Write $q_F$ and $q_K$ for the images of $q$ in $F[X]$ and $K[X]$ under the unique ring maps $\mathbb Z\to F$ and $\mathbb Z\to K$.

**Lemma.** If $q_F$ has an exact [gate-list circuit](gate-lists-for-polynomial-families.md) of size at most $S$, then $q_K$ has an exact gate-list circuit of size at most $S$.

The size is preserved, and $K$ is any algebraically closed field of the same characteristic.

## Depends on

- [Gate-list circuits](gate-lists-for-polynomial-families.md)

## Proof depends on

- [Two fields of the same characteristic have homomorphisms to a common nonzero ring](two-fields-of-the-same-characteristic-have-a-common-nonzero-ring.md)
- [Zariski's lemma, in the form of the Nullstellensatz](zariski-lemma-in-nullstellensatz-form.md)

## Sources

- Anthropic, [Paper: Lemma lem:transfer, as `lem_transfer`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Transfer.lean#L18-L23): "Let a polynomial with integer coefficients have a circuit with S gates over a field of characteristic p. It has one with S gates over KK." Here KK is any algebraically closed field of that characteristic. The Lean statement uses the circuit notion `Computes` of [Statement.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L20-L27); the development proves this lemma for its own definition of `Computes` ([Nc/LowDegree.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/LowDegree.lean#L20-L31)), a list of gates each of which is a variable, a constant, or the sum or product of two earlier ones, with some gate equal to the polynomial, as on the page above.

- Why the statement is settled: the Lean proof of `Solution.mainTheorem` ([Solution.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Solution.lean)), checked by the repository's [comparator.json](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/comparator.json) with [PrintAxioms.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/scripts/PrintAxioms.lean) and the [comparator-check.sh](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/.github/scripts/comparator-check.sh) script, which name only `mainTheorem`, `mainTheoremApprox`, `separation`, `separationClosure` and `permanent_over_real`. The statement is `lem_transfer`, used by `thm_allfields` at [Fields.lean L104 and L108](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L102-L110), and `thm_allfields` is used by `Solution.mainTheorem`. The repository's `paper.pdf` does not settle it: it is an unrefereed preprint whose proof, according to the [README](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md), no human mathematician has checked; the Lean proof is what settles the statement.
