# Stability of a two-counter computation

Fix a deterministic two-counter machine with control states $S$, an initial configuration $c_0\in S\times\mathbb N^2$, and a designated halting configuration $h=(s^*,z_1^*,z_2^*)\in S\times\mathbb N^2$. The run stops when an update reaches $h$: the control state and **both** counter values must match. If $c_0=h$, reaching $h$ means returning to it after at least one update.

Write $z_i(t)$ for counter $i$ after $t$ updates, including its initial value at $t=0$. If the machine halts after $T$ updates, let $I=\{0,\ldots,T\}$, including the halting configuration; no further updates are made. If it never halts, let $I=\mathbb N$. The run is **stable** when

$$
\sup_{t\in I} z_1(t)<\infty\qquad\text{and}\qquad\sup_{t\in I} z_2(t)<\infty.
$$

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)

## Proof depends on

None.

## Sources

- D. Gamarnik and D. Katz, “On deciding stability of multiclass queueing networks under buffer priority scheduling policies,” *Annals of Applied Probability* 19 (2009), 2008–2037, [doi:10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597). [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §§3.1–3.2, the run from an initial configuration, the stopping convention, and the two suprema immediately before Definition 2.
- D. Gamarnik, [*Mathematics of Operations Research* 32 (2007), 257–265](https://doi.org/10.1287/moor.1060.0247), read in [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §4, Theorem 1, and §5, p. 8: when the initial and halting configurations coincide, the halting event is a return.
