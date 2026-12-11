# Stability of a two-counter computation

Fix a deterministic two-counter machine and its initial configuration. Write $z_1(t)$ and $z_2(t)$ for the two counter values after $t$ updates. The computation is **stable** when both counters stay bounded:

$$
\sup_t z_1(t)<\infty\qquad\text{and}\qquad\sup_t z_2(t)<\infty.
$$

The bounds concern the run from the specified configuration, not runs from all possible configurations. When the machine stops at a designated halting configuration, it makes no further updates.

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)

## Proof depends on

None.

## Sources

- D. Gamarnik and D. Katz, “On deciding stability of multiclass queueing networks under buffer priority scheduling policies,” *Annals of Applied Probability* 19 (2009), 2008–2037, [doi:10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597). [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §§3.1–3.2, the run from an initial configuration, the stopping convention, and the two suprema immediately before Definition 2.
