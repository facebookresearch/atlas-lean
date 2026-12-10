# State-symbol complexity and strong, semi-weak, and weak universality

The state-symbol class $\mathrm{TM}(m, n)$ consists of deterministic single-tape Turing machines with $m \ge 1$ control states and $n \ge 1$ tape symbols; universality is stratified by initial tape background conventions into strong, semi-weak, and weak universality.

Fix positive integers $m \ge 1$ and $n \ge 1$. A machine in the *state-symbol class* $\mathrm{TM}(m, n)$ is a deterministic single-tape, single-head Turing machine $U = (Q, \Sigma, b, \delta, q_0)$ with $|Q| = m$ internal states, $|\Sigma| = n$ tape symbols (including a distinguished blank symbol $b \in \Sigma$), and partial transition function $\delta : Q \times \Sigma \rightharpoonup Q \times \Sigma \times \{L, R\}$ (where undefined entries, or a distinguished halt transition, cause halting).

**Definition (Shannon; Rogozhin; Woods–Neary).**

1. *Strong (standard) universality:* $U \in \mathrm{TM}(m, n)$ is *strongly universal* if there exist a single fixed computable encoding function $e$ (mapping pairs $(M, x)$ of a Turing machine description and input to finite words $e(M, x) \in \Sigma^*$) and a single fixed computable decoding function $d$ such that for every Turing machine $M$ and input $x$, when $U$ is started on the finitely initialized blank-background tape $b^\omega e(M, x) b^\omega$, $U$ halts (via an explicit halting transition) if and only if $M$ halts on $x$, and upon halting the decoded tape content equals the output of $M(x)$.
2. *Semi-weak universality:* $U \in \mathrm{TM}(m, n)$ is *semi-weakly universal* if there exist fixed computable encoding/decoding maps $(e, d)$ and a single fixed nonempty word $u \in \Sigma^+$ independent of $(M, x)$ such that $U$ simulates arbitrary $(M, x)$ on initial tape $u^\omega e(M, x) b^\omega$ (or symmetrically $b^\omega e(M, x) v^\omega$), with one infinite side periodic and the other side blank (signaling termination either by an explicit halting transition or by a fixed computable halting convention).
3. *Weak universality:* $U \in \mathrm{TM}(m, n)$ is *weakly universal* if there exist fixed computable encoding/decoding maps $(e, d)$ and fixed nonempty words $u, v \in \Sigma^+$ independent of $(M, x)$ such that $U$ simulates arbitrary $(M, x)$ on initial tape $u^\omega e(M, x) v^\omega$, where both infinite ends of the tape are periodic (as in Rule 110 simulators, where the smallest weak machines have no explicit halting transition and instead signal halting via a fixed computable tape pattern or cyclic-tag termination signal).

## Depends on

- [Universality of codes](../codes-for-single-tape-turing-machines/exists-code.md)
- [Correctness and running time of the clocked universal machine](../clocked-universal-turing-machine/univ-run.md)

## Proof depends on

- [Universality of codes](../codes-for-single-tape-turing-machines/exists-code.md)

## Sources

- C. E. Shannon, "A universal Turing machine with two internal states", in *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 157–165, [doi:10.1515/9781400882618-007](https://doi.org/10.1515/9781400882618-007) (Section 1: state-symbol complexity of Turing machines).
- Y. Rogozhin, "Small universal Turing machines", *Theoretical Computer Science* 168(2):215–240, 1996, [doi:10.1016/S0304-3975(96)00077-1](https://doi.org/10.1016/S0304-3975(96)00077-1) (Section 1: $\mathrm{TM}(m, n)$ definition and strong universality).
- D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, [doi:10.1016/j.tcs.2008.09.051](https://doi.org/10.1016/j.tcs.2008.09.051) (Sections 1 and 3.1: strong, semi-weak, and weak universality).
