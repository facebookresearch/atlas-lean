# Rogozhin's small universal Turing machines

By directly interpreting arbitrary $2$-tag systems on a single tape, Rogozhin constructed strongly universal Turing machines in $(24, 2)$, $(10, 3)$, $(7, 4)$, $(5, 5)$, $(4, 6)$, $(3, 10)$, and $(2, 18)$, later refined within the $2$-tag family to $(22, 2)$, $(19, 2)$, and $(3, 9)$.

**Theorem (Rogozhin; Baiocchi; Kudlek–Rogozhin; Woods–Neary).** Using direct single-tape simulation of Post $2$-tag systems (with explicit halting transitions on a finitely initialized blank-background tape), strongly universal Turing machines exist in the seven state-symbol classes

$$
(24, 2),\quad (10, 3),\quad (7, 4),\quad (5, 5),\quad (4, 6),\quad (3, 10),\quad (2, 18)
$$

(Rogozhin 1996), subsequently refined within the $2$-tag simulation family to $(22, 2)$ (Rogozhin 1998), $(19, 2)$ (Baiocchi 2001), and $(3, 9)$ (Kudlek–Rogozhin 2002). Because these $2$-tag simulators incur quadratic time overhead over the simulated $2$-tag system, composing them directly with Woods and Neary's $O(t^4 (\log t)^2)$ $2$-tag simulation of Turing machines gives polynomial simulation time $O(t^8 (\log t)^4)$, which Neary's refined encoding further improves to $O(t^4 (\log t)^2)$ (Woods–Neary 2009, Section 2).

**Proof sketch.** Each Rogozhin machine lays out the $2$-tag production table $P$ in unary-coded blocks on the left portion of the tape and the current tag queue $w$ on the right portion. Each simulated $2$-tag step locates the first two symbols of $w$ (marking them erased), shuttles back to the left to index into the production block corresponding to the first symbol using unary tally marks, copies that production's unary symbol codes to the right end of $w$, restores the production table markers, and repeats until the halt symbol is encountered.

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Cocke–Minsky 2-tag universality and deletion-number optimality](../tag-and-counter-universality/cocke-minsky-two-tag-simulation.md)

## Proof depends on

- [Cocke–Minsky 2-tag universality and deletion-number optimality](../tag-and-counter-universality/cocke-minsky-two-tag-simulation.md)
- [Woods–Neary polynomial-time simulation of Turing machines by 2-tag systems](../tag-and-counter-universality/woods-neary-polynomial-time-two-tag-simulation.md)

## Sources

- Y. Rogozhin, "Small universal Turing machines", *Theoretical Computer Science* 168(2):215–240, 1996, [doi:10.1016/S0304-3975(96)00077-1](https://doi.org/10.1016/S0304-3975(96)00077-1) (Sections 3–9: explicit transition tables and correctness proofs for $(24, 2)$, $(10, 3)$, $(7, 4)$, $(5, 5)$, $(4, 6)$, $(3, 10)$, and $(2, 18)$).
- Y. Rogozhin, "A universal Turing machine with 22 states and 2 symbols", *Romanian Journal of Information Science and Technology* 1(3):259–265, 1998 (improvement to $(22, 2)$).
- C. Baiocchi, "Three small universal Turing machines", in *MCU 2001*, LNCS 2055, Springer, 2001, pp. 1–10, [doi:10.1007/3-540-45132-3_1](https://doi.org/10.1007/3-540-45132-3_1) (improvement to $(19, 2)$).
- M. Kudlek and Y. Rogozhin, "A universal Turing machine with 3 states and 9 symbols", in *DLT 2001*, LNCS 2295, Springer, 2002, pp. 311–318, [doi:10.1007/3-540-46011-X_27](https://doi.org/10.1007/3-540-46011-X_27) (improvement from $(3, 10)$ to $(3, 9)$).
- D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, [doi:10.1016/j.tcs.2008.09.051](https://doi.org/10.1016/j.tcs.2008.09.051) (Section 2: $O(t^8 (\log t)^4)$ composition bound and $O(t^4 (\log t)^2)$ improvement).
