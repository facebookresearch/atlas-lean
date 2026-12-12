# Agreement of rational and real word-RAM time bounds

For any size-indexed problem on the restricted integer word RAM and any **nonnegative rational** exponent $r$, the rational time bound of exponent $r$ holds if and only if the real power-log time bound holds with exponent $a=r$ and logarithm exponent $e=0$. Both sides require correct verdicts and outputs at every natural size, for every input-magnitude exponent and every admissible width. This compares two descriptions of time on the **same** machine.

## Depends on

- [Rational time bound for a one-size word-RAM problem](rational-time-for-a-word-ram-problem.md)
- [Power and logarithm time bounds for a one-size word-RAM problem](power-log-time-for-a-word-ram-problem.md)

## Proof depends on

- [Extending an integer-power bound to sizes zero and one](power-bound-including-sizes-zero-and-one.md)
- [Rounding a real budget to a natural step bound](rounding-a-real-step-budget.md)
- [A larger step budget preserves a halted run](halting-is-stable-under-a-larger-budget.md)

## Proof sketch

In the forward direction the proof keeps the program and slope and enlarges the time constant to cover sizes zero and one. In the reverse direction it rounds the real budget up to a natural number. That rounded budget has the required integer-power bound, and increasing the step budget preserves the verdict and final memory.

## Sources

- anthropics/formal-math, [`Agreement_solvedInTime (statement)`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3772-L3776).
- anthropics/formal-math, [`agreement_solvedInTime (proof)`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Statements/Agreement.lean#L254-L261).
- anthropics/formal-math, [`SolvedInTime.endStatement`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Statements/Exponents.lean#L67-L79).
- anthropics/formal-math, [`comparison target`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/comparator-paperstatements.json#L108-L112).
- [Verification of this project tree](https://github.com/anthropics/formal-math/actions/runs/37411656515/job/112101231128).
