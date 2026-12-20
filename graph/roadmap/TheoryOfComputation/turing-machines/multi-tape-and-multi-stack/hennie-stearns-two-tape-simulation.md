# Hennie–Stearns theorem: $O(T \log T)$ two-tape simulation of multi-tape Turing machines

Any deterministic multi-tape Turing machine can be simulated by a deterministic two-tape Turing machine with at most a logarithmic multiplicative time overhead.

**Theorem (Hennie and Stearns, 1966).** Let $M$ be a deterministic $k$-tape Turing machine ($k \ge 1$) over a finite alphabet running in time $T(n) \ge n$ on every input of length $n$. Then there exists a deterministic $2$-tape Turing machine $M'$ (with two read/write work tapes, one initially holding the input) that recognizes the same language (binary acceptance/rejection output) as $M$ in time $O(T(n) \log T(n))$, with a constant depending on $M$.

## Depends on

None: the deterministic $k$-tape Turing machine model (with input on a work tape) and its running time are introduced inline.

## Proof depends on

None.

## Expansion

Add planned model-scoping and definition pages for deterministic $k$-tape Turing machines over arbitrary finite alphabets with input on a work tape and their running time $T(n)$ (distinct from [deterministic time classes on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md), which uses a fixed binary tape model, following [the oblivious simulation page](oblivious-simulation-in-quadratic-time.md)). Construct the Hennie–Stearns segmented tape representation on one main work tape (encoding all $k$ simulated tapes as tracks of exponentially growing blocks $B_0, B_1, \dots$ of size $2^i$ flanking the stationary simulated head, each block empty, half-full, or full) and one auxiliary scratch tape. Prove the amortized rebalancing invariant following Hennie and Stearns (1966, Section 3, rules 4–6 and Lemmas 2–4): each order-$i$ cleanup runs in $O(2^i)$ steps and resets all smaller areas of orders strictly below $i$ ($B_0, \dots, B_{i-1}$) to half-full status (while area $B_i$ itself may end up empty or full), so between consecutive order-$i$ cleanups at least $\Omega(2^i)$ simulated steps must elapse through intervening lower-order cleanups, yielding asymptotic frequency $O(2^{-i})$ per simulated step, $O(\log T)$ amortized work per simulated step, and $O(T \log T)$ total recognition time (Section 6, Theorem 6). (The oblivious two-tape simulation of Pippenger and Fischer, 1979 belongs on its own planned page beside [the oblivious simulation page](oblivious-simulation-in-quadratic-time.md).)

## Sources

- F. C. Hennie and R. E. Stearns, "Two-tape simulation of multitape Turing machines", *Journal of the ACM* 13(4) (1966), 533–546, Section 3 (rules 4–6, Lemmas 1–6) and Section 6 (Theorem 6).
