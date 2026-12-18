# Binary simulation of a single-tape machine by a counter machine

For a single-tape machine
`M` over bits, a counter step function `step`, a halting predicate `halted` and a map `pc` from
states and scanned bits to program counters, `binarySimulation M step halted pc` holds when:
1. `pc` is injective on pairs `(q, b)`;
2. a counter state at the boundary for `(q, b)` (`atBoundary`) is halted exactly when `M q b` has
   no action;
3. whenever `M` steps from `c` to `c'` and `s` represents `c` (`represents`), some positive number
   `t` of counter steps takes `s` to a state representing `c'`, and none of `step^[i] s` for
   `i < t` is halted;
4. whenever `s` represents `c`, the run of `M` from `c` halts exactly when some iterate of `step`
   from `s` is halted;
5. `M` halts on an input `l` exactly when some counter state at the boundary for the default
   state, the first bit of `l` (false if `l` is empty), left value 0 and right value
   `bitsVal l.tail` has a halted iterate;
6. if `M q b` writes `b'` and goes to `q₁`, and `M q₁ b'` moves in direction `d` and goes to `q'`,
   then from every state at the boundary for `(q, b)` with values `L` and `R`, some positive
   number of steps reaches the boundary for `q'` with, for a left move, the scanned bit
   `L % 2 = 1`, the values `L / 2` and `2 R + b'`, and, for a right move, the scanned bit
   `R % 2 = 1`, the values `2 L + b'` and `R / 2`, where `b'` counts as 1 when true and 0
   otherwise.
