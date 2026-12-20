# Last Fresh Order NRA

The two-register interval automaton for Example 4. A control state `(dl, dh, acc)` records
whether the lower (register `0`) and upper (register `1`) endpoints are defined and whether the
word is empty or the most recent input atom lay inside the interval just before it was read.
Reading an atom inside the interval sets `acc = true` and nondeterministically updates the lower or
upper endpoint; reading an atom outside sets `acc = false` and keeps the registers.
