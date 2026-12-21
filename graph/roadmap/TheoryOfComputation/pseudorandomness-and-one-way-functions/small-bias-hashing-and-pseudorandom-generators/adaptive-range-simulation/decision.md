# Fair-bit budget for a decision margin

Suppose every request has size at most
$2^b$. Use $b+s$ bits per attempted request and reject on timeout. The simulated acceptance
probability lies between the ideal one minus $d/2^s$ and the ideal one. Thus an ideal yes-side
margin of at least $d/2^s$ above a threshold is enough, and any upper bound on the no side
survives unchanged. If ideal acceptance is zero, *every* binary tape rejects. At most $d(b+s)$
bits are read, so taking $2^s\ge d/e$ budgets additive loss at most $e>0$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.2, p. 41, asks about BPP and RP. The margin, finite bit budget and zero-false-acceptance statements here do not model machine running time.
