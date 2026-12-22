# Log-length descriptions at the exercise thresholds

Let the supplied table map `d` bits
to `m>0` bits. Enumerate every program of length at most $L=\lfloor\log_2 m\rfloor$ with a
supplied total evaluator on words and uniform private coins. A yes table has absolute gap at most
`1/m` for all these programs; a no table has a witness with gap strictly greater than `2/m`.
With $N=8m^2(L+4)$ uniform shared rows and cutoff $3/(2m)$, at least two thirds of batches
yield the promised verdict. Each batch needs `N` prepared table entries and at most `4mN`
recorded evaluator calls. This is not a bound on the cost of an arbitrary supplied evaluator.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.10(1), pp. 274–275, asks for promise-BPP membership for time-`m` tests at these thresholds. The concrete sample and invocation budgets are proved here.
