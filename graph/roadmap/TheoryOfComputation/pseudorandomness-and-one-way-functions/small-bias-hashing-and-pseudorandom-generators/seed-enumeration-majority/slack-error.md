# Extra source entropy suppresses the majority error

Let $K>0$ and take $d>0$ seed
labels and finite coin and source alphabets. Suppose the table has extraction error at most
$e$ for every source with atom cap $1/K$, and uniform coins give decision error at most $g$,
where $g+e<1/2$. Fewer than $K$ source values can give a wrong majority. Under any law of
atom cap $b\ge0$, the failure probability is at most $bK$. For $K=2^k$ and a $(k+t)$-source
this is $2^{-t}$. The oracle in the simulator runs once per seed, not once per source atom.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.4, Problem 6.2(1), p. 203; §6.1.3, Proposition 6.15, p. 177; The exercise asks for 2⁻ᵗ at errors 1/3 and 1/7; here g+e<1/2 gives <K wrong rows and error ≤bK at atom cap b.
