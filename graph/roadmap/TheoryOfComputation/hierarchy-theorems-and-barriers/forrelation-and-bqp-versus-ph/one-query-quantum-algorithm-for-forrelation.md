# A one-query quantum algorithm estimating forrelation

There is a nonnegative integer $C$ such that, for every $n \ge 0$, there are two quantum algorithms whose non-oracle operations are independent of the Boolean oracles $f$ and $g$. Each algorithm uses an $n$-qubit input register, a selector qubit and an answer qubit, starts with all qubits zero, and accepts exactly when the measured selector is zero.

Inputs to $f$ and $g$ are represented by their sets of one coordinates. Boolean outputs represent signs, with true meaning $+1$ and false meaning $-1$. A bit-oracle query XORs the complement of the function's Boolean output into the answer qubit, leaving the input and selector unchanged. One algorithm makes a single query to the combined bit oracle, which uses $f$ when the selector is zero and $g$ when it is one. The other makes one bit-oracle query to $f$ followed by one to $g$, with non-oracle gates before, between and after the queries.

Each algorithm uses at most $C(n+1)$ additional gates. Each additional gate is an exact complex unitary on at most two qubits, tensored with the identity on the other qubits, with unrestricted connectivity. For every pair of Boolean oracles $f,g$, both algorithms have Born-rule acceptance probability exactly $\frac{1+\Phi(f,g)}{2}$, where $\Phi(f,g)$ is the [forrelation](forrelation-of-two-boolean-functions.md) of $f$ and $g$.

## Sources

- Scott Aaronson, Andris Ambainis, "Forrelation: a problem that optimally separates quantum from classical computing", SIAM Journal on Computing 47(3) (2018), STOC (2015); arXiv:1411.5729.
