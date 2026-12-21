# Zero-error randomized catalytic logspace (CZPL)

A decision problem $L$ on bitstrings belongs to $\mathsf{CZPL}$ if there are a nonnegative integer $d$, a step bound $t : \mathbb{N}\to\mathbb{N}$ and a deterministic binary multi-tape Turing machine with finitely many states and a fixed number of work tapes, possibly zero, satisfying the conditions below. The bound $t$ need not be polynomial.

On input $x$ of length $n$, use the [catalytic machine](cspace.md) start configuration and tape restrictions with at most $d\lfloor\log_2(n+1)\rfloor+d$ work cells and $n^d$ catalytic bits, taking $0^0=1$. An additional tape starts with a string $\rho$ of $t(n)$ random bits, blank elsewhere, with its head at cell $0$. This tape never changes and its head may stay put or move right, but never left. It does not count towards work space.

For every $x$ and every initial catalytic string $\tau\in\{0,1\}^{n^d}$:

- For **every** $\rho\in\{0,1\}^{t(n)}$, the machine halts within $t(n)$ steps with $\tau$ restored. Its output is either the correct bit $L(x)$ or the empty string, denoted by $\bot$.
- At most half of the $2^{t(n)}$ strings $\rho$ give output $\bot$. Equivalently, for uniform $\rho$, the probability of $\bot$ is at most $1/2$ for this particular pair $(x,\tau)$.
