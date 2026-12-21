# Catalytic logspace (CL)

For a nonnegative integer $d$ and input length $n$, put $s_d(n)=d\lfloor\log_2(n+1)\rfloor+d$ and $c_d(n)=n^d$, with $0^0=1$. Catalytic logspace is the union of [deterministic catalytic space classes](cspace.md)

$$
\mathsf{CL}=\bigcup_{d\in\mathbb{N}}\mathsf{CSPACE}[s_d,c_d].
$$

Thus a single machine and a single $d$ must work on every binary input and every initial string of $n^d$ catalytic bits. The machine must halt with the correct answer bit and restore that string, without a prescribed time bound.
