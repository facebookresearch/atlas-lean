# Finite correction at an integral radius

Let $C$ be a nonempty length-$n$ code over a finite additive commutative group of size $q\ge2$.
Assume $n>0$, $0\le r\le n$ integral, and base-$q$ rate at least $1-H_q(r/n)+\gamma$ for
any real $\gamma$. For some transmitted word, uniform errors in the closed ball of radius $r$ leave a
unique candidate with probability at most $(n+1)q^{-\gamma n}$. Here $H_q$ is entropy in nats
divided by $\log q$. This uses the shell at weight $r$ only to lower-bound the size of the sampled
ball. The condition $\gamma>0$ matches the asymptotic statement; this finite bound does not use it.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.24(1), p. 159; The exercise asks for an asymptotic ambiguity conclusion above rate 1−H_q(ρ). Here uniform closed-ball errors at integer radius r give the finite uniqueness bound (n+1)q^(−γn), with entropy in base q; γ>0 is relevant to decay, and a shell is used only to bound ball size.
