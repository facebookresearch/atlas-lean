# Local (TIME(t(n))) reductions

A reduction is *local* if any single bit of its output can be computed in time much smaller than the length of the input, by an algorithm with random access to the input.

**Machine model.** The reductions below are computed by machines with random access to the input via addressing, such as the [random access machine](../../../pseudorandomness-and-one-way-functions/worst-case-characterizations-of-one-way-functions/random-access-machine.md), whose address is a readable and writable binary integer; running time is the number of steps of the machine.

**Definition (deterministic).** Let $t : \mathbb{N} \to \mathbb{N}$ and let $L, L'$ be languages over a finite alphabet. An algorithm $R$ is a $\mathrm{TIME}(t(n))$ *reduction* from $L$ to $L'$ if there is a constant $c \ge 1$ such that for every input $x$:

1. for all binary strings $i \in \{0,1\}^{\lceil 2c\log_2|x|\rceil}$, read as binary integers, $R(x,i)$ has random access to $x$ and runs in time $O(t(|x|))$;
2. there is a number $\ell_x \le |x|^c + c$ such that $R(x,i) \in \{0,1\}$ for all $i \le \ell_x$, and $R(x,i) = \star$ for all $i > \ell_x$, where $\star$ is an "out of bounds" character marking the end of the output;
3. $x \in L$ if and only if $R(x,1)\,R(x,2)\cdots R(x,\ell_x) \in L'$.

**Definition (randomized).** An algorithm $R$ is a $\mathrm{TIME}(t(n))$ *randomized reduction* from $L$ to $L'$ if there are constants $c \ge 1$ and $p < 1/2$ such that for every input $x$:

1. for all $i \in \{0,1\}^{\lceil 2c\log_2|x|\rceil}$ and all random strings $r$, $R(x,r,i)$ has random access to $x$ and runs in time $O(t(|x|))$;
2. the number of random bits $|r|$ used is at most $O(t(|x|))$;
3. there is a number $\ell_x \le |x|^c + c$, depending on $x$ alone, such that for every $r$, $R(x,r,i) \in \{0,1\}$ for all $i \le \ell_x$ and $R(x,r,i) = \star$ for all $i > \ell_x$;
4. if $x \in L$ then $\Pr_r[R(x,r,1)\cdots R(x,r,\ell_x) \in L'] \ge 1 - p$, and if $x \notin L$ then $\Pr_r[R(x,r,1)\cdots R(x,r,\ell_x) \in L'] \le p$.

The source states random access to $x$ only; it says nothing further about access to $r$. It also does not say how the index length $\lceil 2c\log_2|x|\rceil$ is read for inputs $x$ of length $0$ or $1$.

## Depends on

- [Random Access Machine](../../../pseudorandomness-and-one-way-functions/worst-case-characterizations-of-one-way-functions/random-access-machine.md)

## Sources

- Cody D. Murray and R. Ryan Williams, "On the (Non) NP-Hardness of Computing Circuit Complexity", *Theory of Computing* 13, article 4 (2017), pp. 1–22, https://doi.org/10.4086/toc.2017.v013a004, Definition 1.1 (deterministic), Definition 1.4 (randomized) and the paragraph on the machine model in Section 2.
