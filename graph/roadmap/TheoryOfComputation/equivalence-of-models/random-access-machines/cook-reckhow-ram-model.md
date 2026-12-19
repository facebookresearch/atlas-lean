# Cook–Reckhow RAM programs, instruction costs, and recognition

Cook and Reckhow's RAM has a fixed finite program and registers numbered by the nonnegative integers. Write $X_i$ for the integer in register $i$. Execution starts at the first instruction with every register zero. Control passes to the next line unless a branch transfers it elsewhere. A transfer to a line without an instruction or an attempt to use a negative indirect address halts the machine.

The instructions and their charges are as follows. Here $i,j,k$ are register numbers, $C$ is an integer constant, $m$ is a program line, and $u$ is the next input integer. There is no multiplication instruction.

| Instruction | Time |
| --- | --- |
| $X_i\gets C$ | $1$ |
| $X_i\gets X_j+X_k$ | $l(X_j)+l(X_k)$ |
| $X_i\gets X_j-X_k$ | $l(X_j)+l(X_k)$ |
| $X_i\gets X_{X_j}$ | $l(X_{X_j})+l(X_j)$ |
| $X_{X_i}\gets X_j$ | $l(X_i)+l(X_j)$ |
| Transfer to $m$ if $X_j>0$ | $l(X_j)$ |
| Read $u$ into $X_i$ | $l(u)$ |
| Print $X_i$ | $l(X_i)$ |

The logarithmic cost function is $l(x)=\lceil\log_2 |x|\rceil$ for $|x|\ge 2$, and $l(x)=1$ for $|x|<2$. A constant cost function instead has $l(x)$ identically constant; the choice $l(x)=1$ is one example. When $l$ is not specified, it is positive, nondecreasing on the positive integers, symmetric under $x\mapsto -x$, and subadditive: $l(x+y)\le l(x)+l(y)$.

For a finite alphabet $\Sigma=\{\sigma_1,\ldots,\sigma_p\}$, the input word $\sigma_{i_1}\cdots\sigma_{i_n}$ is presented as $i_1,\ldots,i_n,0$. Reading the entire input takes $n+1$ reads, including the terminator. A program recognizes $A\subseteq\Sigma^*$ within time $T(n)$ if on every word $w$ it prints $1$ and halts for $w\in A$, or prints $2$ and halts for $w\notin A$, with the sum of its instruction charges at most $T(|w|)$.

An expansion separates the program and its execution rules, the instruction charges, and the time-bounded recognition predicate.

## Sources

- S. A. Cook and R. A. Reckhow, [“Time Bounded Random Access Machines”](https://www.cs.toronto.edu/~sacook/homepage/rams.pdf), *Journal of Computer and System Sciences* 7 (1973), 354–375, §1, pp. 355–357, especially Table I on p. 356.
