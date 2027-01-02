# Words computed by Fractran programs

A Fractran program started at $2$ writes the bit $0$ at each step that reaches a multiple of $3$ and the bit $1$ at each step that reaches a multiple of $5$ but not of $3$; the finite or infinite binary word it writes is the word computed by the program.

Let $F$ be a [Fractran program](../../../computability/generalized-collatz-problem/fractran-programs.md) with one-step function $f_F$, and let $N_0 = 2$, $N_1 = f_F(N_0)$, $N_2 = f_F(N_1)$, … be its run on the starting value $2$, which is finite when $F$ halts on $2$. The *word computed by* $F$ is the finite or infinite word $W_F$ over $\{0, 1\}$ obtained by going through $N_1, N_2, \dots$ in order and writing the letter $0$ for each $N_j$ divisible by $3$, the letter $1$ for each $N_j$ divisible by $5$ but not by $3$, and nothing for the other values. The program $F$ *computes an infinite word* when $W_F$ is infinite.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, "On periodically iterated morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, doi:10.1145/2603088.2603152; read in arXiv:1207.2336v1: Definition 2.5 (pp. 10–11), stated there by a recursion on the run, with the run of Definition 2.1 (p. 10), in the numbering of that version.
