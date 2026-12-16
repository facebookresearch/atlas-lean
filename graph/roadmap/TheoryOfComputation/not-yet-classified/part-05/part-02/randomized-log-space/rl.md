# One-sided-error randomized logarithmic space

A language lies in $\mathsf{RL}$ if a
finite-control multitape machine with a read-only input tape and two equiprobable transitions
per running configuration halts in polynomial time on every branch and uses $O(\log(n+2))$
work space. Space counts distinct work-tape cells nonblank at some point on that branch. Every
branch on a nonmember rejects; at least two thirds of branches on a member accept. A branch
is sampled by independent fair coin flips.

## Sources

- L. Trevisan, Berkeley CS278, Lecture 8 (2008-02-21), <https://lucatrevisan.github.io/cs278-08/lecture08.pdf>, §2; S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007, §7.10, Definition 7.21, pp. 129–130, and Definition 4.1 for the space convention.
