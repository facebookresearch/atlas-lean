# Weighted uncovered set

Let $V$ be a finite set of $n$ voters, $C$ a set of candidates and
$\sigma$ a ranking profile, giving each voter $v$ a strict total ranking $\succ_v$ of $C$, and
write $|ab|$ for the number of voters $v$ with $a \succ_v b$. For a real number $\lambda$, the
$\lambda$-weighted uncovered set is the set of candidates $a$ such that for every candidate
$b \ne a$, either $|ab| \ge (1 - \lambda) n$, or there is a candidate $c \notin \{a, b\}$ with
$|ac| \ge (1 - \lambda) n$ and $|cb| \ge \lambda n$.

## Sources

- introduced here, for the $\lambda$-weighted uncovered set of K. Munagala and K. Wang, *Improved metric distortion for deterministic social choice rules*, EC 2019, arXiv:1905.01401v1 (the version read): Definition 3.1 (p. 5), which is stated there for $\lambda \in [1/2, 1]$, finitely many candidates and $n$ voters; for $\lambda < 1/2$ its Definition 3.9 (p. 9) defines the set differently, with first condition $|ab| \ge \lambda n$.
