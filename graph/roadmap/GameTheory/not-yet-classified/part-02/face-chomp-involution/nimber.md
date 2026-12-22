# The nimber is the mex value of the board's legal followers

For a finite board $S$ in a partially ordered set with decidable comparison, this computes the
normal-play Chomp value, counting at most $|S|$ successive deletions. An empty board has value zero.

## Sources

- Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (nim-values); the finite evaluator and its heap interpretation are proved here.
