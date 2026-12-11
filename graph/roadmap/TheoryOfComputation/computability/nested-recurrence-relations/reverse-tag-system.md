# Reverse tag systems

A reverse tag system consists of a finite alphabet $\Sigma$, a production function $\delta:\Sigma^2\to\Sigma$, a deletion number $d(s)\in\mathbb N$ for each symbol $s$, and an initial word $W_0\in\Sigma^*$. On a nonempty word $w_1\cdots w_k$, the first and last symbols select $y=\delta(w_1,w_k)$. If $d(y)>k$, the system halts. Otherwise it drops the first $d(y)$ symbols of the old word and appends $y$:

$$
w_1\cdots w_k\;\vdash\;w_{d(y)+1}\cdots w_k\,y.
$$

The suffix before $y$ is empty when $d(y)=k$.

## Depends on

This node has no prerequisites.

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §3, definition and displayed transition before Example 2.
