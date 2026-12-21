# Biased depth-first lottery on legal orders

On a finite nonempty binary tree with positive real edge lengths, inspect a stem before its
subtree. At every fork draw the two subtree orders independently and select which whole arm
to finish first. With arm lengths $a,b$ and EBD mean distances $D_L,D_R$ measured from the
fork, choose left first with probability $(a+b+D_L-D_R)/(2(a+b))$. Every outcome is a legal
expanding order on all edges.

## Sources

- Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1), 18 August 2016, §4, Definition 8, p. 8.
