# Mean potential and middle-band probability

Let $0\lt \theta\le1$ and label every node of a
binary tree by $x\in[0,1]$. Its children have labels $x\pm\delta$ in either order, where
$\delta\ge\theta\min\{x,1-x\}$ can depend on the node. Each branch is selected with
probability $1/2$. Write $c=1-\theta^2/16$ and $\phi(x)=\sqrt{\min\{x,1-x\}}$. At any depth
$j$ the mean of $\phi$ is at most $c^j$. For every $a>0$ the fraction of labels in $[a,1-a]$
is at most $c^j/\sqrt a$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.5.3, proof of Lemma 16.5.14, pp. 336–337, iterates the potential bound and applies Markov’s inequality at the chosen exponential threshold. Here the middle-band estimate is stated for every positive cutoff $a$ at each depth of a fair tree satisfying the relative split condition.
