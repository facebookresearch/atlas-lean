# Hypersphere theories are single-system GPTs

Fix an integer $d \ge 0$. Write vectors in $\mathbb{R}^{d+1}$ as $(t, v)$ with $t \in \mathbb{R}$ and $v \in \mathbb{R}^d$. Let $u = (1, 0, \dots, 0)^\top$ and $0 = (0, 0, \dots, 0)^\top$ in $\mathbb{R}^{d+1}$, and let $\|\cdot\|$ be the Euclidean norm on $\mathbb{R}^d$. For $a \in \mathbb{R}$ and $\epsilon > 0$, write $\Sigma_{a,\epsilon} = \{(a, v) : v \in \mathbb{R}^d,\ \|v\| \le \epsilon\}$.

Let $\epsilon, \epsilon' > 0$ with $\epsilon \epsilon' \le 1$. Set $\mathcal{S}_\epsilon = \Sigma_{1,\epsilon}$ and $\mathcal{E}_{\epsilon'} = \operatorname{conv}(\Sigma_{1/2,\epsilon'} \cup \{0, u\})$, where $\operatorname{conv}$ is the convex hull. Then $(\mathcal{S}_\epsilon, \mathcal{E}_{\epsilon'})$ is a [single-system GPT](generalized-probabilistic-theories.md). For $d = 0$, $\mathbb{R}^d$ is trivial and $\Sigma_{a,\epsilon} = \{(a)\}$.

## Depends on

- [Generalized probabilistic theories and consistency of transformations](generalized-probabilistic-theories.md)

## Proof depends on

None.

## Sources

- Serge Massar, "Undecidability of consistency of generalized probabilistic theories", *Physical Review A* 114(4):042201, 2026, doi:[10.1103/42zl-6wmw](https://doi.org/10.1103/42zl-6wmw). Numbering of the version read, arXiv:2603.07002v4: Lemma 1.
