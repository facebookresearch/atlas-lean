# Summation over countably infinite value ranges

This node concerns the interpretation of $\sum_v t$ when the value range of the endogenous variable $V$ associated with $v$ is an infinite subset of the positive integers. For a model $M$ and assignment $\iota$, the summands are the values of $t$ at $\iota[v\mapsto n]$ for $n\in\operatorname{Val}(V)$. The language permits signed terms and permits a value variable itself to be a numerical coefficient.

Definition 8 uses $\mathbb R\cup\{+\infty,-\infty,\bot\}$. It specifies $\bot$ for a sum containing a $\bot$ summand, the usual sum for a convergent series of real values, and the respective signed infinity if partial sums tend to $+\infty$ or $-\infty$. The arithmetic conventions include $0\cdot(\pm\infty)=(\pm\infty)\cdot0=0$ and $(+\infty)+(-\infty)=(-\infty)+(+\infty)=0$; an operand $\bot$ propagates. A comparison requires two non-$\bot$ denotations.

An expansion needs a source-backed interpretation covering every sum admitted by the unrestricted term grammar, so that assignment-level truth is specified on all of $\mathcal M$.

## Depends on

- [Probability languages with value variables and summation](probability-languages-with-value-variables.md)
- [Closed-world causal models and their range classes](closed-world-models-and-range-classes.md)

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §2.1.2, (6), and §2.2.2, Definition 8 and footnote 4.
