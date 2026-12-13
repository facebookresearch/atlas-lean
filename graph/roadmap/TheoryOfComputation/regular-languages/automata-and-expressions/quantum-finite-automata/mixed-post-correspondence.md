# The mixed modification of Post's correspondence problem

An instance consists of a finite alphabet $\Sigma$, a binary alphabet $\Delta$, and two word
morphisms $h,g:\Sigma^*\to\Delta^*$. It asks whether there exist a **nonempty** word
$x_1\cdots x_k$ over $\Sigma$ and choices $h_i,g_i\in\{h,g\}$ at each position such that

$$
h_1(x_1)\cdots h_k(x_k)=g_1(x_1)\cdots g_k(x_k)
$$

and $h_j\ne g_j$ for at least one index $j$. The inequality is between the chosen morphisms,
not between the two words they assign to $x_j$.

## Sources

- P. C. Bell and M. Hirvensalo, [“On injectivity of quantum finite automata”](https://doi.org/10.1016/j.jcss.2021.05.002), *J. Comput. System Sci.* 122 (2021), 19–33. [Author version](https://arxiv.org/abs/1907.01471v2), §3.1, Problem 3.
