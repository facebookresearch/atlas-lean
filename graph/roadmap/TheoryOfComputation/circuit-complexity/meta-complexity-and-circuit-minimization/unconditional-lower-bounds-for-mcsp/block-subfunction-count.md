# Number of subfunctions on a block

Let $f:\{0,1\}^n\to\{0,1\}$ and let $V$ be a subset of the $n$ input positions. A restriction $\rho\in\{0,1,*\}^n$ with $\rho^{-1}(*)=V$ fixes exactly the positions outside $V$. The subfunction $f|_\rho$ takes an assignment on $V$, fills the remaining positions with their values in $\rho$, and applies $f$.

The **subfunction count** on $V$ is

$$
c_V(f)=\bigl|\{f|_\rho:\rho^{-1}(*)=V\}\bigr|.
$$

Two restrictions count only once if they give the same output on every assignment on $V$. For a partition $V_1,\ldots,V_m$, write $c_i(f)=c_{V_i}(f)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, immediately before Theorem 25, pp. 23:14–15.
