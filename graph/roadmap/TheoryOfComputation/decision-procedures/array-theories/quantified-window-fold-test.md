# Quantified window test in array folds logic

Let $a$ be a finite array of integers, let $x,y,z$ be integers, and let $B(a,z)$ be the [whole-array counting fold equality](binary-counting-fold.md). The formula displayed in the proof of Theorem 2 of Daca, Henzinger and Kupriyanov is

$$
\begin{aligned}
&|a|=x\;\land\; B(a,z)\\
&\quad{}\land\;\forall j\in\mathbb Z\;\bigl(0\le j<|a|\;\Longrightarrow\;
  \operatorname{fold}_a\bigl((j,0),G_{j,y}\bigr)=(*,1)\bigr).
\end{aligned}
$$

In the second fold the initial index is $j$ and the initial counter is zero. With $i$ the current index, $e$ the current element and $c_1$ the counter, the two branches of $G_{j,y}$ are

$$
\begin{aligned}
i\le j+y\;\land\;e=0 &\;\Rightarrow\;\mathsf{skip},\\
i\le j+y\;\land\;e=1 &\;\Rightarrow\;c_1\mathrel{+}=1.
\end{aligned}
$$

The star is the source's notation for an unconstrained component. The counter component must equal $1$. As in every AFL fold, an out-of-bounds index or an enabled break stops the fold and returns the current vector.

## Depends on

- [Array folds logic](array-folds-logic.md)
- [Whole-array counting fold on zeros and ones](binary-counting-fold.md)

## Proof depends on

None.

## Sources

- Przemysław Daca, Thomas A. Henzinger and Andrey Kupriyanov, [“Array Folds Logic”](https://doi.org/10.1007/978-3-319-41540-6_13), CAV 2016, pp. 230–248, §4.1, display in the proof of Theorem 2; §2.1 (star notation) and §2.2, Table 2, rule 3 (stopping a fold). [Author version, p. 14](https://arxiv.org/pdf/1603.06850v3#page=14).
