# Array folds with one universal index define multiplication

**Lemma.** Let $x$, $y$, and $z$ be nonnegative integers. Then $x=y\cdot z$ if and only if there is a finite integer array $a$ such that $M(a,x,y,z,j)$ holds for every integer $j$, where $|a|$ denotes the array length and $M$ is the following quantifier-free array folds logic formula:

$$
\begin{aligned}
M(a,x,y,z,j)\;:\!\iff\;&(y=0\land x=0)\\
&{}\lor\bigl(y>0\land |a|=x\land C(a,0,x,z)\\
&\qquad{}\land (x=0\lor (y\le x\land C(a,y-1,y,1)\land C(a,x-1,x,1)))\\
&\qquad{}\land ((0\le j\land j+y\le x)\Rightarrow C(a,j,j+y,1))\bigr).
\end{aligned}
$$

Here $C(a,s,t,k)$ is the binary interval counting fold from index $s$ to final index $t$ with final count $k$. The array is chosen once, before the universal test. The multiplication sign occurs only in the mathematical claim, not in the formula.

## Depends on

- [Array folds logic](array-folds-logic-formulas.md)
- [Binary interval counting fold](array-fold-binary-interval-count.md)

## Proof depends on

- [Correctness of the binary interval counting fold](array-fold-binary-interval-count-correct.md)

## Proof

Suppose the formula holds for every $j$. If $y=0$, its first branch forces $x=0$. If $y>0$ and $x=0$, the whole-array fold counts no cells and forces $z=0$. Otherwise $0<y\le x$. The whole array is binary with $z$ ones. Every full length-$y$ window has exactly one $1$, and the cell at $y-1$ is $1$, so the first window consists of $y-1$ zeros followed by a $1$. For every $0\le j<x-y$, the windows starting at $j$ and $j+1$ have equal counts. Their common cells cancel, giving $a[j]=a[j+y]$. Thus the ones are precisely at indices $i$ for which $i+1$ is a multiple of $y$. Since the last cell $a[x-1]$ is $1$, $x$ is divisible by $y$. The whole-array count gives $z=x/y$, hence $x=y\cdot z$.

Conversely, suppose $x=y\cdot z$. If $y=0$, take the empty array; the first branch holds regardless of $z$. If $y>0$ and $z=0$, the empty array satisfies the whole-array count and there are no full windows. If both factors are positive, take $z$ consecutive blocks, each consisting of $y-1$ zeros followed by a $1$. The array has the required length and total count. The first block ends at $y-1$ and the last at $x-1$, and every full length-$y$ window contains exactly one block end. This gives every conjunct of the formula.

## Sources

- Przemysław Daca, Thomas A. Henzinger, and Andrey Kupriyanov, *Array Folds Logic*, CAV 2016, [arXiv:1603.06850v3](https://arxiv.org/html/1603.06850v3), §4.1, proof of Theorem 4.2, for the repeated-block encoding of multiplication; §2.1, Table 1, and §2.2 for the fold syntax and semantics. The formula above implements the repeated-block construction using full windows and explicit boundary constraints rather than the printed window test.
