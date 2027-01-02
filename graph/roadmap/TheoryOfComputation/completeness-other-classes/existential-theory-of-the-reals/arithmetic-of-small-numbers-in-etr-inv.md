# Arithmetic of small numbers in ETR-INV

Let $\Phi$ be an instance of [ETR-INV](the-problem-etr-inv.md), and let $x,x'$ be variables of $\Phi$, which may be the same. In a solution of $\Phi$ write $x=\frac34+t$ and $x'=\frac34+t'$. Let $q$ be a rational number, and let $h$ be one of the expressions in the table.

| | $h$ | condition |
|---|---|---|
| 1 | $q$, for a $q$ with $\lvert q\rvert\le\frac18$ | none |
| 2 | $t+t'$ | $\lvert t\rvert,\lvert t'\rvert,\lvert t+t'\rvert\le\frac18$ |
| 3 | $q\,t$ | $\lvert t\rvert,\lvert qt\rvert\le\frac18$ |
| 4 | $t\,t'$ | $\lvert t\rvert,\lvert t'\rvert\le\frac1{64}$ |

There is an instance $\Phi'$ of ETR-INV that contains the variables and the equations of $\Phi$, further variables, one of them called $z$, and further equations; so $z$ is always a new variable, also if $h=t$, with the following properties.

- In every solution of $\Phi'$ one has $z=\frac34+h$. The values of the variables of $\Phi$ are a solution of $\Phi$, and they determine the values of the further variables.
- Every solution of $\Phi$ that satisfies the condition of the table extends to a solution of $\Phi'$.

So numbers near $0$ can be added, multiplied by rational numbers and multiplied with each other, if each of them is written as the difference of a variable and $\frac34$. The condition is needed only for the extension of a solution, not for the equation $z=\frac34+h$.

## Depends on

- [The problem ETR-INV](the-problem-etr-inv.md)

## Proof depends on

None.

## Expansion

Compare the construction with the reduction to ETR-INV in the cited article.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:10.1145/3486220, in the numbering of arXiv:1704.06969v4, §3, pp. 14–15: background, for products by sums and inversions.
- The statement in this form and its proof are derived here.
