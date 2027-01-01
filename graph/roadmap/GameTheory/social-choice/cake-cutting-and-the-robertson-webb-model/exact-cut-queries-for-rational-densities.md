# Exact cut queries for a rational piecewise-constant density

Let $V$ be the valuation of the [rational piecewise-constant density](exact-evaluation-queries-for-rational-densities.md) $\rho=\sum_{j=1}^m h_j\mathbf 1_{(a_j,b_j]}$ of mass one on $[0,1]$, with rational endpoints and rational heights $h_j\ge0$. Let $x\in[0,1]$ and $\alpha$ be rational with $0\le\alpha\le V([x,1])$. Then the [cut response](cut.md), the least $c\in[x,1]$ with $V([x,c])=\alpha$, is rational and is computed exactly with finitely many rational arithmetic operations and comparisons, as follows.

For target zero the response is $x$. For $\alpha>0$, list the distinct points of $\{x,1\}\cup\bigl(\{a_j,b_j:1\le j\le m\}\cap(x,1)\bigr)$ in increasing order as $x=p_0<p_1<\cdots<p_k=1$. Let $r$ be the least index with $V([x,p_{r+1}])\ge\alpha$, and let $\sigma_r$ be the sum of the $h_j$ with $a_j\le p_r$ and $p_{r+1}\le b_j$. Then $\sigma_r>0$ and

$$
c=p_r+\frac{\alpha-V([x,p_r])}{\sigma_r}.
$$

If the target is attained on an interval of endpoints, as happens when $\rho$ vanishes on a stretch, this is the left endpoint of the whole interval of solutions in $[x,1]$.

## Depends on

- [Exact evaluation queries for a rational piecewise-constant density](exact-evaluation-queries-for-rational-densities.md)
- [Cut](cut.md)
- [To RWValuation](to-rwvaluation.md)

## Proof depends on

- [Least cut point for a piecewise constant density](exists-unique-is-least-cut-2.md)
- [Cut spec](cut-spec.md)
- [Eval self](eval-self.md)
- [Eval mono right](eval-mono-right.md)
- [Additivity of evaluation queries](eval-add-eval.md)
- [The greatest member of a finite set strictly below a point](../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/greatest-member-strictly-below-a-point.md), for the breakpoints around the response

## Expansion

Compare the query conventions, in particular the choice of the least solution as the cut response, with the chapter by Procaccia cited below. The formula is derived here for the conventions of this page and is not credited to the cited works; its proof needs no further pages.

## Sources

- A. D. Procaccia, *Cake Cutting Algorithms*, Chapter 13 of F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, §§13.2 and 13.4 (not read; unverified): background, for the cake, the valuations and the evaluation and cut queries of the Robertson–Webb model.
- J. Robertson and W. Webb, *Cake-Cutting Algorithms: Be Fair If You Can*, A K Peters, 1998 (not read; unverified): background, for the model named after its authors.
- The rationality, the formula and their proof are derived here. The valuation and query conventions are those of `MathlibExt.GameTheory.FairDivision.RobertsonWebb` (`RWValuation.eval`, `RWValuation.cut`, `PiecewiseConstantDensity.density` and `PiecewiseConstantDensity.toRWValuation`).
