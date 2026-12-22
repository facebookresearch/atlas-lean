# Euclidean spatial voting model and core

Let $N=\{1,\dots,n\}$ be a finite set of voters and let the policy space be $\mathbb{R}^m$ with $m\ge 1$ and the Euclidean norm $\lVert\cdot\rVert$. Each voter $i$ has an *ideal point* $x_i\in\mathbb{R}^m$ and the *Euclidean preference* $\succsim_i$ given by $y\succsim_i z$ iff $\lVert y-x_i\rVert\le\lVert z-x_i\rVert$, with strict part $y\succ_i z$ iff $\lVert y-x_i\rVert<\lVert z-x_i\rVert$. The *strict majority relation* $P$ on $\mathbb{R}^m$ is defined by

$$y\,P\,z\iff\big\lvert\{i\in N : y\succ_i z\}\big\rvert>\tfrac{n}{2}.$$

The *win set* of $z\in\mathbb{R}^m$ is $W(z)=\{y\in\mathbb{R}^m : y\,P\,z\}$. A point $x^{\ast}\in\mathbb{R}^m$ is a *majority core point* if $W(x^{\ast})=\varnothing$, and the *majority core* is the set of majority core points. A finite sequence $z_0,z_1,\dots,z_k$ in $\mathbb{R}^m$ is a *majority agenda path* from $z_0$ to $z_k$ if $z_j\,P\,z_{j-1}$ for every $j\in\{1,\dots,k\}$.

## Depends on

None beyond Euclidean space and its norm.

## Sources

- Richard D. McKelvey, *Intransitivities in multidimensional voting models and some implications for agenda control*, *Journal of Economic Theory* 12(3):472–482, 1976, [doi:10.1016/0022-0531(76)90040-5](https://doi.org/10.1016/0022-0531(76)90040-5) (not read; unverified).
- [Richard D. McKelvey, *General Conditions for Global Intransitivities in Formal Voting Models*, *Econometrica* 47(5):1085–1112, 1979](https://www.haverford.edu/sites/default/files/McKelvey1979.pdf), [doi:10.2307/1911951](https://doi.org/10.2307/1911951): Section 2, majority rule for an odd number of voters (p. 1088), and a core point as a point beaten by no other point, with the points reachable by finite majority paths (p. 1090).
- [Nicholas R. Miller, *The spatial model of social choice and voting*, in J. C. Heckelman and N. R. Miller (eds.), *Handbook of Social Choice and Voting*, Edward Elgar, 2015](https://userpages.umbc.edu/~nmiller/RESEARCH/SPATIALMODEL.NRM.FINX.pdf), [doi:10.4337/9781783470730.00017](https://doi.org/10.4337/9781783470730.00017), read in the author's final manuscript of February 2015: Section 2.3 (absolute $k$-majority rule, win sets and the core).
- [Charles R. Plott, *A Notion of Equilibrium and Its Possibility Under Majority Rule*, *The American Economic Review* 57(4):787–806, 1967](https://authors.library.caltech.edu/records/rzmbm-kft47/files/a_notion_of_equilibrium.pdf), Section II (p. 790): an odd number of decision makers, and indifferent voters do not vote for a motion.
