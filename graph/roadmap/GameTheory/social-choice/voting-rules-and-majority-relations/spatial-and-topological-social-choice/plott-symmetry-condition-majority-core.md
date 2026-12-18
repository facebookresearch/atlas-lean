# Plott's symmetry condition for the majority core

Let $m\ge 2$, let $n\ge 3$ be odd, and let voters $1,\dots,n$ have Euclidean preferences on $\mathbb{R}^m$ with pairwise distinct ideal points $x_1,\dots,x_n$. A point $x^{\ast}\in\mathbb{R}^m$ is a majority core point if and only if both of the following hold:

1. $x^{\ast}=x_{i_0}$ for exactly one voter $i_0$;
2. (*radial symmetry*) for every unit vector $u\in\mathbb{R}^m$, the number of voters $i\ne i_0$ with $x_i-x^{\ast}$ a positive multiple of $u$ equals the number of voters $i\ne i_0$ with $x_i-x^{\ast}$ a positive multiple of $-u$.

## Remarks

Equivalently, the other $n-1$ ideal points can be partitioned into pairs $\{j,k\}$ such that $x^{\ast}$ lies in the open segment between $x_j$ and $x_k$; step 3 of the expansion constructs this pairing.

Plott (1967) assumes an odd number of decision makers (p. 790) and smooth utilities, and states the condition at an interior core point in terms of gradients: some voter's gradient vanishes (Theorem 1, p. 797), and when exactly one does, the remaining gradients split into pairs of negatively proportional vectors (Theorem 2, p. 799). For a Euclidean preference the gradient of voter $i$ at $x^{\ast}\ne x_i$ points along $x_i-x^{\ast}$, which gives the condition above.

## Expansion

1. With $n$ odd and distinct ideal points, show that a core point must be an ideal point: if $x^{\ast}$ were no voter's ideal point, a hyperplane through $x^{\ast}$ containing no ideal point has more than $n/2$ ideal points strictly on one side, and a small move toward that side is preferred by all of those voters.
2. For $x^{\ast}=x_{i_0}$ and a nonzero vector $v\in\mathbb{R}^m$, voters with $\langle x_i-x^{\ast},v\rangle>0$ strictly prefer $x^{\ast}+tv$ to $x^{\ast}$ for small $t>0$, while all others strictly prefer $x^{\ast}$. Hence $x^{\ast}$ is locally undefeated iff, for every nonzero $v$, at most $\tfrac{n-1}{2}$ voters satisfy $\langle x_i-x^{\ast},v\rangle>0$.
3. Necessity of radial symmetry: work with the translated vectors $x_i-x^{\ast}$, $i\ne i_0$. Suppose $a$ of them are positive multiples of $u$ and $b<a$ are positive multiples of $-u$. Pick a unit vector $v_0\perp u$ with $\langle x_i-x^{\ast},v_0\rangle\ne 0$ for every $i$ such that $x_i-x^{\ast}\notin\mathbb{R}u$ (the hyperplane $x^{\ast}+v_0^{\perp}$ through $x^{\ast}$ contains no ideal point off the line $x^{\ast}+\mathbb{R}u$), and let $c$ and $c'$ count the voters with $\langle x_i-x^{\ast},v_0\rangle>0$ and $<0$ respectively, so $c+c'+a+b=n-1$. Testing the directions $v_0+\varepsilon u$ and $-v_0+\varepsilon u$ for small $\varepsilon>0$ in step 2 gives $c+a\le\tfrac{n-1}{2}$ and $c'+a\le\tfrac{n-1}{2}$, hence $a\le b$, a contradiction; so $a=b$, and matching points on opposite rays gives the pairing.
4. Sufficiency: for a pair with $x_j=x^{\ast}+\alpha u$ and $x_k=x^{\ast}-\beta u$ ($\alpha,\beta>0$) and any $w\ne 0$, voter $j$ strictly prefers $x^{\ast}+w$ only if $\lVert w\rVert^2<2\alpha\langle w,u\rangle$, and voter $k$ only if $\lVert w\rVert^2<-2\beta\langle w,u\rangle$; both cannot hold. So each pair supplies at most one supporter of any $y\ne x^{\ast}$, voter $i_0$ supplies none, and at most $\tfrac{n-1}{2}<\tfrac{n}{2}$ voters prefer $y$ to $x^{\ast}$.

## Depends on

- [Euclidean spatial voting model and core](euclidean-spatial-voting-model-and-core.md)

## Sources

- [Charles R. Plott, *A Notion of Equilibrium and Its Possibility Under Majority Rule*, *The American Economic Review* 57(4):787–806, 1967](https://authors.library.caltech.edu/records/rzmbm-kft47/files/a_notion_of_equilibrium.pdf), Section II (p. 790), and the appendix: Theorem 1 (p. 797) and Theorem 2 (p. 799).
