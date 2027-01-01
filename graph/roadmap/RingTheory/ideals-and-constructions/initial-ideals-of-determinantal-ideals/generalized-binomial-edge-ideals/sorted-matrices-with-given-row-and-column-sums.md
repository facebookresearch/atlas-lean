# Sorted matrices with given row and column sums

Let $X$ be a finite nonempty totally ordered set, let $d\ge1$ be an integer, and let $r_1,\dots,r_d\ge0$ and $c_x\ge0$ for $x\in X$ be integers with $\sum_ir_i=\sum_xc_x$. Let $\mathcal M$ be the set of the matrices $A=(A(i,x))_{1\le i\le d,\,x\in X}$ of nonnegative integers with the row sums $\sum_xA(i,x)=r_i$ and the column sums $\sum_iA(i,x)=c_x$.

Call $A\in\mathcal M$ **sorted** if $i\ge j$ whenever $x<y$, $A(i,x)>0$ and $A(j,y)>0$. Order the places by $(i,x)>(j,y)$ when $i>j$, or $i=j$ and $x>y$. For different $A,B\in\mathcal M$ write $A<B$ if $A(i,x)<B(i,x)$ at the greatest place $(i,x)$ at which they differ.

1. $\mathcal M$ contains exactly one sorted matrix $A$. It arises as follows. List the row labels $1,\dots,d$ in decreasing order, with $i$ repeated exactly $r_i$ times, so that a label with $r_i=0$ does not occur. Cut the list into consecutive pieces of the lengths $c_x$, in the order of $X$; a piece is empty if $c_x=0$. Then $A(i,x)$ is the number of times that $i$ occurs in the piece of $x$. If all sums are $0$, the list is empty and $A$ is the zero matrix.
2. $A<B$ for every other $B\in\mathcal M$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Look for the statement in the literature on matrices with given row and column sums and cite it with an exact locator.

## Sources

The statement and its proof are derived here.
