# Improving rays when one linear program is infeasible

Let $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and $c\in\mathbb R^n$. Write

$$
P=\{x\in\mathbb R^n:x\ge 0,\ Ax\le b\},\qquad
D=\{y\in\mathbb R^m:y\ge 0,\ A^{\mathsf T}y\ge c\},
$$

with componentwise inequalities. Maximize $c^{\mathsf T}x$ on $P$ and minimize $b^{\mathsf T}y$ on $D$.

If exactly one feasible region is empty, the other admits an improving ray from every feasible point:

- If $P=\varnothing$ and $D\ne\varnothing$, there is a direction $v\ge 0$ with $A^{\mathsf T}v\ge 0$ and $b^{\mathsf T}v<0$. For every $y\in D$ and $t\ge 0$, the point $y+tv$ belongs to $D$ and has objective $b^{\mathsf T}y+t b^{\mathsf T}v$.
- If $D=\varnothing$ and $P\ne\varnothing$, there is a direction $u\ge 0$ with $Au\le 0$ and $c^{\mathsf T}u>0$. For every $x\in P$ and $t\ge 0$, the point $x+tu$ belongs to $P$ and has objective $c^{\mathsf T}x+t c^{\mathsf T}u$.

## Depends on

- [Feasible region of a linear program](../feasible.md): use $(A,b)$ for the primal and $(-A^{\mathsf T},-c)$ for the dual.

## Proof depends on

- [Exists nonneg mul Vec le iff](exists-nonneg-mul-vec-le-iff.md): apply the inequality form of Farkas’ lemma to the empty region, using $(-A^{\mathsf T},-c)$ when the dual is infeasible.

## Sources

- D. P. Williamson, [*Mathematical Programming I, Lecture 7*](https://people.orie.cornell.edu/dpw/orie6300/fall2008/Lectures/lec07.pdf), Cornell ORIE 6300, September 23, 2008, notes by Gabriel Zayas-Caban, Theorems 1–2, p. 7-1, and proof of Theorem 3, Cases 1–2, p. 7-3. Here the bounds $-x\le 0$ are included among the primal rows, with their dual multipliers written as $A^{\mathsf T}y-c$.
- A. Schrijver, [*A Course in Combinatorial Optimization*](https://homepages.cwi.nl/~lex/files/dict.pdf), CWI and University of Amsterdam, March 23, 2017, §2.3, Corollary 2.5a, pp. 31–32 (alternative for the system with the bounds included as rows).
