# Recursively enumerable sets in nine and ten integer unknowns

Let $\mathcal{A} \subseteq \mathbb{N}$ be any recursively enumerable set, where $\mathbb{N}$ is the set of nonnegative integers.

(i) There is a polynomial $P_{\mathcal{A}}(z_0,\dots,z_9)$ with integer coefficients such that for every $a \in \mathbb{N}$, if there exist integers $z_1,\dots,z_8$ and an integer $z_9 \ge 0$ with $P_{\mathcal{A}}(a,z_1,\dots,z_9) = 0$ then $a \in \mathcal{A}$, and if $a \in \mathcal{A}$ then for every integer $Z > 0$ there exist integers $z_1 \ge Z,\dots,z_9 \ge Z$ with $P_{\mathcal{A}}(a,z_1,\dots,z_9) = 0$.

(ii) There is a polynomial $Q_{\mathcal{A}}(z_0,\dots,z_{10})$ with integer coefficients such that for every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if there exist integers $z_1,\dots,z_9$ and an integer $z_{10} \ne 0$ with $Q_{\mathcal{A}}(a,z_1,\dots,z_{10}) = 0$.

Here $a$ ranges over all nonnegative integers including $0$; in (i), $z_1,\dots,z_8$ range over all integers, $z_9$ ranges over integers with $z_9 \ge 0$ in the first implication and all of $z_1,\dots,z_9$ range over integers with $z_i \ge Z$ in the second, and $Z$ ranges over positive integers; in (ii), $z_1,\dots,z_9$ range over all integers and $z_{10}$ ranges over nonzero integers.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Nonnegativity via a square](nonnegativity-via-a-square.md)

## Expansion

- Prove that (3.1) and (3.2) hold with $b$, $\mathcal{C}$ and $X,Y\in\mathbb{Z}[a,f,g]$ (Theorem 3.1).
- Prove that there are integers $h,k,l,w,x,y\ge b$ such that both (4.8) and (4.9) hold (Theorem 4.1).
- Prove that $b\in p\uparrow$ and $\binom{pX}{X}\equiv0\pmod Y$ (Theorem 4.2).
- Prove that for $k\ge1$ and integers $A_1,\dots,A_k,R,S,T$ with $S\ne0$, $A_1\in\square\land\dots\land A_k\in\square\land S\mid T\land R>0$ iff $\exists n\ge0\,[M_k(A_1,\dots,A_k,S,T,R,n)=0]$ with $M_k$ as in (5.2) (Lemma 5.1).
- Prove that if (4.8) holds with $b\in\square$ and $O>0$ then $P_{\mathcal{A}}(a,f,g,h,k,l,w,x,y,m)=0$ for some integer $m\ge b$, with $P_{\mathcal{A}}$ as in (5.8) (Remark 5.2).
- Prove that $b\in\square$, $(3O-4)z^2+1\in\square$ and (4.8) holds iff $Q_{\mathcal{A}}(a,f,g,h,k,l,m,w,x,y,z)=0$ for some integer $m$ (Lemma 5.3).

## Sources

- Zhi-Wei Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. 64 (2021), no. 2, 281–306, https://doi.org/10.1007/s11425-020-1813-5, read in the copy arXiv:1704.03504v7: Theorem 1.1 (i) and (ii), proof in Section 5.
