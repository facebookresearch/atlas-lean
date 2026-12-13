# Dadush–Tiwari: enumerative branching proofs serialize into Chvátal–Gomory cuts

Let $n\in\mathbb N$ and let $K\subseteq\mathbb R^n$ be a compact convex set.

- For $a\in\mathbb Z^n$, the **Chvátal–Gomory cut** of $K$ induced by $a$ gives $\mathrm{CG}(K,a)=\{x\in K:a\cdot x\le\lfloor\sup_{z\in K}a\cdot z\rfloor\}$. The cut of an empty relaxation is empty.
- For a list $L=(a_1,\dots,a_N)$ of vectors in $\mathbb Z^n$, $\mathrm{CG}(K,L)$ is the result of applying the cuts induced by $a_1,\dots,a_N$ to $K$ one after another, in this order, recomputing each cut on the current relaxation. The empty list applies no cuts.
- A list $L$ with $\mathrm{CG}(K,L)=\emptyset$ is a cutting planes proof of integer infeasibility of $K$ of length $N$.

An **enumerative branching proof** of integer infeasibility for $K$ is a finite rooted tree $T$ in which every node $v$ carries a relaxation $K_v$, the root carrying $K$. Its nodes are represented by a finite set of paths of integer child labels containing the empty path and closed under taking parents. The root is the empty path, and the child of $v$ labelled by $b$ is the path $v$ followed by $b$.

- Every node carries an integer direction $a_v$ and rational bounds $l_v,u_v$. At a node $v$ with $K_v\ne\emptyset$, the direction satisfies $a_v\ne0$ and the bounds satisfy $\{a_v\cdot x:x\in K_v\}\subseteq[l_v,u_v]$.
- At every node, including empty nodes, there is exactly one child $v_b$ for every integer $b$ with $l_v\le b\le u_v$, and there are no other children. Each child carries $K_{v_b}=\{x\in K_v:a_v\cdot x=b\}$, including when the parent relaxation is empty.
- Every leaf $v$ has $K_v=\emptyset$, or an interval $[l_v,u_v]$ that contains no integer. An empty leaf also has an interval containing no integer; its direction is unused.

Empty initial and intermediate relaxations are allowed. Once the current relaxation is empty, no further cut is needed. Write $|T|$ for the number of all nodes of $T$, including leaves.

**Theorem.** If $T$ is an enumerative branching proof of integer infeasibility for $K$, then there is a list $L=(a_1,\dots,a_N)$ of vectors in $\mathbb Z^n$ with $\mathrm{CG}(K,L)=\emptyset$ and $N\le2|T|-1$.

## Remarks

Dadush and Tiwari count cuts, not the bits used to write their integer coefficients (Theorem 4, p. 34:10). For a rational polytope, they distinguish this length bound from a polynomial bound on the size of a certified proof obtained by recompilation (pp. 34:4–34:5). Their formal definition of an enumerative branching proof takes rational lower and upper bounds (Definition 12, p. 34:13).

## Sources

- D. Dadush, S. Tiwari, "On the complexity of branching proofs", CCC (2020), LIPIcs 169, Art. 34, doi:10.4230/LIPIcs.CCC.2020.34:
  - Chvátal–Gomory cuts and $\mathrm{CG}(K, L)$, p. 34:4;
  - cutting planes proofs as lists of cuts and the recompilation remark, p. 34:5;
  - enumerative branching proofs, p. 34:9, and Definition 12, p. 34:13;
  - Theorem 4, p. 34:10;
  - Lemma 20, p. 34:16, and Lemma 30, p. 34:31, lifting Chvátal–Gomory cuts;
  - Algorithm 3 and Claim 31, pp. 34:31–34:33, the proof of Theorem 4.

  In arXiv:2006.04124v1, Theorem 4 is Theorem 1.4, and Lemmas 20 and 30 are Lemmas 2.14 and 4.1.
