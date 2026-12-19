# The $x$ and $y$ values in rooted PCP countermodels with positive first-coordinate codes are powers of the common parameter

**Lemma (Vidal, §3, Corollary 3.5, p. 1588, power representation).** Let $P=((x_i,y_i))_{i=1}^n$ be a numerical Post correspondence instance in base $s\ge 2$, with $x_i\ge 1$ for $1\le i\le n$. Write $(\Gamma_P,\varphi_P)$ for its modal encoding in the propositional variables $x,y,z$. Let $A$ belong to a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. Suppose a safe $A$-valued Kripke model has a tree as its frame, with edges directed away from its root $u$. Write $e(v,\psi)$ for the value of a formula $\psi$ at a world $v$. Suppose every premise in $\Gamma_P$ has value $1$ at every world and $e(u,\varphi_P)<1$. Set $\alpha=e(u,z)$. For each world $v$ there are nonnegative integers $m_v,n_v$ such that

$$
e(v,x)=\alpha^{m_v},\qquad e(v,y)=\alpha^{n_v}.
$$

Here the powers use the monoidal product of $A$.

**Proof.** Parameter constancy gives $e(v,z)=\alpha$ at every world, and the finite-root-height lemma gives $h(u)<\infty$, where $h(v)$ is the supremum of the lengths of successor paths from $v$. Each world $v$ is reached by a finite path from $u$. Prepending that path to any path from $v$ gives $h(v)\le h(u)$, so $h(v)$ is finite. If $w$ is a successor of $v$, prepending the edge to a path from $w$ gives $h(w)+1\le h(v)$. Thus we can induct on $h(v)$.

The modal agreement premises are $\neg\Box 0\to(\Box p\leftrightarrow\Diamond p)$ for $p\in\{x,y,z\}$, where $\leftrightarrow$ denotes bi-implication and the box and diamond take the infimum and supremum of the successor values. The tile premise is

$$
\bigvee_{i=1}^n\bigl((x\leftrightarrow (\Box x)^{s^{|x_i|}}z^{x_i})\wedge(y\leftrightarrow (\Box y)^{s^{|y_i|}}z^{y_i})\bigr),
$$

where $|x_i|$ and $|y_i|$ are base-$s$ digit lengths and juxtaposition is monoidal product. The tile premise is a finite disjunction evaluated in a chain, so at each world some disjunct has value $1$. Its two equivalences give the values of $x$ and $y$ using the same index $i$.

At a leaf $v$, the empty infimum is $1$, so $\Box x$ and $\Box y$ both have value $1$. The selected disjunct gives $e(v,x)=\alpha^{x_i}$ and $e(v,y)=\alpha^{y_i}$.

At a nonleaf $v$, every successor gives the constant $0$ value $0$. Hence $e(v,\Box 0)=0$ and $e(v,\neg\Box 0)=1$. The modal agreement premises therefore force the infimum and supremum of the successor values of each variable to agree. Every successor value lies between those two bounds, so the box values for $x$ and $y$ are their values at any chosen successor $w$. By induction those values are $\alpha^{m_w}$ and $\alpha^{n_w}$. The selected disjunct at $v$ then gives

$$
e(v,x)=\alpha^{m_w s^{|x_i|}+x_i},\qquad e(v,y)=\alpha^{n_w s^{|y_i|}+y_i}.
$$

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Directed many-valued Kripke model](directed-kripke-model.md)
- [Weak saturation](weakly-saturated.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)

## Proof depends on

- [The PCP parameter is constant on a rooted countermodel](constant-z.md)
- [A rooted PCP countermodel with positive first-coordinate codes has finite root height](pcp-countermodel-finite-root-height.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definition 2.5 (p. 1584), Definition 2.7 and the preceding digit-length convention (p. 1585); §3, encoding clauses (1) and (3) following Theorem 3.2 (p. 1586), and Lemmas 3.3–3.4 and Corollary 3.5 (p. 1588).
