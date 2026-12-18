# Arithmetic consistency of asynchronous temporal truth tables

Let $\psi$ be a quantifier-free asynchronous HyperLTL formula whose occurring trace variables are numbered $V=\{0,\ldots,\ell-1\}$, where $\ell\ge 1$. Fix a trace $\sigma_x$ for each $x\in V$ and a trajectory $t$ with $\varnothing\ne t(i)\subseteq V$ for every $i\in\mathbb N$. For a pointer assignment $q:V\to\mathbb N$, write $q_{i,k}(x)=q(x)+|\{j\in\mathbb N:i\le j<i+k,\ x\in t(j)\}|$ for the pointer after $k$ steps starting at trajectory position $i$. The truth values of the subformulas of $\psi$ are the unique $\{0,1\}$-valued table $B(q,i,\chi)$ satisfying the following conditions for every pointer assignment $q$, position $i\in\mathbb N$, and subformula of the indicated form:

- $B(q,i,p_x)=1$ exactly when $p\in\sigma_x(q(x))$.
- $B(q,i,\neg\chi)=1$ exactly when $B(q,i,\chi)=0$.
- $B(q,i,\chi\lor\eta)=1$ exactly when at least one of $B(q,i,\chi)$ and $B(q,i,\eta)$ is $1$.
- $B(q,i,\mathbf X\chi)=1$ exactly when $B(q_{i,1},i+1,\chi)=1$.
- $B(q,i,\chi\mathbin{\mathbf U}\eta)=1$ exactly when some $k\in\mathbb N$ has $B(q_{i,k},i+k,\eta)=1$ and $B(q_{i,r},i+r,\chi)=1$ for every $0\le r<k$.

For the arithmetic check, give proposition names distinct natural-number codes and fix a syntax coding of formulas with primitive-recursive tests for well-formedness, outermost constructor, immediate constituents, and subformulas. For tuples of natural numbers use Cantor pairing $P(a,b)=(a+b)(a+b+1)/2+b$: the code of $(a_0,\ldots,a_{m-1})$ is $P(m,s_m)$, where $s_0=0$ and $s_{j+1}=P(s_j,a_j)$ for $0\le j<m$. In particular, the code of $q$ is the tuple code of $(q(0),\ldots,q(\ell-1))$. Write $\operatorname{code}$ for these encodings, using the codes of the entries in a tuple that contains a formula, proposition, or pointer assignment. Let $S_{\mathrm{tr}}\subseteq\mathbb N$ contain exactly the codes of triples $(x,n,p)$ such that $x\in V$, $n\in\mathbb N$, and $p\in\sigma_x(n)$. Let $S_{\mathrm{traj}}\subseteq\mathbb N$ contain exactly the codes of pairs $(i,x)$ with $i\in\mathbb N$ and $x\in t(i)$.

There is a single first-order formula $\Phi(c,S_{\mathrm{tr}},S_{\mathrm{traj}},S_B)$ over $(\mathbb N,+,\cdot,<,\in)$, where $c$ is a number and the three set parameters are used only in membership tests. For every $\psi$ and valid trace and trajectory codes as above and every candidate set $S_B\subseteq\mathbb N$, $\Phi(\operatorname{code}(\psi),S_{\mathrm{tr}},S_{\mathrm{traj}},S_B)$ holds if and only if the table defined by $B_{S_B}(q,i,\chi)=1$ exactly when $\operatorname{code}(q,i,\chi)\in S_B$ satisfies all five conditions for every $q:V\to\mathbb N$, $i\in\mathbb N$, and subformula $\chi$ of $\psi$. The check can express a $k$-step pointer update by a coded list of $k+1$ pointer tuples, requiring each consecutive update to increment exactly the coordinates marked by $S_{\mathrm{traj}}$ at that step.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on

None.

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", Electronic Proceedings in Theoretical Computer Science 454 (GandALF 2026), doi:10.4204/EPTCS.454.13, arXiv:2606.06091v2, Section 3, proof of Theorem 2, pp. 189–190.
