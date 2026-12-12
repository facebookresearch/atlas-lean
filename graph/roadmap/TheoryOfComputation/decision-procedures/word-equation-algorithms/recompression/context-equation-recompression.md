# Recompression algorithm for context equations

ContextEqSat is a nondeterministic procedure that works on a context equation in phases, compressing a guessed solution directly on the equation by chain, pair and leaf compression, after popping letters out of the variables so that no compressed occurrence crosses a variable.

**Setting.** Let $\Sigma$ be a finite ranked signature with maximal arity $k \ge 1$ that has a letter of each arity $0, 1, \dots, k$; this is the assumption that the source makes after [its reduction to extended signatures](context-equation-extended-signature.md). Let $\mathcal{V}$ be a set of first-order variables (arity $0$) and $\mathcal{C}$ a set of context variables (arity $1$). A [context equation](equation.md) $u = v$ consists of two [terms](term.md) over $\Sigma \cup \mathcal{V} \cup \mathcal{C}$; $|u|$ is the number of nodes of $u$, and an input equation has size $n = |u| + |v|$. The explicit letters of the stored equation are the letters of the signature occurring in it. A new letter is a symbol outside the current signature, which the procedure adds to it with an arity of at most $k$. The procedure makes guesses, each an arbitrary choice among finitely many possibilities or an arbitrary natural number. A guess is said to follow a [nonempty](origin-of-nodes-in-a-substituted-term.md) solution $S$ of the stored equation when it is the true value for $S$; the equation changes accordingly and $S$ changes with it ("implicitly"), and the analyses choose guesses that follow a solution.

**Operations on the stored equation.** Compositions are those of terms: for a unary letter $a$ and a context variable $X$, replacing $X$ by $aX$ turns each subterm $X(s)$ into $a(X(s))$ and replacing $X$ by $Xa$ turns it into $X(a(s))$; for a first-order variable $x$, replacing $x$ by $ax$ turns it into $a(x)$. Writing $a^\ell$ for $\ell$ copies of $a$ composed, $\ell$ is stored in binary. Removing a context variable $X$ turns each subterm $X(s)$ into $s$.

**Subprocedures.** In each one $\Gamma_1, \Gamma_2$ are disjoint sets of unary letters, $\Gamma_{\ge 1}$ a set of letters of arity at least $1$ and $\Gamma_0$ a set of constants; the equation is read as the tree whose root, labelled by a binary symbol $=$, has the children $u$ and $v$, so that variables and context variables are never compressed.

1. $\mathrm{CutPrefSuff}(\Gamma_1)$. For each first-order variable $x$ and each context variable $X$, guess whether the first letter of the value is a letter $a \in \Gamma_1$; if so guess $\ell \ge 1$ such that $a^\ell$ is the maximal $a$-prefix of the value and replace $x$ by $a^\ell x$, respectively $X$ by $a^\ell X$; for a context variable guess whether the rest of the value is empty and if so remove $X$. Then for each context variable $X$ still present, guess whether the last letter of its value is a letter $b \in \Gamma_1$; if so guess $r \ge 1$ such that $b^r$ is the maximal $b$-suffix, replace $X$ by $X b^r$, and guess whether the rest is empty and then remove $X$.
2. $\mathrm{ChainComp}(\Gamma_1)$ is the [chain compression](tree-compression.md) of the tree of the equation for the letters of $\Gamma_1$.
3. $\mathrm{Pop}(\Gamma_1, \Gamma_2)$. For each context variable $X$, guess whether the last letter of its value is some $a \in \Gamma_1$; if so replace $X$ by $Xa$ and guess whether the rest is empty, removing $X$ if so. Then for each context variable $X$ and each first-order variable $x$, guess whether the first letter of the value is some $b \in \Gamma_2$; if so replace $X$ by $bX$, respectively $x$ by $bx$, and for a context variable guess whether the rest is empty, removing $X$ if so.
4. $\mathrm{PartComp}(\Gamma_1, \Gamma_2)$ is the [pair compression](tree-compression.md) of the tree of the equation.
5. $\mathrm{GenPop}(\Gamma_{\ge 1}, \Gamma_0)$. For each first-order variable $x$, guess whether its value is a constant of $\Gamma_0$ and, if so, replace $x$ by that constant. Then for each context variable $X$, guess the last letter $f$ of its value; if $f \in \Gamma_{\ge 1}$ and for some $a \in \Gamma_0$ the equation has a subterm $X(a)$, let $m$ be the arity of $f$, guess the position $i$ of the hole among the children of the last $f$ in the value, and replace $X$ by $X\, f(x_1, \dots, x_{i-1}, \Omega, x_{i+1}, \dots, x_m)$ with new first-order variables $x_j$ (none if $m = 1$); guess whether the rest of the value is empty and, if so, remove $X$. Finally for each of the new variables guess whether its value is a constant of $\Gamma_0$ and, if so, replace it by that constant.
6. $\mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0)$ is the [leaf compression](tree-compression.md) of the tree of the equation.

**The procedure.** First guess a set of context variables and remove each (so that the context variables that remain can be given nonempty values). Then, while $|u| > 1$ or $|v| > 1$, run one phase, which consists of two subphases; each subphase does the following in this order.

- Let $\Gamma_1$ be the set of unary letters of the equation; run $\mathrm{CutPrefSuff}(\Gamma_1)$ and then $\mathrm{ChainComp}(\Gamma_1)$.
- Let $\Gamma$ be the set of unary letters of the equation, guess a partition of $\Gamma$ into $\Gamma_1, \Gamma_2$, and run $\mathrm{Pop}(\Gamma_1, \Gamma_2)$ and then $\mathrm{PartComp}(\Gamma_1, \Gamma_2)$.
- Let $\Gamma_{\ge 1}$ consist of the letters of arity at least $1$ of the equation together with one letter $f_i$ of arity $i$, not occurring in the equation, for each $1 < i \le k$, and $\Gamma_0$ of the constants of the equation together with one constant $c$ not occurring in it; each of these extra letters comes from the current signature or is new. Run $\mathrm{GenPop}(\Gamma_{\ge 1}, \Gamma_0)$ and then $\mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0)$.

When $|u| \le 1$ and $|v| \le 1$, each side is a constant or a first-order variable, and the procedure answers YES unless the two sides are different constants, when it answers NO.

## Remarks

The source's claims beyond the statement above. Jeż (arXiv:1310.4367v2, Section 6, before Algorithm 11): "The reason to have two subphases is quite simple: (for appropriate guess of partition) the first subphase ensures that the size of the (size-minimal) solution decreases by a constant factor (cf. Theorem 1), the second phase is used to make sure that the size of the equation is bounded".

## Depends on

- [Compression of a tree](tree-compression.md)
- [Context equations](equation.md)
- [Terms](term.md)
- [Origin of the nodes of a substituted term](origin-of-nodes-in-a-substituted-term.md)
- [Solutions over an extended signature give solutions over the signature](context-equation-extended-signature.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Algorithm 11 (ContextEqSat) and Algorithms 5–10 (PartitionComp, Pop, ChainComp, CutPrefSuff, GenPop, LeafComp) in Sections 4–6; the removal of context variables with empty value at the start is the source's remark after Definition 3 (Section 3.1); the closing step is its "Solve the problem naively"
