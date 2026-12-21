# Relational coding of 3-register machine computations

**3-register machines with input and output registers.** A *3-register machine with input and output registers* $M$ has a finite set of states $\{0, \dots, m-1\}$ with $m \geq 2$, five natural-number registers $\mathrm{Input}, \mathrm{Output}, \mathrm{Reg}0, \mathrm{Reg}1, \mathrm{Reg}2$, initial state $0$, halting state $1$, and for each non-halting state $i \in \{0, \dots, m-1\} \setminus \{1\}$ one instruction of one of the three forms

$$
i : \mathrm{Reg} := \mathrm{Reg} + 1;\ \mathrm{goto}\ j,
$$

$$
i : \mathrm{Reg} := \max(\mathrm{Reg} - 1, 0);\ \mathrm{goto}\ j,
$$

$$
i : \text{if } \mathrm{Reg} = 0 \text{ then goto } j \text{ else goto } k,
$$

where $0 \leq j, k < m$ and $\mathrm{Reg}$ is one of the five registers. A *configuration* of $M$ is a $6$-tuple $(\mathrm{state}, \mathrm{input}, \mathrm{output}, \mathrm{reg}0, \mathrm{reg}1, \mathrm{reg}2) \in \mathbb{N}^6$. On input $k \in \mathbb{N}$, the computation starts in the initial configuration $(0, k, 0, 0, 0, 0)$ and executes the instruction of its current state at each step; if it reaches a configuration with state $1$, the computation halts and its *output* $M(k)$ is the content of $\mathrm{Output}$ in that configuration (otherwise $M(k)$ is undefined).

**Partial successor models.** A *partial successor model* is a structure $(X, f, 0)$ in which $f : X \rightharpoonup X$ is an injective partial map and $f(x) \neq 0$ for every $x$ in the domain of $f$. Its *standard part* is the set of elements obtained from $0$ by finitely many iterated applications of $f$.

**Coding language.** Nies's finite relational language $L$ with equality consists of:

1. seven unary relation symbols $\mathrm{Time}, \mathrm{State}, \mathrm{Input}, \mathrm{Output}, \mathrm{Reg}0, \mathrm{Reg}1, \mathrm{Reg}2$;
2. for each of these seven symbols $X$, a binary relation symbol $f_X$ and a unary relation symbol $\mathrm{Zero}_X$;
3. a $7$-ary relation symbol $R$.

Variable conventions: $t$ ranges over elements satisfying $\mathrm{Time}$ (the variables $s$ and $s_0, \dots, s_{m-1}$ are not restricted), while $c$ and $d$ abbreviate $6$-tuples $(x_1, \dots, x_6)$ of variables constrained by $\mathrm{State}(x_1) \wedge \mathrm{Input}(x_2) \wedge \mathrm{Output}(x_3) \wedge \mathrm{Reg}0(x_4) \wedge \mathrm{Reg}1(x_5) \wedge \mathrm{Reg}2(x_6)$. For such a tuple $c$, write $\mathrm{State}(c), \dots, \mathrm{Reg}2(c)$ for its components, $c = d$ for componentwise equality, and $\mathrm{Zero}(X(c))$ for $\mathrm{Zero}_X(X(c))$.

**Coding sentences.** Fix a 3-register machine $M$ with $m \geq 2$ states and an input $k \in \mathbb{N}$. Let $\gamma_k$ be the conjunction of the following sentences of $L$, each in $\Pi_2$ (with $\Sigma_1$ and $\Pi_1$ conjuncts brought into $\Pi_2$ form):

1. *Uniqueness of configuration at each step* ($\Pi_1$):

$$
(\forall t)(\forall c)(\forall d)\bigl[R(t, c) \wedge R(t, d) \to c = d\bigr].
$$

2. *Partial successor axioms* ($\Pi_1 \wedge \Sigma_1$) for each of the seven unary symbols $X$: $f_X$ is a partial injective map from $X$ into $X$, that is,

$$
(\forall x)(\forall y)\bigl[f_X(x, y) \to X(x) \wedge X(y)\bigr]
\wedge (\forall x)(\forall y)(\forall z)\bigl[f_X(x, y) \wedge f_X(x, z) \to y = z\bigr]
\wedge (\forall x)(\forall y)(\forall z)\bigl[f_X(x, z) \wedge f_X(y, z) \to x = y\bigr],
$$

together with

$$
(\forall x)\bigl[\mathrm{Zero}_X(x) \to X(x)\bigr]
\wedge (\forall x)(\forall y)\bigl[\mathrm{Zero}_X(x) \wedge \mathrm{Zero}_X(y) \to x = y\bigr]
\wedge (\exists x)\bigl[\mathrm{Zero}_X(x)\bigr]
\wedge (\forall x)(\forall y)\bigl[f_X(x, y) \to \neg\mathrm{Zero}_X(y)\bigr].
$$

3. *Existence of the $m$ standard states* ($\Sigma_1$):

$$
(\exists s_0)\cdots(\exists s_{m-1})\Bigl[\mathrm{Zero}_{\mathrm{State}}(s_0) \wedge \bigwedge_{0 \leq i < m-1} f_{\mathrm{State}}(s_i, s_{i+1})\Bigr].
$$

4. *Existence of a correct initial configuration* ($\Sigma_1$):

$$
(\exists c)(\exists t)\Bigl[\mathrm{Zero}_{\mathrm{Time}}(t) \wedge R(t, c) \wedge \mathrm{Zero}(\mathrm{State}(c)) \wedge \mathrm{Zero}(\mathrm{Output}(c)) \wedge \mathrm{Zero}(\mathrm{Reg}0(c)) \wedge \mathrm{Zero}(\mathrm{Reg}1(c)) \wedge \mathrm{Zero}(\mathrm{Reg}2(c)) \wedge (\exists i_0)\cdots(\exists i_k)\Bigl(\mathrm{Zero}_{\mathrm{Input}}(i_0) \wedge \mathrm{Input}(c) = i_k \wedge \bigwedge_{0 \leq r < k} f_{\mathrm{Input}}(i_r, i_{r+1})\Bigr)\Bigr],
$$

where for $k = 0$ the empty conjunction $\bigwedge_{0 \leq r < 0} f_{\mathrm{Input}}(i_r, i_{r+1})$ is $\top$.

5. *Stepwise correctness* ($\Pi_2$):

$$
(\forall s_0)\cdots(\forall s_{m-1})\Bigl[\mathrm{Zero}_{\mathrm{State}}(s_0) \wedge \bigwedge_{0 \leq i < m-1} f_{\mathrm{State}}(s_i, s_{i+1}) \to (\forall t)(\forall c)\bigl[R(t, c) \to \bigl(\mathrm{State}(c) = s_1 \vee (\exists s)(\exists d)[f_{\mathrm{Time}}(t, s) \wedge R(s, d) \wedge \mathrm{Succ}(c, d)]\bigr)\bigr]\Bigr],
$$

where $\mathrm{Succ}(c, d)$ is the quantifier-free formula $\bigwedge_{0 \leq i < m,\ i \neq 1} [\mathrm{State}(c) = s_i \to \psi_i(c, d)]$, and for each non-halting state $i$ the quantifier-free formula $\psi_i(c, d)$ requires all unmodified registers to stay equal between $c$ and $d$ and specifies the update of the addressed register $\mathrm{Reg}$ and of $\mathrm{State}(d)$:

- for $i : \text{if } \mathrm{Reg} = 0 \text{ then goto } j \text{ else goto } k$, all five registers stay equal and $((\mathrm{Zero}(\mathrm{Reg}(c)) \wedge \mathrm{State}(d) = s_j) \vee (\neg\mathrm{Zero}(\mathrm{Reg}(c)) \wedge \mathrm{State}(d) = s_k))$;
- for $i : \mathrm{Reg} := \mathrm{Reg} + 1;\ \mathrm{goto}\ j$, the other four registers stay equal, $f_{\mathrm{Reg}}(\mathrm{Reg}(c), \mathrm{Reg}(d))$ holds, and $\mathrm{State}(d) = s_j$;
- for $i : \mathrm{Reg} := \max(\mathrm{Reg} - 1, 0);\ \mathrm{goto}\ j$, the other four registers stay equal, $(f_{\mathrm{Reg}}(\mathrm{Reg}(d), \mathrm{Reg}(c)) \vee (\mathrm{Zero}(\mathrm{Reg}(c)) \wedge \mathrm{Zero}(\mathrm{Reg}(d))))$ holds, and $\mathrm{State}(d) = s_j$.

Finally, let $\text{0-Stop}$ be the $\Sigma_1$-sentence

$$
(\exists c)(\exists t)\bigl[R(t, c) \wedge (\exists s)[\mathrm{Zero}_{\mathrm{State}}(s) \wedge f_{\mathrm{State}}(s, \mathrm{State}(c))] \wedge \mathrm{Zero}(\mathrm{Output}(c))\bigr],
$$

and let $\varphi_k$ be the $\Sigma_2$-sentence $\gamma_k \to \text{0-Stop}$ (put into $\Sigma_2$ prenex form in the sense of [hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)).

## Remarks

The source's claims beyond the statement above. Nies writes $m$ instructions with $0 \leq i, j, k < m$, initial state $0$ and halting state $1$ (pp. 11–12), leaving $m \geq 2$ implicit. On pp. 13–14, Nies's printed list of conjuncts of $\gamma_k$ omits clause 3 (existence of the $m$-element chain $s_0, \dots, s_{m-1}$ in $\mathrm{State}$); clause 3 is a $\Sigma_1$-sentence, so including it preserves the $\Pi_2$ form of $\gamma_k$ and the $\Sigma_2$ form of $\varphi_k$ and prevents clause 5 from holding vacuously in structures where $f_{\mathrm{State}}$ is empty. On p. 14, Nies writes `f_Time(t) = s` for the binary relation atom $f_{\mathrm{Time}}(t, s)$, `Ouptut(d)` for $\mathrm{Output}(d)$, and omits the outer parentheses around the disjunction in the zero-test clause of $\psi_i$; the page corrects these typographical slips and writes out the domain and range conditions of the partial successor axioms explicitly.

## Depends on

- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 2, proof of Theorem 2.1, pp. 11–15.
