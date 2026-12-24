# Relational Robinson arithmetic over QL0

Use a first-order language with a constant $0$, a unary function symbol $S$, binary predicates $=$ and $\leq$, and ternary predicates $A$ and $M$. Its logical symbols are $\to$, $\wedge$, $\vee$, the nullary connective $\bot$, and the quantifiers $\forall$ and $\exists$. Write $\neg\varphi$ for $\varphi\to\bot$, $\varphi\leftrightarrow\psi$ for $(\varphi\to\psi)\wedge(\psi\to\varphi)$, and $s\ne t$ for $\neg(s=t)$.

The Hilbert calculus $\mathrm{QL}_0$ has the following axiom schemata, where $\varphi,\psi,\chi$ range over formulas:

$$
\varphi\to\varphi,\qquad (\varphi\wedge\psi)\to\varphi,\qquad (\varphi\wedge\psi)\to\psi,\qquad \varphi\to(\varphi\vee\psi),\qquad \psi\to(\varphi\vee\psi).
$$

In the following rule schemata, the formulas before $\rhd$ are premises and the formula after it is the conclusion:

$$
\begin{gathered}
\varphi\rhd\psi\to\varphi,\qquad \varphi,\,\varphi\to\psi\rhd\psi,\qquad \varphi\rhd(\varphi\to\psi)\to\psi,\\
\varphi\to\psi,\,\psi\to\chi\rhd\varphi\to\chi,\qquad \neg\varphi\vee\neg\psi\rhd\neg(\varphi\wedge\psi),\\
\chi\to\varphi,\,\chi\to\psi\rhd\chi\to(\varphi\wedge\psi),\qquad \varphi\to\chi,\,\psi\to\chi\rhd(\varphi\vee\psi)\to\chi.
\end{gathered}
$$

The quantifier axioms and rules are:

$$
\begin{gathered}
(\forall x)\varphi(x)\to\varphi(t),\qquad \varphi(t)\to(\exists x)\varphi(x),\\
\chi\to\psi\rhd\chi\to(\forall x)\psi,\qquad \psi\to\chi\rhd((\exists x)\psi)\to\chi.
\end{gathered}
$$

Here $\varphi(t)$ replaces the free occurrences of the variable $x$ in $\varphi(x)$ by the term $t$, which must be free for $x$ there. In the two rules, $x$ must not occur free in $\chi$. The equality axiom schemata, with capture-free substitution, are:

$$
x=x,\qquad x=y\to y=x,\qquad x=y\to(y=z\to x=z),\qquad x=y\to t(x)=t(y),\qquad x=y\to(\varphi(x)\to\varphi(y)).
$$

In the last two schemata, $t(y)$ and $\varphi(y)$ replace the designated argument $x$ of a term or formula by $y$, leaving the other parameters unchanged. For a set $T$ of formulas, $T\vdash_{\mathrm{QL}_0}\varphi$ means that a finite derivation of $\varphi$ uses members of $T$, instances of the logical axioms, and the displayed rules. Formulas in $T$ need not be closed.

For $n\in\mathbb N=\{0,1,2,\ldots\}$, put $\overline n=S^n(0)$, with $S^0(0)=0$. The theory $\mathrm R^{\sim}$ has the following axiom schemata, for $m,n\in\mathbb N$ and a free variable $x$:

$$
\begin{gathered}
A(\overline m,\overline n,x)\leftrightarrow(\overline{m+n}=x),\qquad M(\overline m,\overline n,x)\leftrightarrow(\overline{m\cdot n}=x),\\
\overline m\ne\overline n\quad(m\ne n),\\
(x\leq\overline n)\leftrightarrow\bigvee_{k=0}^{n}(x=\overline k),\qquad (x\leq\overline n)\vee(\overline n\leq x),\qquad (x\leq\overline n)\vee\neg(x\leq\overline n).
\end{gathered}
$$

The operations inside the numeral subscripts are ordinary addition and multiplication of natural numbers. The finite disjunction is right-associated and consists just of $x=\overline 0$ when $n=0$.

A $\Delta_0$ formula has only bounded quantifiers, written as follows for distinct variables $x,y$:

$$
(\forall x\leq y)\theta:=(\forall x)(\neg(x\leq y)\vee\theta),\qquad (\exists x\leq y)\theta:=(\exists x)((x\leq y)\wedge\theta).
$$

A $\Sigma_1$ formula has the form $(\exists x)\theta$ for a $\Delta_0$ formula $\theta$; free parameters are allowed. Write $\mathcal N$ for the structure on $\mathbb N$ with the usual zero, successor, equality, and order, with $A(a,b,c)$ interpreted as $a+b=c$ and $M(a,b,c)$ as $a\cdot b=c$. Evaluate the connectives and quantifiers classically, with $\bot$ false.

## Depends on

None.

## Proof depends on

None.

## Sources

- Guillermo Badia, Petr Cintula, Petr Hájek, and Andrew Tedder, "How Much Propositional Logic Suffices for Rosser’s Essential Undecidability Theorem?", arXiv:2006.12275v1, <https://arxiv.org/abs/2006.12275v1>, Section 3 (the propositional and first-order schemata) and Section 4 before Proposition 3 (the language, bounded formulas, axioms of $\mathrm R^{\sim}$, and standard model).
