# Truth under the one-role frame translation

Let $R=\{r_1,\dots,r_m\}$ be a set of $m\ge 1$ role names and $r$ a role name. Define the following $\mathrm{ALC}^{\{r\}}$ concepts without concept names:

$$
\delta_j=\forall r^{j+1}.\bot\sqcap\exists r^j.\top\quad(0\le j\le m),\qquad
\omega=\exists r.\delta_0\sqcap\exists r.\exists r.\top,\qquad
\tau_i=\exists r.\delta_i\quad(1\le i\le m).
$$

Here $\exists r^j$ and $\forall r^j$ denote $j$ nested restrictions, with none for $j=0$. The test $\delta_j$ means height exactly $j$: there is an $r$-walk of length $j$ but none of length $j+1$.

On a $\{r\}$-frame $\mathcal F$ these tests have extensions independent of the interpretation of concept names. Put $W=\omega^{\mathcal F}$. When $W$ is nonempty, decode $\mathcal F$ as the $R$-frame $\mathcal G$ on $W$ with relations given for $x,y\in W$ by

$$
x\,r_i^{\mathcal G}\,y\quad\Longleftrightarrow\quad
\exists z\in\tau_i^{\mathcal F},\quad x\,r^{\mathcal F}\,z\ \land\ z\,r^{\mathcal F}\,y.
$$

Translate $C\in\mathrm{ALC}^R$ to $C^t$ by keeping concept names, $\top$ and $\bot$, commuting with Boolean operations, and setting

$$
\begin{aligned}
(\exists r_i.D)^t&=\exists r.\bigl(\tau_i\sqcap\exists r.(\omega\sqcap D^t)\bigr),\\
(\forall r_i.D)^t&=\forall r.\bigl(\neg\tau_i\sqcup\forall r.(\neg\omega\sqcup D^t)\bigr).
\end{aligned}
$$

Suppose $W$ is nonempty. For any interpretation $\mathcal I$ on $\mathcal F$, let $\mathcal J$ be an interpretation on $\mathcal G$ with $A^{\mathcal J}=A^{\mathcal I}\cap W$ for every concept name $A$. Then for every $C\in\mathrm{ALC}^R$ and $x\in W$,

$$
x\in C^{\mathcal J}\quad\Longleftrightarrow\quad x\in(C^t)^{\mathcal I}.
$$

## Depends on

- [Concept](../../../alc-description-logic/concept.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)
- [Frame consequence for ALC concepts](alc-frame-consequence.md)

## Proof depends on

None.

## Expansion

Separate the depth tests and the decoding of frames from the recursion on concepts. The two restriction clauses need the same description of the decoded successors, including the case when there are none.

## Sources

- The coding and the truth equivalence are derived here.
