# Tangent spaces of an infinitesimally linear object are modules

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $M$ be infinitesimally linear relative to $R$.
For tangent vectors $t_1,t_2:D\to M$ with common base point $x$, let
$\ell:D(2)\to M$ be their unique common extension along the two coordinate axes.
Define

$$
(t_1+t_2)(d)=\ell(d,d),\qquad
(r\cdot t)(d)=t(rd),\qquad 0_x(d)=x.
$$

With these operations, $T_xM$ is an $R$-module object: its addition is associative
and commutative, $0_x$ is an identity, and $(-t)(d)=t(-d)$ is the additive inverse.
The scalar laws are

$$
\begin{gathered}
(r+s)\cdot t=r\cdot t+s\cdot t,\qquad
r\cdot(t_1+t_2)=r\cdot t_1+r\cdot t_2,\\
(rs)\cdot t=r\cdot(s\cdot t),\qquad 1\cdot t=t.
\end{gathered}
$$

These are equations of morphisms, with arbitrary parameters; the module notion is
the internal module defined on the vector-form Kock–Lawvere page, without imposing
that page's additional axiom on the tangent space.
Equivalently, $\pi_M:TM\to M$ is a module object over $R\times M$ in the
cartesian monoidal category $\mathcal E/M$: its addition is defined on
$TM\times_M TM$, and its scalar action is defined on $R\times TM$.
The assertion therefore also applies to every generalized base point by pullback.

If $f:M\to N$ is a morphism between infinitesimally linear objects, then
$Tf=f^D$ is linear on fibres: its restriction
$T_xM\to T_{f(x)}N$ preserves addition and multiplication by scalars in $R$.

## Depends on

- [Tangent bundle M^D](tangent-bundle.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, equation (7.1) and
  Proposition I.7.2, including its assertion about the linearity of $f^D$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
