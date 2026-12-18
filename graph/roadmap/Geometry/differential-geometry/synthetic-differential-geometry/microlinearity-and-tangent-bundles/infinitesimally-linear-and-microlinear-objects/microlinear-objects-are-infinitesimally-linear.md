# Microlinear objects are infinitesimally linear and have Property W

Let $k$ be a commutative ring in $\mathbf{Set}$, let $\mathcal E$ be a cartesian
closed category with finite limits, and let $R$ be a commutative $k$-algebra object.
If an object $M$ is microlinear relative to $(k,R)$, then $M$ is infinitesimally
linear and has Property W, both with arbitrary parameters.

No Kock–Lawvere axiom on $R$ and no field hypothesis on $k$ is used.

## Proof sketch

Both conditions say that $M$ perceives a particular cocone as a colimit, and each such
cocone comes from a finite limit diagram of Weil algebras over $k$.

For $n\geq2$, the wide pullback of $n$ copies of $k[\epsilon]$ over $k$ along their
augmentations is the Weil algebra $k[\epsilon_1,\ldots,\epsilon_n]/(\epsilon_i\epsilon_j)$.
Applying $\operatorname{Spec}_R$ gives the $n$ inclusions $D\to D(n)$ with their common
base point. Perceiving this cocone as a colimit means that
$M^{D(n)}\to M^D\times_M\cdots\times_M M^D$ is invertible.

Let $A=k[\epsilon_1,\epsilon_2]/(\epsilon_1^2,\epsilon_2^2)$. The subalgebra of elements
whose images under $\epsilon_2\mapsto0$ and $\epsilon_1\mapsto0$ are constants is
$\{a+e\,\epsilon_1\epsilon_2\}\cong k[\epsilon]$. It is the limit of the diagram formed
by the two projections $A\to k[\epsilon_i]$ and the two units $k\to k[\epsilon_i]$. Applying $\operatorname{Spec}_R$ gives the multiplication
$D\times D\to D$, together with the axis inclusions and the base point. Perceiving
this cocone as a colimit is Property W.

## Depends on

- [Microlinear object](microlinear-object.md)
- [Infinitesimally linear object](infinitesimally-linear-object.md)
- [Property W](property-w.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Appendix D: the opening
  statement that microlinearity subsumes infinitesimal linearity (Definition I.6.3) and
  Property W (Exercise I.4.2); the rephrasing of Definition I.6.3 after (D.1); and the
  pullback of Weil algebras whose spectrum is (D.1).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
