# Derivations of an algebra object form a Lie module

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $C$ be a commutative $R$-algebra object: a
commutative ring object with a ring morphism $R\to C$, which makes $C$ an
$R$-module. An **$R$-derivation** of $C$ is an $R$-linear $\delta:C\to C$ with

$$
\delta(c_1c_2)=\delta(c_1)\,c_2+c_1\,\delta(c_2)\qquad(c_1,c_2\in C).
$$

These form a subobject $\operatorname{Der}_R(C,C)\subseteq C^C$, cut out by finite
limits. More generally, for an $R$-algebra morphism $i:C_1\to C_2$, the
$R$-derivations relative to $i$ are the $R$-linear $\delta:C_1\to C_2$ with
$\delta(c_1c_2)=\delta(c_1)\,i(c_2)+i(c_1)\,\delta(c_2)$; they form an $R$-module
object $\operatorname{Der}^i_R(C_1,C_2)$.

Write $\mathcal D=\operatorname{Der}_R(C,C)$. The commutator
$[\delta_1,\delta_2]=\delta_1\circ\delta_2-\delta_2\circ\delta_1$ is again a
derivation, and this $R$-bilinear bracket satisfies

$$
[\delta_1,[\delta_2,\delta_3]]+[\delta_2,[\delta_3,\delta_1]]
+[\delta_3,[\delta_1,\delta_2]]=0,
\qquad [\delta_1,\delta_2]+[\delta_2,\delta_1]=0.
$$

Pointwise multiplication $(c\cdot\delta)(x)=c\,\delta(x)$ gives an $R$-bilinear
$C\times\mathcal D\to\mathcal D$, which makes $\mathcal D$ a $C$-module, and
evaluation $\mathcal D\times C\to C$, $(\delta,c)\mapsto\delta(c)$, is $R$-bilinear.
For all $\delta_1,\delta_2\in\mathcal D$ and $c\in C$,

$$
[\delta_1,c\cdot\delta_2]=\delta_1(c)\cdot\delta_2+c\cdot[\delta_1,\delta_2].
$$

Thus these structures make $\mathcal D$ an $R$-Lie module over $C$. Module objects
here are internal modules in the sense of the vector-form Kock–Lawvere page, without
its additional axiom. All equations are internal and hold with arbitrary parameters.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/commutative-ring-object.md)
- [Monoidal closed category](../../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Categories with finite limits](../../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.11, the definitions of
  an $R$-algebra and of $R$-derivations, and (11.1)–(11.6).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
